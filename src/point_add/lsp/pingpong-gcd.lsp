;;; pingpong-gcd.lsp — Comparison-Free Ping-Pong GCD + Leapfrog 3+1 Tick & Strip Barrel.
;;;
;;; Ports upstream Nov 2026's:
;;;   1. Comparison-Free Ping-Pong GCD modular divider (`pingpong-mod-div!`) and
;;;      exact time-reverse multiplier (`pingpong-mod-mul!`), from `pingpong.rs`.
;;;      - Zero quantum comparators in the GCD walk: sign_r = bit_1(target ^ source)
;;;        is pure Clifford CX into 1 tape qubit per round.
;;;      - Odd lift (`pingpong-odd-lift-fwd!` / `-rev!`): lifts (u=p, v=den) into
;;;        odd signed two's-complement rails with 0 tape qubits; parks bit 0
;;;        (`park-odd-bits!` / `unpark-odd-bits!`, constant 1, 0 wires during walk).
;;;      - Dynamic narrowing (`pingpong-width-schedule`): shrinks (u, v) widths
;;;        along the walk, freeing dropped u wires back to the allocator and
;;;        borrowing cleared high den-reg wires in strict LIFO order for the tape.
;;;      - Terminal sign-copy loan (`pingpong-loan-terminal!` / `-restore-terminal!`).
;;;      - Supports both:
;;;          * 'exact replay mode (100% exact for ANY odd prime p, including p=17, 251,
;;;            and zero numerator num=0, 0 classical / 0 phase / 0 ancilla error), and
;;;          * 'pm-fused replay mode (Nov 2026 secp256k1 fused pseudo-Mersenne fold +
;;;            chunked adder + windowed compare, ~1,280-1,320 peak Q at 256 bits).
;;;   2. Leapfrog 3+1 Deep/Flat Tick (`leapfrog-tick-fwd!`, `leapfrog-tick-rev!`) +
;;;      2-Stage & 3-Reflection Trailing-Zero Barrel (`strip-barrel-fwd!`,
;;;      `strip-barrel-rev!`, `strip-barrel-2stage-fwd!`, `strip-barrel-2stage-rev!`),
;;;      from `leapfrog.rs` and `strip_barrel.rs`.
;;;
;;; Depends only on existing read-only primitives in `lumbda/gates.lsp`.

(load "lumbda/gates.lsp")

;;; ── configuration knobs ───────────────────────────────────────────

;; Replay mode:
;;   'auto     — 'exact for n < 64, 'pm-fused for secp256k1 (n = 256)
;;   'exact    — exact modular arithmetic for any odd prime p
;;   'pm-fused — Nov 2026 fused pseudo-Mersenne fold + chunked add
(define *pingpong-replay-mode*       'auto)
(define *pingpong-chunk-cap*         64)     ; max carry-ladder width in replay chunked_add
(define *pingpong-fold-window*       54)     ; Nov 2026 replay fold window for secp256k1
(define *pingpong-flag-compare*      18)     ; Nov 2026 replay flag compare width
(define *pingpong-chunk-compare*     18)     ; Nov 2026 replay chunk-boundary compare width
(define *pingpong-width-pad*         0)      ; Optional safety pad on 256-bit schedule widths (clamped to n+3)
(define *pingpong-extra-tail*        0)      ; Optional extra tail rounds appended to 256-bit schedule
(define *pingpong-exact-negate-zero* #t)     ; handle num=0 exactly in cond-mod-negate!
(define *pp-phase-enter-fn*          #f)     ; optional hook -> stream-phase-enter!
(define *pp-phase-leave-fn*          #f)     ; optional hook -> stream-phase-leave!

(define (pp-phase-enter! name)
  (when *pp-phase-enter-fn* (*pp-phase-enter-fn* name)))

(define (pp-phase-leave!)
  (when *pp-phase-leave-fn* (*pp-phase-leave-fn*)))

;;; ── internal symbol & classical-bit allocators ────────────────────

(define *pp-reg-counter* 0)
(define *pp-bit-counter* 0)
(define *pp-bit-pool*    '())

(define (pp-reset-state!)
  "Reset internal register-name and classical-bit counters for a fresh circuit."
  (set! *pp-reg-counter* 0)
  (set! *pp-bit-counter* 0)
  (set! *pp-bit-pool*    '()))

(define (pp-fresh-reg! prefix)
  "Generate a fresh unique Scheme symbol for an internal ancilla register."
  (let ((k *pp-reg-counter*))
    (set! *pp-reg-counter* (+ k 1))
    (string->symbol (string-append prefix (number->string k)))))

(define (pp-streaming? c)
  "True when circuit c has an active streaming emit sink (emit-stream.lsp)."
  (if (circ-emit-fn c) #t #f))

(define (pp-alloc-bit! c)
  "Allocate a classical bit ID for HMR.
   In accumulator / sim.lsp mode, IDs are strictly monotonic so sim.lsp's
   reverse pass never sees an overwritten measurement bit.
   In streaming mode, IDs are recycled from *pp-bit-pool* to keep num_bits small."
  (cond
    ((and (pp-streaming? c) (pair? *pp-bit-pool*))
     (let ((b (car *pp-bit-pool*)))
       (set! *pp-bit-pool* (cdr *pp-bit-pool*))
       b))
    (else
     (let ((b *pp-bit-counter*))
       (set! *pp-bit-counter* (+ b 1))
       b))))

(define (pp-free-bit! c b)
  "Release a classical bit ID back to the streaming pool (no-op in sim.lsp mode)."
  (when (pp-streaming? c)
    (set! *pp-bit-pool* (cons b *pp-bit-pool*))))

;;; ── classical integer bit helpers ─────────────────────────────────

(define (pp-int->bitvec k width)
  "Decode non-negative integer k into a vector of width bits (0/1, LSB at 0)."
  (let ((v (make-vector width 0)))
    (let loop ((i 0) (rest k))
      (when (< i width)
        (vector-set! v i (remainder rest 2))
        (loop (+ i 1) (quotient rest 2))))
    v))

(define (pp-twos-complement-bits k width)
  "Return bit-vector of (-k mod 2^width), length width."
  (let* ((kv  (pp-int->bitvec k width))
         (out (make-vector width 0)))
    (let loop ((i 0) (carry 1))
      (when (< i width)
        (let* ((inv (- 1 (vector-ref kv i)))
               (sum (+ inv carry)))
          (vector-set! out i (remainder sum 2))
          (loop (+ i 1) (quotient sum 2)))))
    out))

(define (pp-bitvec-lsb bv)
  "Return index of lowest set bit in bit-vector bv, or #f if all zero."
  (let ((n (vector-length bv)))
    (let loop ((i 0))
      (cond
        ((= i n) #f)
        ((= (vector-ref bv i) 1) i)
        (else (loop (+ i 1)))))))

(define (pp-pow2 e)
  "Compute 2^e."
  (expt 2 e))

;;; ── wire abstraction: wire = (reg-symbol . bit-index) ────────────

(define (w-reg w) (car w))
(define (w-idx w) (cdr w))
(define (w-eq? a b) (and (eq? (car a) (car b)) (= (cdr a) (cdr b))))

(define (w-x! c w)       (gate-x! c (car w) (cdr w)))
(define (w-z! c w)       (gate-z! c (car w) (cdr w)))
(define (w-cx! c a b)    (gate-cx! c (car a) (cdr a) (car b) (cdr b)))
(define (w-cz! c a b)    (gate-cz! c (car a) (cdr a) (car b) (cdr b)))
(define (w-ccx! c a b t) (gate-ccx! c (car a) (cdr a) (car b) (cdr b) (car t) (cdr t)))
(define (w-ccz! c a b t) (gate-ccz! c (car a) (cdr a) (car b) (cdr b) (car t) (cdr t)))

(define (w-hmr! c w bit-id)     (gate-hmr! c (car w) (cdr w) bit-id))
(define (w-z-if! c w bit-id)    (gate-z-if! c (car w) (cdr w) bit-id))
(define (w-cz-if! c a b bit-id) (gate-cz-if! c (car a) (cdr a) (car b) (cdr b) bit-id))
(define (w-x-if! c w bit-id)    (gate-x-if! c (car w) (cdr w) bit-id))
(define (w-cx-if! c a b bit-id) (gate-cx-if! c (car a) (cdr a) (car b) (cdr b) bit-id))

(define (w-swap! c a b)
  "Swap two wires via 3 CNOTs (Clifford)."
  (when (not (w-eq? a b))
    (w-cx! c a b)
    (w-cx! c b a)
    (w-cx! c a b)))

(define (w-cswap! c ctrl a b)
  "Controlled swap (Fredkin): 1 Toffoli + 2 CNOTs."
  (when (not (w-eq? a b))
    (w-cx!  c b a)
    (w-ccx! c ctrl a b)
    (w-cx!  c b a)))

(define (w-alloc-wire! c prefix)
  "Allocate a 1-qubit register and return its wire (name . 0)."
  (let ((name (pp-fresh-reg! prefix)))
    (alloc! c name 1)
    (cons name 0)))

(define (w-free-wire! c w)
  "Free a 1-qubit wire allocated by w-alloc-wire!."
  (free! c (car w)))

(define (w-reg->wvec reg width)
  "Build a wire-vector of length width for contiguous register reg[0..width-1]."
  (let ((v (make-vector width #f)))
    (let loop ((i 0))
      (when (< i width)
        (vector-set! v i (cons reg i))
        (loop (+ i 1))))
    v))

(define (w-alloc-wvec! c prefix width)
  "Allocate one contiguous ancilla register of length width; return (cons name wvec)."
  (let ((name (pp-fresh-reg! prefix)))
    (alloc! c name width)
    (cons name (w-reg->wvec name width))))

(define (w-free-wvec! c pair)
  "Free a contiguous ancilla register returned by w-alloc-wvec!."
  (free! c (car pair)))

(define (w-slice wvec lo hi)
  "Return a new wire-vector containing wvec[lo..hi-1]."
  (let* ((len (- hi lo))
         (out (make-vector len #f)))
    (let loop ((i 0))
      (when (< i len)
        (vector-set! out i (vector-ref wvec (+ lo i)))
        (loop (+ i 1))))
    out))

(define (w-append wv1 wv2)
  "Concatenate two wire-vectors."
  (let* ((n1  (vector-length wv1))
         (n2  (vector-length wv2))
         (out (make-vector (+ n1 n2) #f)))
    (let loop1 ((i 0))
      (when (< i n1)
        (vector-set! out i (vector-ref wv1 i))
        (loop1 (+ i 1))))
    (let loop2 ((i 0))
      (when (< i n2)
        (vector-set! out (+ n1 i) (vector-ref wv2 i))
        (loop2 (+ i 1))))
    out))

(define (w-append-wire wvec w)
  "Return new wire-vector with wire w appended at the top."
  (let* ((n   (vector-length wvec))
         (out (make-vector (+ n 1) #f)))
    (let loop ((i 0))
      (when (< i n)
        (vector-set! out i (vector-ref wvec i))
        (loop (+ i 1))))
    (vector-set! out n w)
    out))

(define (w-prepend-wire w wvec)
  "Return new wire-vector with wire w prepended at index 0."
  (let* ((n   (vector-length wvec))
         (out (make-vector (+ n 1) #f)))
    (vector-set! out 0 w)
    (let loop ((i 0))
      (when (< i n)
        (vector-set! out (+ i 1) (vector-ref wvec i))
        (loop (+ i 1))))
    out))

(define (w-x-all! c wvec)
  "Apply X to every wire in wvec."
  (let ((n (vector-length wvec)))
    (let loop ((i 0))
      (when (< i n)
        (w-x! c (vector-ref wvec i))
        (loop (+ i 1))))))

(define (w-cx-all! c ctrl wvec)
  "Apply CX(ctrl, wvec[i]) for every i."
  (let ((n (vector-length wvec)))
    (let loop ((i 0))
      (when (< i n)
        (w-cx! c ctrl (vector-ref wvec i))
        (loop (+ i 1))))))

(define (w-cx-pairs! c src dst)
  "Apply CX(src[i], dst[i]) for every i."
  (let ((n (vector-length src)))
    (let loop ((i 0))
      (when (< i n)
        (w-cx! c (vector-ref src i) (vector-ref dst i))
        (loop (+ i 1))))))

(define (w-rotate-down! c wvec)
  "Cyclic right-shift by 1: new[j] = old[j+1], new[n-1] = old[0]. Pure swaps."
  (let ((n (vector-length wvec)))
    (let loop ((i 0))
      (when (< i (- n 1))
        (w-swap! c (vector-ref wvec i) (vector-ref wvec (+ i 1)))
        (loop (+ i 1))))))

(define (w-rotate-up! c wvec)
  "Cyclic left-shift by 1 (exact op-reverse of w-rotate-down!)."
  (let ((n (vector-length wvec)))
    (let loop ((i (- n 2)))
      (when (>= i 0)
        (w-swap! c (vector-ref wvec i) (vector-ref wvec (+ i 1)))
        (loop (- i 1))))))

(define (w-and-new! c a b)
  "Allocate 1 clean wire holding (a & b). 1 Toffoli."
  (let ((q (w-alloc-wire! c "pp-and-")))
    (w-ccx! c a b q)
    q))

(define (w-and-uncompute! c q a b)
  "Erase q = (a & b) via Gidney measurement-based uncompute (0 Toffoli, 0 phase)
   and free q."
  (let ((m (pp-alloc-bit! c)))
    (w-hmr!   c q m)
    (w-cz-if! c a b m)
    (pp-free-bit! c m)
    (w-free-wire! c q)))

(define (w-and-erase-keep! c q a b)
  "Erase q = (a & b) back to |0> via Gidney HMR + cz_if without freeing q."
  (let ((m (pp-alloc-bit! c)))
    (w-hmr!   c q m)
    (w-cz-if! c a b m)
    (pp-free-bit! c m)))

;;; ── Gidney ripple-carry adder on wire vectors ─────────────────────

(define (w-gidney-add! c a b cin cout)
  "b <- (b + a + cin) mod 2^n, with optional carry-in `cin` (wire or #f) and
   optional carry-out `cout` (clean |0> wire or #f).
   Preserves `a` and `cin`. Uses Gidney lean carry ladder:
     - cout = #f: n-1 Toffoli, n-2 carry wires (top carry XORed straight into b[n-1])
     - cout != #f: n Toffoli, n-1 carry wires (top carry XORed straight into cout)
   Zero Toffoli backward via HMR + cz_if (exact 0 phase, 0 ancilla)."
  (let ((n (vector-length a)))
    (cond
      ((= n 0)
       (when (and cin cout)
         (w-cx! c cin cout)))
      ((and (= n 1) (not cout))
       (w-cx! c (vector-ref a 0) (vector-ref b 0))
       (when cin (w-cx! c cin (vector-ref b 0))))
      ((and (= n 1) cout)
       (let ((a0 (vector-ref a 0))
             (b0 (vector-ref b 0)))
         (when cin
           (w-cx! c cin a0)
           (w-cx! c cin b0))
         (w-ccx! c a0 b0 cout)
         (when cin (w-cx! c cin cout))
         (w-cx! c a0 b0)
         (when cin
           (w-cx! c cin a0)
           (w-cx! c cin b0))))
      (else
       (let* ((n-carries (if cout (- n 1) (- n 2)))
              (c-pair    (if (> n-carries 0)
                             (w-alloc-wvec! c "pp-car-" n-carries)
                             #f))
              (carries   (if c-pair (cdr c-pair) #f))
              (fwd-limit (if cout n (- n 1))))
         ;; Forward carry sweep
         (let loop-f ((i 0))
           (when (< i fwd-limit)
             (let ((ai (vector-ref a i))
                   (bi (vector-ref b i))
                   (ci (if (= i 0) cin (vector-ref carries (- i 1)))))
               (when ci
                 (w-cx! c ci ai)
                 (w-cx! c ci bi))
               (cond
                 ((and cout (= i (- n 1)))
                  (w-ccx! c ai bi cout)
                  (when ci (w-cx! c ci cout)))
                 ((and (not cout) (= i (- n 2)))
                  (w-ccx! c ai bi (vector-ref b (- n 1)))
                  (when ci (w-cx! c ci (vector-ref b (- n 1)))))
                 (else
                  (let ((co (vector-ref carries i)))
                    (w-ccx! c ai bi co)
                    (when ci (w-cx! c ci co))))))
             (loop-f (+ i 1))))
         ;; Top sum bit (when wrapped without cout)
         (when (not cout)
           (w-cx! c (vector-ref a (- n 1)) (vector-ref b (- n 1))))
         ;; Backward HMR uncompute + sum sweep (0 Toffoli)
         (let loop-b ((i (- fwd-limit 1)))
           (when (>= i 0)
             (let ((ai (vector-ref a i))
                   (bi (vector-ref b i))
                   (ci (if (= i 0) cin (vector-ref carries (- i 1)))))
               (when (< i n-carries)
                 (let ((co (vector-ref carries i)))
                   (when ci (w-cx! c ci co))
                   (w-and-erase-keep! c co ai bi)))
               (w-cx! c ai bi)
               (when ci
                 (w-cx! c ci ai)
                 (w-cx! c ci bi)))
             (loop-b (- i 1))))
         (when c-pair
           (w-free-wvec! c c-pair)))))))

(define (w-gidney-sub! c a b)
  "b <- (b - a) mod 2^n via complement sandwich ~(~b + a)."
  (w-x-all! c b)
  (w-gidney-add! c a b #f #f)
  (w-x-all! c b))

(define (w-signed-add! c sign src dst)
  "dst <- (dst + (-1)^sign * src) mod 2^n, preserving sign and src."
  (w-cx-all! c sign dst)
  (w-gidney-add! c src dst #f #f)
  (w-cx-all! c sign dst))

;;; ── Carry-out comparator & measurement-based erasure ──────────────

(define (w-carry-out-phase! c a b cin)
  "Apply phase (-1)^(carry_out(a + b + cin)) without modifying a, b, or cin.
   Uses Gidney HMR carry uncompute in streaming mode (n-1 Toffoli) and coherent
   CCX carry uncompute in accumulator/sim.lsp mode so sim.lsp's reverse pass
   under push-cond/pop-cond succeeds cleanly."
  (let ((n (vector-length a)))
    (cond
      ((= n 0)
       (when cin (w-z! c cin)))
      ((= n 1)
       (let ((a0 (vector-ref a 0))
             (b0 (vector-ref b 0)))
         (when cin
           (w-cx! c cin a0)
           (w-cx! c cin b0))
         (w-cz! c a0 b0)
         (when cin
           (w-cx! c cin b0)
           (w-cx! c cin a0)
           (w-z!  c cin))))
      (else
       (let* ((n-carries (- n 1))
              (c-pair    (w-alloc-wvec! c "pp-cp-" n-carries))
              (carries   (cdr c-pair))
              (use-hmr?  (pp-streaming? c)))
         ;; Forward carry chain up to bit n-2
         (let loop-f ((i 0))
           (when (< i n-carries)
             (let ((ai (vector-ref a i))
                   (bi (vector-ref b i))
                   (ci (if (= i 0) cin (vector-ref carries (- i 1))))
                   (co (vector-ref carries i)))
               (when ci
                 (w-cx! c ci ai)
                 (w-cx! c ci bi))
               (w-ccx! c ai bi co)
               (when ci (w-cx! c ci co)))
             (loop-f (+ i 1))))
         ;; Top bit phase: MAJ(a[n-1], b[n-1], c_{n-1}) -> Clifford CZ + Z (0 Toffoli)
         (let ((an (vector-ref a (- n 1)))
               (bn (vector-ref b (- n 1)))
               (cn (vector-ref carries (- n 2))))
           (w-cx! c cn an)
           (w-cx! c cn bn)
           (w-cz! c an bn)
           (w-cx! c cn bn)
           (w-cx! c cn an)
           (w-z!  c cn))
         ;; Uncompute carries (restoring a and b untouched)
         (let loop-b ((i (- n-carries 1)))
           (when (>= i 0)
             (let ((ai (vector-ref a i))
                   (bi (vector-ref b i))
                   (ci (if (= i 0) cin (vector-ref carries (- i 1))))
                   (co (vector-ref carries i)))
               (when ci (w-cx! c ci co))
               (if use-hmr?
                   (w-and-erase-keep! c co ai bi)
                   (w-ccx! c ai bi co))
               (when ci
                 (w-cx! c ci bi)
                 (w-cx! c ci ai)))
             (loop-b (- i 1))))
         (w-free-wvec! c c-pair))))))

(define (w-cmp-lt-erase! c ov sum-vec addend-vec cin)
  "Erase wire `ov` holding [sum < addend] (or carry_out(~sum + addend + cin))
   back to |0> via HMR + conditionally-fired phase-only compare.
   Caller frees `ov` (or reuses it cleanly at |0>)."
  (let ((m (pp-alloc-bit! c)))
    (w-hmr! c ov m)
    (gate-push-cond! c m)
    (w-x-all! c sum-vec)
    (w-carry-out-phase! c addend-vec sum-vec cin)
    (w-x-all! c sum-vec)
    (gate-pop-cond! c)
    (pp-free-bit! c m)))

(define (w-chunked-add! c addend acc chunk-cap cmp-bits)
  "acc <- (acc + addend) mod 2^n, returning a freshly allocated carry-out wire.
   Splits into chunks of width <= chunk-cap to bound peak carry-ladder qubits.
   cmp-bits = #f -> exact boundary compare; integer k -> windowed top-k compare."
  (let ((n (vector-length addend)))
    (if (<= n chunk-cap)
        (let ((ov (w-alloc-wire! c "pp-ov-")))
          (w-gidney-add! c addend acc #f ov)
          ov)
        (let loop ((lo 0) (cin #f) (prev #f))
          (if (>= lo n)
              ;; Last chunk's carry-out is in (car prev); return it directly.
              (car prev)
              (let* ((hi   (min n (+ lo chunk-cap)))
                     (next (w-alloc-wire! c "pp-bc-"))
                     (a-sl (w-slice addend lo hi))
                     (b-sl (w-slice acc lo hi)))
                (w-gidney-add! c a-sl b-sl cin next)
                ;; Erase previous boundary carry now that this chunk consumed it
                (when prev
                  (let* ((pcar (car prev))
                         (plo  (car (cdr prev)))
                         (phi  (car (cdr (cdr prev))))
                         (plen (- phi plo))
                         (k    (if cmp-bits (min cmp-bits plen) plen))
                         (wlo  (- phi k))
                         (s-w  (w-slice acc wlo phi))
                         (a-w  (w-slice addend wlo phi)))
                    (w-cmp-lt-erase! c pcar s-w a-w #f)
                    (w-free-wire! c pcar)))
                (loop hi next (list next lo hi))))))))

;;; ── Controlled constant add / sub / compare on wire vectors ───────

(define (w-cadd-const-bv! c acc bv ctrl)
  "If ctrl = |1>, acc <- (acc + k) mod 2^n where bv is bit-vector of k.
   Skips leading zero bits below lsb(k). Gidney HMR carry uncompute:
   <= (n - 1 - lsb) Toffoli, 0 backward Toffoli."
  (let* ((n   (vector-length acc))
         (lsb (pp-bitvec-lsb bv)))
    (when (and lsb (< lsb n))
      (cond
        ((= lsb (- n 1))
         ;; Only the top bit of k is set: pure CX!
         (w-cx! c ctrl (vector-ref acc (- n 1))))
        (else
         (let* ((span      (- n lsb))
                (n-carries (- span 2))
                (c-pair    (if (> n-carries 0)
                               (w-alloc-wvec! c "pp-kc-" n-carries)
                               #f))
                (carries   (if c-pair (cdr c-pair) #f)))
           ;; Forward sweep i = lsb .. n-2
           (let loop-f ((i lsb))
             (when (< i (- n 1))
               (let ((ai  (vector-ref acc i))
                     (ki  (vector-ref bv i))
                     (off (- i lsb)))
                 (cond
                   ;; First active bit (i = lsb): ki = 1, ci = 0 -> carry = ai & ctrl
                   ((= i lsb)
                    (if (= i (- n 2))
                        (w-ccx! c ai ctrl (vector-ref acc (- n 1)))
                        (w-ccx! c ai ctrl (vector-ref carries 0))))
                   ;; Subsequent bits: incoming carry ci = carries[off - 1]
                   (else
                    (let ((ci  (vector-ref carries (- off 1)))
                          (tgt (if (= i (- n 2))
                                   (vector-ref acc (- n 1))
                                   (vector-ref carries off))))
                      (if (= ki 0)
                          ;; MAJ(ai, 0, ci) = ai & ci
                          (w-ccx! c ai ci tgt)
                          ;; MAJ(ai, ctrl, ci) = ci ^ ((ai ^ ci) & (ctrl ^ ci))
                          (begin
                            (w-cx!  c ci ai)
                            (w-cx!  c ci ctrl)
                            (w-ccx! c ai ctrl tgt)
                            (w-cx!  c ci tgt)
                            (w-cx!  c ci ctrl)
                            (w-cx!  c ci ai)))))))
               (loop-f (+ i 1))))
           ;; Top bit sum (i = n-1)
           (when (= (vector-ref bv (- n 1)) 1)
             (w-cx! c ctrl (vector-ref acc (- n 1))))
           ;; Backward sweep i = n-2 down to lsb (0 Toffoli)
           (let loop-b ((i (- n 2)))
             (when (>= i lsb)
               (let ((ai  (vector-ref acc i))
                     (ki  (vector-ref bv i))
                     (off (- i lsb)))
                 (cond
                   ((= i lsb)
                    (when (< off n-carries)
                      (w-and-erase-keep! c (vector-ref carries 0) ai ctrl))
                    (w-cx! c ctrl ai))
                   (else
                    (let ((ci (vector-ref carries (- off 1))))
                      (when (< off n-carries)
                        (let ((co (vector-ref carries off)))
                          (if (= ki 0)
                              (w-and-erase-keep! c co ai ci)
                              (begin
                                (w-cx! c ci co)
                                (w-cx! c ci ai)
                                (w-cx! c ci ctrl)
                                (w-and-erase-keep! c co ai ctrl)
                                (w-cx! c ci ctrl)
                                (w-cx! c ci ai)))))
                      (when (= ki 1) (w-cx! c ctrl ai))
                      (w-cx! c ci ai)))))
               (loop-b (- i 1))))
           (when c-pair
             (w-free-wvec! c c-pair))))))))

(define (w-cadd-const! c acc k ctrl)
  "If ctrl = |1>, acc <- (acc + k) mod 2^n."
  (w-cadd-const-bv! c acc (pp-int->bitvec k (vector-length acc)) ctrl))

(define (w-csub-const! c acc k ctrl)
  "If ctrl = |1>, acc <- (acc - k) mod 2^n via ~(~acc + ctrl*k)."
  (w-x-all! c acc)
  (w-cadd-const! c acc k ctrl)
  (w-x-all! c acc))

(define (w-carry-out-const-xor! c reg k out)
  "out ^= carry_out(reg + k) = [reg >= 2^n - k], restoring reg unchanged."
  (let* ((n   (vector-length reg))
         (bv  (pp-int->bitvec k n))
         (lsb (pp-bitvec-lsb bv)))
    (when (and lsb (< lsb n))
      (cond
        ((= lsb (- n 1))
         ;; Only bit n-1 of k is 1: carry_out = reg[n-1]!
         (w-cx! c (vector-ref reg (- n 1)) out))
        (else
         ;; At i = lsb, k[lsb] = 1 and cin = 0 -> carry_out = reg[lsb] (0 Toffoli!).
         ;; For i = lsb+1 .. n-2, allocate carries[0 .. n-lsb-3].
         ;; For i = n-1, XOR final carry directly into `out`.
         (let* ((n-carries (- (- n lsb) 2))
                (c-pair    (if (> n-carries 0)
                               (w-alloc-wvec! c "pp-ck-" n-carries)
                               #f))
                (carries   (if c-pair (cdr c-pair) #f))
                (prev-c    (lambda (idx)
                             (if (= idx (+ lsb 1))
                                 (vector-ref reg lsb)
                                 (vector-ref carries (- (- idx lsb) 2))))))
           ;; Forward chain i = lsb+1 .. n-2
           (let loop-f ((i (+ lsb 1)))
             (when (< i (- n 1))
               (let ((ri (vector-ref reg i))
                     (ci (prev-c i))
                     (co (vector-ref carries (- (- i lsb) 1)))
                     (ki (vector-ref bv i)))
                 (if (= ki 0)
                     (w-ccx! c ri ci co)
                     (begin
                       (w-x!   c ri)
                       (w-x!   c ci)
                       (w-ccx! c ri ci co)
                       (w-x!   c co)
                       (w-x!   c ci)
                       (w-x!   c ri))))
               (loop-f (+ i 1))))
           ;; Final bit i = n-1 into `out`
           (let ((rn (vector-ref reg (- n 1)))
                 (cn (prev-c (- n 1)))
                 (kn (vector-ref bv (- n 1))))
             (if (= kn 0)
                 (w-ccx! c rn cn out)
                 (begin
                   (w-x!   c rn)
                   (w-x!   c cn)
                   (w-ccx! c rn cn out)
                   (w-x!   c out)
                   (w-x!   c cn)
                   (w-x!   c rn))))
           ;; Uncompute carries (0 Toffoli via HMR)
           (let loop-b ((i (- n 2)))
             (when (>= i (+ lsb 1))
               (let ((ri (vector-ref reg i))
                     (ci (prev-c i))
                     (co (vector-ref carries (- (- i lsb) 1)))
                     (ki (vector-ref bv i)))
                 (if (= ki 0)
                     (w-and-erase-keep! c co ri ci)
                     (begin
                       (w-x! c co)
                       (w-x! c ri)
                       (w-x! c ci)
                       (w-and-erase-keep! c co ri ci)
                       (w-x! c ci)
                       (w-x! c ri))))
               (loop-b (- i 1))))
           (when c-pair
             (w-free-wvec! c c-pair))))))))

(define (w-carry-out-const-phase! c reg k)
  "Apply phase (-1)^(carry_out(reg + k)) without modifying reg.
   Uses Gidney HMR uncompute in streaming mode and coherent CCX in sim.lsp mode."
  (let* ((n        (vector-length reg))
         (bv       (pp-int->bitvec k n))
         (lsb      (pp-bitvec-lsb bv))
         (use-hmr? (pp-streaming? c)))
    (when (and lsb (< lsb n))
      (cond
        ((= lsb (- n 1))
         (w-z! c (vector-ref reg (- n 1))))
        (else
         (let* ((n-carries (- (- n lsb) 2))
                (c-pair    (if (> n-carries 0)
                               (w-alloc-wvec! c "pp-ckp-" n-carries)
                               #f))
                (carries   (if c-pair (cdr c-pair) #f))
                (prev-c    (lambda (idx)
                             (if (= idx (+ lsb 1))
                                 (vector-ref reg lsb)
                                 (vector-ref carries (- (- idx lsb) 2))))))
           (let loop-f ((i (+ lsb 1)))
             (when (< i (- n 1))
               (let ((ri (vector-ref reg i))
                     (ci (prev-c i))
                     (co (vector-ref carries (- (- i lsb) 1)))
                     (ki (vector-ref bv i)))
                 (if (= ki 0)
                     (w-ccx! c ri ci co)
                     (begin
                       (w-x!   c ri)
                       (w-x!   c ci)
                       (w-ccx! c ri ci co)
                       (w-x!   c co)
                       (w-x!   c ci)
                       (w-x!   c ri))))
               (loop-f (+ i 1))))
           ;; Top bit phase: if kn=0, phase (-1)^(rn & cn) = CZ(rn, cn);
           ;; if kn=1, phase (-1)^(rn | cn) = (-1)^(rn ^ cn ^ (rn&cn)) = Z(rn) Z(cn) CZ(rn, cn)!
           (let ((rn (vector-ref reg (- n 1)))
                 (cn (prev-c (- n 1)))
                 (kn (vector-ref bv (- n 1))))
             (w-cz! c rn cn)
             (when (= kn 1)
               (w-z! c rn)
               (w-z! c cn)))
           ;; Uncompute carries
           (let loop-b ((i (- n 2)))
             (when (>= i (+ lsb 1))
               (let ((ri (vector-ref reg i))
                     (ci (prev-c i))
                     (co (vector-ref carries (- (- i lsb) 1)))
                     (ki (vector-ref bv i)))
                 (if (= ki 0)
                     (if use-hmr?
                         (w-and-erase-keep! c co ri ci)
                         (w-ccx! c ri ci co))
                     (begin
                       (w-x! c co)
                       (w-x! c ri)
                       (w-x! c ci)
                       (if use-hmr?
                           (w-and-erase-keep! c co ri ci)
                           (w-ccx! c ri ci co))
                       (w-x! c ci)
                       (w-x! c ri))))
               (loop-b (- i 1))))
           (when c-pair
             (w-free-wvec! c c-pair))))))))

(define (w-cmp-ge-const-erase! c flag reg threshold)
  "Erase `flag` holding [reg >= threshold] back to |0> via HMR + phase-only
   constant compare (carry_out(reg + (2^n - threshold)))."
  (let* ((n (vector-length reg))
         (k (- (pp-pow2 n) threshold))
         (m (pp-alloc-bit! c)))
    (w-hmr! c flag m)
    (gate-push-cond! c m)
    (w-carry-out-const-phase! c reg k)
    (gate-pop-cond! c)
    (pp-free-bit! c m)))

;;; ── Exact conditional modular negate (handles x = 0 cleanly) ──────

(define (w-any-nonzero-xor! c reg out)
  "out ^= [reg != 0] = 1 ^ AND_i(!reg[i]), preserving reg."
  (let ((n (vector-length reg)))
    (cond
      ((= n 0) #t)
      ((= n 1) (w-cx! c (vector-ref reg 0) out))
      (else
       (w-x-all! c reg)
       (let* ((n-anc  (- n 2))
              (a-pair (if (> n-anc 0) (w-alloc-wvec! c "pp-nz-" n-anc) #f))
              (ancs   (if a-pair (cdr a-pair) #f)))
         (let loop-f ((i 1))
           (when (< i (- n 1))
             (let ((prev (if (= i 1) (vector-ref reg 0) (vector-ref ancs (- i 2)))))
               (w-ccx! c prev (vector-ref reg i) (vector-ref ancs (- i 1))))
             (loop-f (+ i 1))))
         (let ((last-prev (if (= n 2) (vector-ref reg 0) (vector-ref ancs (- n 3)))))
           (w-ccx! c last-prev (vector-ref reg (- n 1)) out))
         (w-x! c out)
         (let loop-b ((i (- n 2)))
           (when (>= i 1)
             (let ((prev (if (= i 1) (vector-ref reg 0) (vector-ref ancs (- i 2)))))
               (w-and-erase-keep! c (vector-ref ancs (- i 1)) prev (vector-ref reg i)))
             (loop-b (- i 1))))
         (when a-pair (w-free-wvec! c a-pair)))
       (w-x-all! c reg)))))

(define (w-cond-mod-negate! c ctrl val p . opt-mode)
  "If ctrl = |1> and val != 0, val <- p - val (mod p). Self-inverse.
   In 'exact mode (default), handles val = 0 exactly via w-any-nonzero-xor!.
   In 'pm-fused mode (secp256k1), mirrors pingpong.rs::conditional_mod_negate:
   ~x - (f-1) on the low fold-window bits (52 carries instead of 254)."
  (let* ((n    (vector-length val))
         (fm1  (- (- (pp-pow2 n) p) 1)) ; f - 1 = 2^n - p - 1; ~x - (f-1) = p - x
         (pm?  (and (pair? opt-mode) (eq? (car opt-mode) 'pm-fused))))
    (cond
      (pm?
       (let ((fw (min n *pingpong-fold-window*)))
         (w-cx-all! c ctrl val)
         (when (> fm1 0)
           (w-csub-const! c (w-slice val 0 fw) fm1 ctrl))))
      (*pingpong-exact-negate-zero*
       (let ((nz  (w-alloc-wire! c "pp-neg-nz-"))
             (eff (w-alloc-wire! c "pp-neg-ef-")))
         (w-any-nonzero-xor! c val nz)
         (w-ccx! c ctrl nz eff)
         (w-cx-all! c eff val)
         (when (> fm1 0)
           (w-csub-const! c val fm1 eff))
         ;; val != 0 is invariant under val <-> p - val, so nz still matches!
         (w-and-erase-keep! c eff ctrl nz)
         (w-free-wire! c eff)
         (w-any-nonzero-xor! c val nz)
         (w-free-wire! c nz)))
      (else
       (w-cx-all! c ctrl val)
       (when (> fm1 0)
         (w-csub-const! c val fm1 ctrl))))))

;;; ── Exact modular replay cells (works for ANY odd prime p) ────────

(define (pp-mod-halve-exact! c target p)
  "target <- target / 2 (mod p), exact for any odd prime p and target in [0, p)."
  (let* ((n      (vector-length target))
         (half-p (quotient (+ p 1) 2))
         (parity (w-alloc-wire! c "pp-hp-"))
         (top    (w-alloc-wire! c "pp-ht-"))
         (ext    (w-append-wire target top)))
    (w-cx! c (vector-ref target 0) parity)
    ;; If odd, add p into (target, top) -> even sum < 2p, bit 0 becomes 0
    (w-cadd-const! c ext p parity)
    ;; Shift right by 1 -> top receives old bit 0 = 0!
    (w-rotate-down! c ext)
    (w-free-wire! c top)
    ;; Now parity == [target >= (p+1)/2]
    (w-cmp-ge-const-erase! c parity target half-p)
    (w-free-wire! c parity)))

(define (pp-mod-double-exact! c target p)
  "target <- 2 * target (mod p), exact inverse of pp-mod-halve-exact!."
  (let* ((n      (vector-length target))
         (half-p (quotient (+ p 1) 2))
         (k      (- (pp-pow2 n) half-p))
         (flag   (w-alloc-wire! c "pp-df-"))
         (top    (w-alloc-wire! c "pp-dt-"))
         (ext    (w-append-wire target top)))
    ;; flag = [target >= (p+1)/2]
    (w-carry-out-const-xor! c target k flag)
    ;; Shift left by 1 -> (top, target) = 2*target, bit 0 = 0
    (w-rotate-up! c ext)
    ;; If flag = 1, subtract p -> odd result in [1, p-2], top becomes 0
    (w-csub-const! c ext p flag)
    (w-free-wire! c top)
    ;; target[0] == flag (odd iff we subtracted p)
    (w-cx! c (vector-ref target 0) flag)
    (w-free-wire! c flag)))

(define (pp-mod-add-sub-exact! c sign source target p)
  "target <- (target + (-1)^sign * source) mod p, exact for ANY odd prime p
   and source, target in [0, p), including 0."
  (let* ((n   (vector-length target))
         (f   (- (pp-pow2 n) p))
         (ov  (w-alloc-wire! c "pp-mas-ov-"))
         (fix (w-alloc-wire! c "pp-mas-fx-"))
         (ext (w-append-wire target ov)))
    ;; Step 1: complemented-frame add:
    ;;   sign=0 -> (ov, target) = B + A
    ;;   sign=1 -> target = (B - A) mod 2^n, ov = [B < A]
    (w-cx-all! c sign target)
    (w-gidney-add! c source target #f ov)
    (w-cx-all! c sign target)
    ;; Step 2: if sign=0, subtract p from (ov, target) -> ov = [B + A < p]
    (w-x! c sign)
    (w-csub-const! c ext p sign)
    (w-x! c sign)
    ;; Step 3: copy ov -> fix; add p controlled on fix -> ov ALWAYS returns to 0!
    (w-cx! c ov fix)
    (w-cadd-const! c ext p fix)
    (w-free-wire! c ov)
    ;; Step 4: erase fix:
    ;;   sign=0: fix = 1 ^ [R < A]
    ;;   sign=1: fix = [R + A >= p] = [(p - 1 - R) < A] = [(~R - f) < A]
    ;; Flip fix when sign=0 so fix = [R' < A] in BOTH branches!
    (w-x!  c sign)
    (w-cx! c sign fix)
    (w-x!  c sign)
    (w-cx-all! c sign target)
    (w-csub-const! c target f sign)
    (w-cmp-lt-erase! c fix target source #f)
    (w-cadd-const! c target f sign)
    (w-cx-all! c sign target)
    (w-free-wire! c fix)))

(define (pp-replay-add-halve-exact! c sign source target p)
  "Exact replay division cell: target <- (target + (-1)^sign * source) / 2 mod p."
  (pp-mod-add-sub-exact! c sign source target p)
  (pp-mod-halve-exact!   c target p))

(define (pp-replay-double-add-exact! c sign source target p)
  "Exact replay multiplication cell: target <- (2*target + (-1)^sign * source) mod p."
  (pp-mod-double-exact!  c target p)
  (pp-mod-add-sub-exact! c sign source target p))

;;; ── Nov 2026 Fused Pseudo-Mersenne Replay Cells (secp256k1) ───────

(define (pp-with-selector-xor! c sel fallback body)
  "Gather XOR of wire list `sel` onto its first wire (or `fallback` if empty),
   call (body operand), and restore."
  (if (null? sel)
      (body fallback)
      (let ((op   (car sel))
            (rest (cdr sel)))
        (let loop-f ((rs rest))
          (when (pair? rs)
            (w-cx! c (car rs) op)
            (loop-f (cdr rs))))
        (body op)
        (let loop-b ((rs (reverse rest)))
          (when (pair? rs)
            (w-cx! c (car rs) op)
            (loop-b (cdr rs)))))))

(define (pp-fold-step! c acc prev carry sel apply-addend?)
  "One fold_selected ripple stage (port of pingpong.rs::fold_step)."
  (pp-with-selector-xor! c sel prev
    (lambda (op)
      (let ((diff? (not (w-eq? op prev))))
        (when diff? (w-cx! c prev op))
        (w-cx!  c prev acc)
        (w-ccx! c op acc carry)
        (w-cx!  c prev carry)
        (when diff?
          (w-cx! c prev op)
          (when apply-addend?
            (w-cx! c op acc)))))))

(define (pp-unwind-fold-step! c acc prev carry sel)
  "Unwind one fold_selected stage via Gidney HMR (port of pingpong.rs::unwind_fold_step)."
  (pp-with-selector-xor! c sel prev
    (lambda (op)
      (let ((diff? (not (w-eq? op prev))))
        (w-cx! c prev carry)
        (when diff? (w-cx! c prev op))
        (w-and-erase-keep! c carry op acc)
        (when diff?
          (w-cx! c prev op)
          (w-cx! c op acc))))))

(define (pp-fold-selected-single! c acc f plus-f plus-2f minus-f first-carry)
  "Add one-hot selected member of {-f, 0, +f, +2f} into `acc` without
   materialising a wide operand (port of pingpong.rs::fold_selected_single)."
  (let* ((width (vector-length acc))
         (fbv   (pp-int->bitvec f width))
         (nfbv  (pp-twos-complement-bits f width))
         (sels  (lambda (i)
                  (let ((out '()))
                    (when (= (vector-ref nfbv i) 1)
                      (set! out (cons minus-f out)))
                    (when (and plus-2f (> i 0) (= (vector-ref fbv (- i 1)) 1))
                      (set! out (cons plus-2f out)))
                    (when (= (vector-ref fbv i) 1)
                      (set! out (cons plus-f out)))
                    out))))
    ;; Bit 0
    (for-each (lambda (ctrl) (w-cx! c ctrl (vector-ref acc 0))) (sels 0))
    ;; Carry ladder for positions 1 .. width-3; position width-2 feeds acc[width-1]
    (let* ((n-carries (- width 3))
           (c-pair    (if (> n-carries 0) (w-alloc-wvec! c "pp-fc-" n-carries) #f))
           (carries   (if c-pair (cdr c-pair) #f))
           (prev-at   (lambda (off)
                        (if (= off 0) first-carry (vector-ref carries (- off 1))))))
      (let loop-f ((off 0))
        (when (< off n-carries)
          (let ((i (+ off 1)))
            (pp-fold-step! c (vector-ref acc i) (prev-at off)
                           (vector-ref carries off) (sels i) #f))
          (loop-f (+ off 1))))
      ;; Terminal stage at width-2 directly into acc[width-1]
      (pp-fold-step! c (vector-ref acc (- width 2)) (prev-at n-carries)
                     (vector-ref acc (- width 1)) (sels (- width 2)) #t)
      (for-each (lambda (ctrl) (w-cx! c ctrl (vector-ref acc (- width 1))))
                (sels (- width 1)))
      ;; Reverse HMR unwind
      (let loop-b ((off (- n-carries 1)))
        (when (>= off 0)
          (let ((i (+ off 1)))
            (pp-unwind-fold-step! c (vector-ref acc i) (prev-at off)
                                  (vector-ref carries off) (sels i)))
          (loop-b (- off 1))))
      (when c-pair (w-free-wvec! c c-pair)))))

(define (pp-finish-halving-pm! c target parity)
  "Rotate target down by 1 and move parity into vacated top wire."
  (let ((n (vector-length target)))
    (w-rotate-down! c target)
    (w-cx! c parity (vector-ref target (- n 1)))
    (w-cx! c (vector-ref target (- n 1)) parity)
    (w-free-wire! c parity)))

(define (pp-start-doubling-pm! c target)
  "Pop top bit onto a fresh wire and rotate target up by 1."
  (let ((n   (vector-length target))
        (out (w-alloc-wire! c "pp-do-")))
    (w-swap! c (vector-ref target (- n 1)) out)
    (w-rotate-up! c target)
    out))

(define (pp-mod-halve-pm! c target p fold-win)
  "Fast pseudo-Mersenne halving for p = 2^n - f (port of pingpong.rs::mod_halve_pm).
   When f = 1 mod 16, parity == target[0] -> subtracting parity*1 leaves borrow[1..4]==0 identically (-4 T!)."
  (let* ((n      (vector-length target))
         (f      (- (pp-pow2 n) p))
         (fw     (min n fold-win))
         (parity (w-alloc-wire! c "pp-hp-")))
    (w-cx! c (vector-ref target 0) parity)
    (if (and (= (modulo f 16) 1) (>= fw 5))
        (begin
          (w-cx! c parity (vector-ref target 0))
          (w-csub-const! c (w-slice target 4 fw) (quotient f 16) parity))
        (w-csub-const! c (w-slice target 0 fw) f parity))
    (pp-finish-halving-pm! c target parity)))

(define (pp-mod-double-pm! c target p fold-win)
  "Fast pseudo-Mersenne doubling for p = 2^n - f (port of pingpong.rs::mod_double_pm).
   When f = 1 mod 16, target[0] == 0 after rot-up -> adding ov*1 leaves carry[1..4]==0 identically (-4 T!)."
  (let* ((n  (vector-length target))
         (f  (- (pp-pow2 n) p))
         (fw (min n fold-win))
         (ov (pp-start-doubling-pm! c target)))
    (if (and (= (modulo f 16) 1) (>= fw 5))
        (begin
          (w-cx! c ov (vector-ref target 0))
          (w-cadd-const! c (w-slice target 4 fw) (quotient f 16) ov))
        (w-cadd-const! c (w-slice target 0 fw) f ov))
    (w-cx! c (vector-ref target 0) ov)
    (w-free-wire! c ov)))

(define (pp-replay-add-halve-pm-fused! c sign source target p)
  "Nov 2026 fused pseudo-Mersenne division cell (port of pingpong.rs::replay_add_halve_impl):
   target <- (target + (-1)^sign * source) / 2 (mod p) with chunked add + 1 fused fold."
  (let* ((n        (vector-length target))
         (f        (- (pp-pow2 n) p))
         (fw       (min n *pingpong-fold-window*))
         (fk       (min n *pingpong-flag-compare*))
         (chunk-k  *pingpong-chunk-compare*))
    (w-cx-all! c sign target)
    (let* ((ov     (w-chunked-add! c source target *pingpong-chunk-cap* chunk-k))
           (parity (w-alloc-wire! c "pp-par-")))
      (w-cx! c (vector-ref target 0) parity)
      ;; Selectors: not_sign_and_parity, minus_f, plus_2f, plus_f (hosted in parity)
      (w-x! c sign)
      (let ((ns-p (w-and-new! c sign parity)))
        (w-x! c sign)
        (let ((s-p (w-alloc-wire! c "pp-sp-")))
          (w-cx! c parity s-p)
          (w-cx! c ns-p s-p)
          (w-x! c ov)
          (let ((minus-f (w-and-new! c ov ns-p)))
            (w-x! c ov)
            (let ((plus-2f (w-and-new! c ov s-p)))
              (w-cx! c ns-p s-p)
              (w-cx! c parity s-p)
              (w-free-wire! c s-p)
              ;; Host plus_f = parity ^ sign ^ minus_f on parity
              (w-cx! c sign parity)
              (w-cx! c minus-f parity)
              (pp-fold-selected-single! c (w-slice target 0 fw) f
                                        parity plus-2f minus-f ns-p)
              ;; Restore parity & measurement-uncompute selectors
              (w-cx! c minus-f parity)
              (w-cx! c sign parity)
              (let ((s-p2 (w-alloc-wire! c "pp-sp2-")))
                (w-cx! c parity s-p2)
                (w-cx! c ns-p s-p2)
                (w-and-uncompute! c plus-2f ov s-p2)
                (w-x! c ov)
                (w-and-uncompute! c minus-f ov ns-p)
                (w-x! c ov)
                (w-cx! c parity s-p2)
                (w-cx! c ns-p s-p2)
                (w-free-wire! c s-p2))
              (w-x! c sign)
              (w-and-uncompute! c ns-p sign parity)
              (w-x! c sign))))
        ;; Erase overflow via windowed phase compare
        (w-cx! c ov parity)
        (w-cx! c sign parity)
        (w-cmp-lt-erase! c ov (w-slice target (- n fk) n)
                              (w-slice source (- n fk) n) #f)
        (w-free-wire! c ov)
        (w-cx-all! c sign target)
        (pp-finish-halving-pm! c target parity)))))

(define (pp-replay-double-add-pm-fused! c sign source target p)
  "Nov 2026 fused pseudo-Mersenne multiplication cell (port of pingpong.rs::replay_double_add_impl):
   target <- 2*target + (-1)^sign * source (mod p) with chunked add + 1 fused fold."
  (let* ((n       (vector-length target))
         (f       (- (pp-pow2 n) p))
         (fw      (min n *pingpong-fold-window*))
         (fk      (min n *pingpong-flag-compare*))
         (chunk-k *pingpong-chunk-compare*)
         (d-out   (pp-start-doubling-pm! c target)))
    (w-cx-all! c sign target)
    (let* ((add-out (w-chunked-add! c source target *pingpong-chunk-cap* chunk-k))
           (s-x-a   (w-alloc-wire! c "pp-sxa-")))
      (w-cx! c sign s-x-a)
      (w-cx! c add-out s-x-a)
      (let ((routed (w-and-new! c d-out s-x-a)))
        (w-cx! c add-out s-x-a)
        (w-cx! c sign s-x-a)
        (w-free-wire! c s-x-a)
        (let ((minus-f (w-and-new! c routed sign))
              (plus-2f (w-alloc-wire! c "pp-p2f-")))
          (w-cx! c routed plus-2f)
          (w-cx! c minus-f plus-2f)
          (let ((odd-c (w-alloc-wire! c "pp-oc-")))
            (w-cx! c d-out odd-c)
            (w-cx! c add-out odd-c)
            (let ((first-c (w-and-new! c (vector-ref target 0) odd-c)))
              (w-cx! c add-out odd-c)
              (w-cx! c d-out odd-c)
              (w-free-wire! c odd-c)
              ;; Host plus_f on add_out
              (w-cx! c d-out add-out)
              (w-cx! c minus-f add-out)
              (pp-fold-selected-single! c (w-slice target 0 fw) f
                                        add-out plus-2f minus-f first-c)
              ;; Restore & uncompute
              (w-cx! c minus-f add-out)
              (w-cx! c d-out add-out)
              (let ((odd-c2 (w-alloc-wire! c "pp-oc2-")))
                (w-cx! c d-out odd-c2)
                (w-cx! c add-out odd-c2)
                (w-cx! c odd-c2 (vector-ref target 0))
                (w-and-uncompute! c first-c (vector-ref target 0) odd-c2)
                (w-cx! c odd-c2 (vector-ref target 0))
                (w-cx! c d-out odd-c2)
                (w-cx! c add-out odd-c2)
                (w-free-wire! c odd-c2))))
          (w-cx! c minus-f plus-2f)
          (w-cx! c routed plus-2f)
          (w-free-wire! c plus-2f)
          (w-and-uncompute! c minus-f routed sign)
          (let ((s-x-a2 (w-alloc-wire! c "pp-sxa2-")))
            (w-cx! c sign s-x-a2)
            (w-cx! c add-out s-x-a2)
            (w-and-uncompute! c routed d-out s-x-a2)
            (w-cx! c add-out s-x-a2)
            (w-cx! c sign s-x-a2)
            (w-free-wire! c s-x-a2))))
      ;; Clear d_out = target[0] ^ sign ^ source[0] ^ add_out
      (w-cx! c (vector-ref target 0) d-out)
      (w-cx! c sign d-out)
      (w-cx! c (vector-ref source 0) d-out)
      (w-cx! c add-out d-out)
      (w-free-wire! c d-out)
      ;; Erase add_out via windowed phase compare
      (w-cmp-lt-erase! c add-out (w-slice target (- n fk) n)
                                 (w-slice source (- n fk) n) #f)
      (w-free-wire! c add-out)
      (w-cx-all! c sign target))))

;;; ── Ping-Pong Width Schedule (Dynamic Narrowing) ──────────────────

;; Upstream Nov 2026 256-bit secp256k1 PP_WIDTH_SCHEDULE (698 rounds, 259 -> 8).
(define *pp-secp256k1-rle*
  '((259 . 1) (258 . 19) (257 . 5) (256 . 3) (255 . 4) (254 . 4) (253 . 2)
    (252 . 4) (251 . 3) (250 . 5) (249 . 2) (248 . 4) (247 . 3) (246 . 2)
    (245 . 4) (244 . 3) (243 . 3) (242 . 3) (241 . 3) (240 . 3) (239 . 4)
    (238 . 3) (237 . 2) (236 . 4) (235 . 2) (234 . 3) (233 . 2) (232 . 4)
    (231 . 4) (230 . 2) (229 . 3) (228 . 3) (227 . 3) (226 . 2) (225 . 4)
    (224 . 2) (223 . 2) (222 . 3) (221 . 3) (220 . 4) (219 . 3) (218 . 2)
    (217 . 3) (216 . 3) (215 . 3) (214 . 4) (213 . 2) (212 . 2) (211 . 3)
    (210 . 4) (209 . 3) (208 . 2) (207 . 2) (206 . 2) (205 . 3) (204 . 2)
    (203 . 4) (202 . 3) (201 . 3) (200 . 4) (199 . 2) (198 . 2) (197 . 3)
    (196 . 2) (195 . 2) (194 . 4) (193 . 4) (192 . 2) (191 . 3) (190 . 3)
    (189 . 2) (188 . 3) (187 . 2) (186 . 3) (185 . 2) (184 . 3) (183 . 4)
    (182 . 2) (181 . 3) (180 . 4) (179 . 2) (178 . 2) (177 . 3) (176 . 3)
    (175 . 1) (174 . 2) (173 . 2) (172 . 4) (171 . 3) (170 . 2) (169 . 2)
    (168 . 4) (167 . 3) (166 . 3) (165 . 2) (164 . 3) (163 . 3) (162 . 2)
    (161 . 3) (160 . 2) (159 . 3) (158 . 2) (157 . 3) (156 . 2) (155 . 4)
    (154 . 2) (153 . 3) (152 . 2) (151 . 3) (150 . 3) (149 . 2) (148 . 2)
    (147 . 2) (146 . 4) (145 . 4) (144 . 3) (143 . 2) (142 . 2) (141 . 3)
    (140 . 2) (139 . 2) (138 . 2) (137 . 3) (136 . 2) (135 . 4) (134 . 3)
    (133 . 3) (132 . 3) (131 . 2) (130 . 3) (129 . 2) (128 . 4) (127 . 3)
    (126 . 2) (125 . 2) (124 . 3) (123 . 2) (122 . 3) (121 . 3) (120 . 2)
    (119 . 5) (118 . 2) (117 . 3) (116 . 2) (115 . 3) (114 . 4) (113 . 2)
    (112 . 2) (111 . 4) (110 . 2) (109 . 2) (108 . 2) (107 . 2) (106 . 2)
    (105 . 5) (104 . 2) (103 . 2) (102 . 2) (101 . 2) (100 . 4) (99 . 2)
    (98 . 2) (97 . 2) (96 . 3) (95 . 3) (94 . 3) (93 . 2) (92 . 3) (91 . 2)
    (90 . 4) (89 . 3) (88 . 2) (87 . 2) (86 . 4) (85 . 2) (84 . 1) (83 . 4)
    (82 . 2) (81 . 2) (80 . 2) (79 . 3) (78 . 2) (77 . 2) (76 . 3) (75 . 1)
    (74 . 2) (73 . 3) (72 . 3) (71 . 2) (70 . 3) (69 . 3) (68 . 3) (67 . 3)
    (66 . 2) (65 . 3) (64 . 4) (63 . 2) (62 . 2) (61 . 3) (60 . 2) (59 . 2)
    (58 . 2) (57 . 2) (56 . 2) (55 . 3) (54 . 3) (53 . 2) (52 . 3) (51 . 2)
    (50 . 4) (49 . 2) (48 . 2) (47 . 3) (46 . 3) (45 . 2) (44 . 2) (43 . 3)
    (42 . 2) (41 . 2) (40 . 3) (39 . 2) (38 . 2) (37 . 3) (36 . 4) (35 . 2)
    (34 . 3) (33 . 2) (32 . 2) (31 . 2) (30 . 2) (29 . 2) (28 . 4) (27 . 2)
    (26 . 2) (25 . 3) (24 . 2) (23 . 2) (22 . 2) (21 . 3) (20 . 3) (19 . 2)
    (18 . 3) (17 . 2) (16 . 2) (15 . 3) (14 . 2) (13 . 2) (12 . 2) (11 . 2)
    (10 . 2) (9 . 4) (8 . 11)))

(define (pp-expand-rle rle)
  "Expand ((width . count) ...) into a flat vector of per-round widths."
  (let* ((total (let loop ((rs rle) (acc 0))
                  (if (null? rs) acc (loop (cdr rs) (+ acc (cdr (car rs)))))))
         (vec   (make-vector total 0)))
    (let loop ((rs rle) (idx 0))
      (when (pair? rs)
        (let ((w   (car (car rs)))
              (cnt (cdr (car rs))))
          (let fill ((k 0))
            (when (< k cnt)
              (vector-set! vec (+ idx k) w)
              (fill (+ k 1))))
          (loop (cdr rs) (+ idx cnt)))))
    vec))

(define (pingpong-width-schedule n)
  "Return a monotonically non-increasing vector of signed register widths w[0..R-1]
   for bit-width n. Uses upstream's exact 698-round schedule at n = 256, and a
   proven narrowing schedule (w[0] = n+3 down to MIN_WALK_WIDTH = 5) for general n."
  (cond
    ((= n 256)
     (let* ((base  (pp-expand-rle *pp-secp256k1-rle*))
            (b-len (vector-length base))
            (pad   (max 0 *pingpong-width-pad*))
            (tail  (max 0 *pingpong-extra-tail*))
            (w-max (+ n 3)))
       (if (and (= pad 0) (= tail 0))
           base
           (let* ((out   (make-vector (+ b-len tail) 0))
                  (w-end (min w-max (+ (vector-ref base (- b-len 1)) pad))))
             (let loop ((i 0))
               (when (< i b-len)
                 (vector-set! out i (min w-max (+ (vector-ref base i) pad)))
                 (loop (+ i 1))))
             (let loop2 ((i 0))
               (when (< i tail)
                 (vector-set! out (+ b-len i) w-end)
                 (loop2 (+ i 1))))
             out))))
    (else
     (let* ((w0    (+ n 3))
            (min-w 5)
            (R     (max 16 (+ (quotient (* 29 n) 10) 5)))
            (hold  (max 3 (quotient (* 3 R) 10)))
            (vec   (make-vector R w0)))
       (let loop ((r 0))
         (when (< r R)
           (let ((w (if (< r hold)
                        w0
                        (max min-w (- w0 (quotient (* 40 (- r hold)) 100))))))
             (vector-set! vec r w))
           (loop (+ r 1))))
       vec))))

;;; ── Ping-Pong Walk Primitives (Zero Comparators!) ─────────────────

(define (pingpong-odd-lift-fwd! c v p)
  "Lift denominator v in [1, p-1] (in W0 = n+3 signed bits) into an odd signed
   integer in (-p, p) with 0 tape qubits:
     if v is even, v <- v - p (negative, odd); if v is odd, v unchanged (positive, odd).
   Because 0 < den < p, sign(v_odd) == !den[0], so the temporary flag uncomputes
   with a single Clifford CX(v[W0-1], flag)."
  (let ((w0   (vector-length v))
        (flag (w-alloc-wire! c "pp-ol-")))
    (w-x!  c flag)
    (w-cx! c (vector-ref v 0) flag) ; flag = !v[0]
    (w-csub-const! c v p flag)      ; if flag, v -= p (signed two's complement)
    (w-cx! c (vector-ref v (- w0 1)) flag) ; sign bit == flag
    (w-free-wire! c flag)))

(define (pingpong-odd-lift-rev! c v p)
  "Exact inverse of pingpong-odd-lift-fwd!: restores canonical den in [1, p-1]."
  (let ((w0   (vector-length v))
        (flag (w-alloc-wire! c "pp-olr-")))
    (w-cx! c (vector-ref v (- w0 1)) flag) ; recover flag = [v < 0]
    (w-cadd-const! c v p flag)             ; if flag, v += p
    (w-cx! c (vector-ref v 0) flag)        ; flag ^= den[0]
    (w-x!  c flag)                         ; flag = 0
    (w-free-wire! c flag)))

(define (pingpong-walk-add! c sign source target target0-is-one?)
  "Comparison-free Ping-Pong signed add on bit-0-parked slices (bits 1..w-1):
     target_full <- (target_full + (-1)^sign * source_full) mod 2^w
   Precondition:
     - forward (target0-is-one? = #t): source[0] = s1, target[0] = t1, sign = t1 ^ s1
       (both full values odd, so sum == 2 mod 4).
     - reverse (target0-is-one? = #f): target_full = 2 * odd_val (bit 0 = 0, bit 1 = 1),
       sign already X-flipped to (1 - sign_fwd).
   In BOTH directions the carry into bit 2 is identically source[0] = s1 (no
   carry wire needed for bits 0..1!). Uses only (m - 2) Toffoli."
  (let ((m (vector-length source)))
    (let ((src-hi (w-slice source 1 m))
          (tgt-hi (w-slice target 1 m))
          (s1     (vector-ref source 0))
          (t1     (vector-ref target 0)))
      ;; Complement sandwich on bits 2..m; bit 1 handled directly (0 Toffoli)
      (w-cx-all! c sign tgt-hi)
      (w-gidney-add! c src-hi tgt-hi s1 #f)
      (w-cx! c s1 t1)
      (w-cx! c sign t1)
      (when target0-is-one? (w-x! c t1))
      (w-cx-all! c sign tgt-hi))))

;;; ── Mutable Walk State (Dynamic Narrowing + LIFO den-wire Borrowing) ─

;; Walk state vector:
;;   0: u-vec     — vector of length W0 holding current live wires of u (indices >= cur-w are #f)
;;   1: v-vec     — vector of length W0 holding current live wires of v (indices >= cur-w are #f)
;;   2: cur-w     — current active width of u and v
;;   3: n         — bit-width of prime p
;;   4: v-free    — LIFO stack of cleared clean |0> wires inside caller's den-reg (available for tape!)
;;   5: tape      — vector of length R holding (cons wire borrowed-from-den?) for each round
;;   6: den-wires — original wire-vector of den-reg[0..n-1] (so grow_to restores exact den wires!)

(define (wk-u st)          (vector-ref st 0))
(define (wk-v st)          (vector-ref st 1))
(define (wk-w st)          (vector-ref st 2))
(define (wk-n st)          (vector-ref st 3))
(define (wk-vfree st)      (vector-ref st 4))
(define (wk-tape st)       (vector-ref st 5))
(define (wk-den-wires st)  (vector-ref st 6))
(define (set-wk-w! st v)     (vector-set! st 2 v))
(define (set-wk-vfree! st v) (vector-set! st 4 v))

(define (pp-tape-alloc! c st r)
  "Allocate 1 tape wire for round r: borrows a cleared den-reg wire (LIFO) if
   available (0 extra peak qubits!), else allocates a fresh 1-qubit register."
  (let ((vf (wk-vfree st)))
    (if (pair? vf)
        (let ((w (car vf)))
          (set-wk-vfree! st (cdr vf))
          (vector-set! (wk-tape st) r (cons w #t))
          w)
        (let ((w (w-alloc-wire! c "pp-tp-")))
          (vector-set! (wk-tape st) r (cons w #f))
          w))))

(define (pp-tape-free! c st r)
  "Release round r's tape wire (already uncomputed to |0>).
   If borrowed from den-reg, pushes back onto v-free; else frees its 1-qubit reg."
  (let* ((entry (vector-ref (wk-tape st) r))
         (w     (car entry))
         (borr? (cdr entry)))
    (vector-set! (wk-tape st) r #f)
    (if borr?
        (set-wk-vfree! st (cons w (wk-vfree st)))
        (w-free-wire! c w))))

(define (pp-tape-wire st r)
  (car (vector-ref (wk-tape st) r)))

(define (pp-shrink-to! c st target-w)
  "Shrink u and v down to target-w by clearing sign-copy high bits:
   - u's dropped wires are freed immediately to the allocator pool!
   - v's dropped extension wires (>= n) are freed immediately!
   - v's dropped den-reg wires (< n) are pushed onto v-free for LIFO tape reuse!"
  (let ((u (wk-u st))
        (v (wk-v st))
        (n (wk-n st)))
    (let loop ((w (wk-w st)))
      (when (> w target-w)
        (let ((top (- w 1))
              (sub (- w 2)))
          (w-cx! c (vector-ref u sub) (vector-ref u top))
          (w-cx! c (vector-ref v sub) (vector-ref v top))
          (w-free-wire! c (vector-ref u top))
          (vector-set! u top #f)
          (if (>= top n)
              (w-free-wire! c (vector-ref v top))
              (set-wk-vfree! st (cons (vector-ref v top) (wk-vfree st))))
          (vector-set! v top #f))
        (set-wk-w! st (- w 1))
        (loop (- w 1))))))

(define (pp-grow-to! c st target-w)
  "Exact inverse of pp-shrink-to!: grow u and v back up to target-w via sign
   extension. Reclaims den-reg wires (< n) directly (guaranteed |0> by LIFO order)."
  (let ((u    (wk-u st))
        (v    (wk-v st))
        (n    (wk-n st))
        (denw (wk-den-wires st)))
    (let loop ((w (wk-w st)))
      (when (< w target-w)
        (let ((new-u (w-alloc-wire! c "pp-ug-"))
              (new-v (if (>= w n)
                         (w-alloc-wire! c "pp-vg-")
                         ;; Reclaim exact original den-reg wire w (already |0>!)
                         (vector-ref denw w))))
          ;; If reclaimed from den-reg, remove it from v-free (it's the exact wire
          ;; restored by prior LIFO tape frees)
          (when (< w n)
            (set-wk-vfree! st (pp-remove-wire (wk-vfree st) new-v)))
          (w-cx! c (vector-ref u (- w 1)) new-u)
          (w-cx! c (vector-ref v (- w 1)) new-v)
          (vector-set! u w new-u)
          (vector-set! v w new-v))
        (set-wk-w! st (+ w 1))
        (loop (+ w 1))))))

(define (pp-remove-wire lst target)
  "Remove first wire matching target from list lst."
  (cond
    ((null? lst) (error "pp-remove-wire: expected wire not in v-free" target))
    ((w-eq? (car lst) target) (cdr lst))
    (else (cons (car lst) (pp-remove-wire (cdr lst) target)))))

(define (park-odd-bits! c st)
  "Park u[0] and v[0] (both constant |1> after odd-lift!):
   clear each to |0>, free u[0], and push v[0] (den-reg[0]) onto v-free."
  (let ((u (wk-u st))
        (v (wk-v st)))
    (w-x! c (vector-ref u 0))
    (w-free-wire! c (vector-ref u 0))
    (vector-set! u 0 #f)
    (w-x! c (vector-ref v 0))
    (set-wk-vfree! st (cons (vector-ref v 0) (wk-vfree st)))
    (vector-set! v 0 #f)))

(define (unpark-odd-bits! c st)
  "Exact inverse of park-odd-bits!: restore u[0]=|1> and v[0]=den-reg[0]=|1>."
  (let* ((u    (wk-u st))
         (v    (wk-v st))
         (u0   (w-alloc-wire! c "pp-u0r-"))
         (v0   (vector-ref (wk-den-wires st) 0)))
    (set-wk-vfree! st (pp-remove-wire (wk-vfree st) v0))
    (w-x! c v0)
    (vector-set! v 0 v0)
    (w-x! c u0)
    (vector-set! u 0 u0)))

(define (pingpong-loan-terminal! c st)
  "At terminal state u, v in {+1, -1}, every bit 1..w-2 equals the sign bit w-1.
   Clear and free u[1..w-2] during replay to minimize peak qubits."
  (let* ((u  (wk-u st))
         (w  (wk-w st))
         (sg (vector-ref u (- w 1))))
    (let loop ((i 1))
      (when (< i (- w 1))
        (w-cx! c sg (vector-ref u i))
        (w-free-wire! c (vector-ref u i))
        (vector-set! u i #f)
        (loop (+ i 1))))))

(define (pingpong-restore-terminal! c st)
  "Exact inverse of pingpong-loan-terminal!: rebuild u[1..w-2] from u[w-1]."
  (let* ((u  (wk-u st))
         (w  (wk-w st))
         (sg (vector-ref u (- w 1))))
    (let loop ((i (- w 2)))
      (when (>= i 1)
        (let ((q (w-alloc-wire! c "pp-utr-")))
          (w-cx! c sg q)
          (vector-set! u i q))
        (loop (- i 1))))))

(define (pingpong-walk-fwd! c st sched)
  "Run all R forward Ping-Pong walk rounds with dynamic narrowing.
   ZERO comparators: sign_r = target[1] ^ source[1] via 2 CNOTs."
  (let ((R (vector-length sched))
        (u (wk-u st))
        (v (wk-v st)))
    (let loop ((r 0))
      (when (< r R)
        (let ((w (vector-ref sched r)))
          (pp-shrink-to! c st w)
          (let* ((src  (if (= (remainder r 2) 0) (w-slice u 1 w) (w-slice v 1 w)))
                 (tgt  (if (= (remainder r 2) 0) (w-slice v 1 w) (w-slice u 1 w)))
                 (m    (- w 1))
                 (sign (pp-tape-alloc! c st r)))
            ;; Pure Clifford sign extraction (NO comparator!)
            (w-cx! c (vector-ref tgt 0) sign)
            (w-cx! c (vector-ref src 0) sign)
            ;; Target <- (target + (-1)^sign * source) / 2
            (pingpong-walk-add! c sign src tgt #t)
            (w-rotate-down! c tgt)
            (w-x!  c (vector-ref tgt (- m 1)))
            (w-cx! c (vector-ref tgt (- m 2)) (vector-ref tgt (- m 1)))))
        (loop (+ r 1))))))

(define (pingpong-walk-rev! c st sched)
  "Exact inverse of pingpong-walk-fwd!: cleanly uncomputes all tape qubits and
   restores (u, v) to their post-odd-lift, bit-0-parked state."
  (let ((R (vector-length sched))
        (u (wk-u st))
        (v (wk-v st)))
    (let loop ((r (- R 1)))
      (when (>= r 0)
        (let ((w (vector-ref sched r)))
          (pp-grow-to! c st w)
          (let* ((src  (if (= (remainder r 2) 0) (w-slice u 1 w) (w-slice v 1 w)))
                 (tgt  (if (= (remainder r 2) 0) (w-slice v 1 w) (w-slice u 1 w)))
                 (m    (- w 1))
                 (sign (pp-tape-wire st r)))
            ;; Undo halving rotation (bit 1 of 2*odd is 1)
            (w-cx! c (vector-ref tgt (- m 2)) (vector-ref tgt (- m 1)))
            (w-rotate-up! c tgt)
            (w-x!  c (vector-ref tgt 0))
            ;; Undo signed add (flip sign -> subtract)
            (w-x! c sign)
            (pingpong-walk-add! c sign src tgt #f)
            (w-x! c sign)
            ;; Uncompute sign qubit (Clifford CX) and free
            (w-cx! c (vector-ref tgt 0) sign)
            (w-cx! c (vector-ref src 0) sign)
            (pp-tape-free! c st r)))
        (loop (- r 1))))))

;;; ── Ping-Pong Replay & Endpoint ───────────────────────────────────

(define (pp-resolve-replay-mode n)
  (cond
    ((eq? *pingpong-replay-mode* 'exact)    'exact)
    ((eq? *pingpong-replay-mode* 'pm-fused) 'pm-fused)
    (else (if (>= n 64) 'pm-fused 'exact))))

(define (pp-replay-div! c st coeff num p mode)
  "Replay tape forward on (coeff, num) as modular add-sub-halve rounds."
  (let* ((R  (vector-length (wk-tape st)))
         (pm (eq? mode 'pm-fused)))
    ;; Round 0: target = num, source = coeff (= 0) -> num <- num / 2 mod p
    (if pm
        (pp-mod-halve-pm! c num p *pingpong-fold-window*)
        (pp-mod-halve-exact! c num p))
    ;; Round 1: target = coeff (= 0), source = num -> coeff <- ((-1)^s1 * num) / 2 mod p
    (when (> R 1)
      (let ((s1 (pp-tape-wire st 1)))
        (w-cx-pairs! c num coeff)
        (w-cond-mod-negate! c s1 coeff p mode)
        (if pm
            (pp-mod-halve-pm! c coeff p *pingpong-fold-window*)
            (pp-mod-halve-exact! c coeff p))))
    ;; Rounds 2 .. R-1
    (let loop ((r 2))
      (when (< r R)
        (let ((sign (pp-tape-wire st r))
              (src  (if (= (remainder r 2) 0) coeff num))
              (tgt  (if (= (remainder r 2) 0) num coeff)))
          (if pm
              (pp-replay-add-halve-pm-fused! c sign src tgt p)
              (pp-replay-add-halve-exact!    c sign src tgt p)))
        (loop (+ r 1))))))

(define (pp-replay-mul! c st coeff num p mode)
  "Exact time-reverse of pp-replay-div!: replay tape backward as modular
   double-add-sub rounds (turns Ping-Pong into modular multiplication)."
  (let* ((R  (vector-length (wk-tape st)))
         (pm (eq? mode 'pm-fused)))
    ;; Rounds R-1 down to 2
    (let loop ((r (- R 1)))
      (when (>= r 2)
        (let ((sign (pp-tape-wire st r))
              (src  (if (= (remainder r 2) 0) coeff num))
              (tgt  (if (= (remainder r 2) 0) num coeff)))
          (w-x! c sign)
          (if pm
              (pp-replay-double-add-pm-fused! c sign src tgt p)
              (pp-replay-double-add-exact!    c sign src tgt p))
          (w-x! c sign))
        (loop (- r 1))))
    ;; Round 1 inverse: double coeff, un-negate, un-copy num -> coeff = 0!
    (when (> R 1)
      (let ((s1 (pp-tape-wire st 1)))
        (if pm
            (pp-mod-double-pm! c coeff p *pingpong-fold-window*)
            (pp-mod-double-exact! c coeff p))
        (w-cond-mod-negate! c s1 coeff p mode)
        (w-cx-pairs! c num coeff)))
    ;; Round 0 inverse: double num
    (if pm
        (pp-mod-double-pm! c num p *pingpong-fold-window*)
        (pp-mod-double-exact! c num p))))

(define (pingpong-endpoint! c st coeff num p direction mode)
  "At terminal state u, v in {+1, -1}:
     'div: negate coeff by u_sign, negate num by v_sign, XOR num into coeff (clears coeff to |0>).
     'mul: exact reverse — XOR num into coeff, negate num by v_sign, negate coeff by u_sign."
  (let* ((w     (wk-w st))
         (u-sg  (vector-ref (wk-u st) (- w 1)))
         (v-sg  (vector-ref (wk-v st) (- w 1))))
    (cond
      ((eq? direction 'div)
       (w-cond-mod-negate! c u-sg coeff p mode)
       (w-cond-mod-negate! c v-sg num p mode)
       (w-cx-pairs! c num coeff))
      ((eq? direction 'mul)
       (w-cx-pairs! c num coeff)
       (w-cond-mod-negate! c v-sg num p mode)
       (w-cond-mod-negate! c u-sg coeff p mode))
      (else (error "pingpong-endpoint!: unknown direction" direction)))))

;;; ── Top-level Ping-Pong Frame (`pingpong-mod-div!` & `pingpong-mod-mul!`) ──

(define (pingpong-run! c num-reg den-reg n p direction opts)
  "Shared reversible Ping-Pong frame for both 'div and 'mul directions.
   - num-reg: n-bit unsigned integer in [0, p)
   - den-reg: n-bit unsigned integer in [1, p-1] (restored bit-exact on exit!)
   - ZERO comparators in the GCD walk, ZERO ancilla garbage, ZERO phase garbage."
  (let* ((w0        (+ n 3))
         (sched     (if (and (pair? opts) (vector? (car opts)))
                        (car opts)
                        (pingpong-width-schedule n)))
         (R         (vector-length sched))
         (mode      (pp-resolve-replay-mode n))
         (num-wires (w-reg->wvec num-reg n))
         (den-wires (w-reg->wvec den-reg n))
         (u-vec     (make-vector w0 #f))
         (v-vec     (make-vector w0 #f))
         (p-bv      (pp-int->bitvec p n)))
    ;; Allocate u as W0 individual 1-qubit registers (enables exact per-bit freeing)
    (let loop-u ((i 0))
      (when (< i w0)
        (let ((q (w-alloc-wire! c "pp-u-")))
          (when (and (< i n) (= (vector-ref p-bv i) 1))
            (w-x! c q))
          (vector-set! u-vec i q))
        (loop-u (+ i 1))))
    ;; Build v from den-reg[0..n-1] + 3 extension wires
    (let loop-v ((i 0))
      (when (< i w0)
        (vector-set! v-vec i
                     (if (< i n)
                         (vector-ref den-wires i)
                         (w-alloc-wire! c "pp-ve-")))
        (loop-v (+ i 1))))
    (let ((st (vector u-vec v-vec w0 n '() (make-vector R #f) den-wires)))
      ;; 1. Odd lift + park bit 0
      (pingpong-odd-lift-fwd! c v-vec p)
      (park-odd-bits! c st)
      ;; 2. Forward Ping-Pong walk (comparison-free + dynamic narrowing)
      (pp-phase-enter! "pp-walk-fwd")
      (pingpong-walk-fwd! c st sched)
      (pp-phase-leave!)
      ;; 3. Loan terminal sign-copies of u, allocate coeff, run replay + endpoint
      (pingpong-loan-terminal! c st)
      (pp-phase-enter! (if (eq? direction 'div) "pp-replay-div" "pp-replay-mul"))
      (let* ((coeff-pair (w-alloc-wvec! c "pp-coef-" n))
             (coeff      (cdr coeff-pair)))
        (cond
          ((eq? direction 'div)
           (pp-replay-div!     c st coeff num-wires p mode)
           (pingpong-endpoint! c st coeff num-wires p 'div mode))
          (else
           (pingpong-endpoint! c st coeff num-wires p 'mul mode)
           (pp-replay-mul!     c st coeff num-wires p mode)))
        (w-free-wvec! c coeff-pair))
      (pp-phase-leave!)
      (pingpong-restore-terminal! c st)
      ;; 4. Reverse Ping-Pong walk (cleanly uncomputes tape, grows u & v back)
      (pp-phase-enter! "pp-walk-rev")
      (pingpong-walk-rev! c st sched)
      (pp-phase-leave!)
      ;; 5. Grow back to W0, unpark bit 0, undo odd lift -> den restored bit-exact!
      (pp-grow-to! c st w0)
      (unpark-odd-bits! c st)
      (pingpong-odd-lift-rev! c v-vec p)
      ;; 6. Free v extension wires and unload/free u
      (let loop-fv ((i (- w0 1)))
        (when (>= i n)
          (w-free-wire! c (vector-ref v-vec i))
          (loop-fv (- i 1))))
      (let loop-fu ((i (- w0 1)))
        (when (>= i 0)
          (let ((q (vector-ref u-vec i)))
            (when (and (< i n) (= (vector-ref p-bv i) 1))
              (w-x! c q))
            (w-free-wire! c q))
          (loop-fu (- i 1)))))))

(define (pingpong-mod-div! c num-reg den-reg n p . opts)
  "Comparison-free Ping-Pong GCD modular divider:
     (num, den) -> (num * den^{-1} mod p, den)
   Zero quantum comparators in the walk, exact den restoration, 0 ancilla/phase."
  (pingpong-run! c num-reg den-reg n p 'div opts))

(define (pingpong-mod-mul! c num-reg den-reg n p . opts)
  "Exact time-reverse of pingpong-mod-div!:
     (num, den) -> (num * den mod p, den)
   Zero quantum comparators in the walk, exact den restoration, 0 ancilla/phase."
  (pingpong-run! c num-reg den-reg n p 'mul opts))


;;; ══════════════════════════════════════════════════════════════════
;;; PART 2: Leapfrog 3+1 Deep/Flat Tick + 2-Stage Trailing-Zero Barrel
;;; ══════════════════════════════════════════════════════════════════
;;;
;;; Ports upstream Nov 2026's `leapfrog.rs` and `strip_barrel.rs`:
;;;   - Rails R0, R1 are odd signed two's-complement integers of width w >= 6.
;;;   - One Leapfrog 3+1 tick updates target `tr` from source `br`:
;;;       * 3 forced Clifford Ping-Pong steps:
;;;           s_i = tr[1] ^ br[1];  tr <- (tr + (-1)^{s_i} * br) / 2
;;;       * 1 deep/flat choice step (s3):
;;;           Two candidates (tr +- br) are even and one is == 0 mod 4 ("deep").
;;;           Take deep iff v_2(deep) <= 4 (and optionally not (e=1 & equal signs));
;;;           otherwise take flat (v_2 = 1).
;;;           tr <- (tr + (-1)^{s3} * br) / 2  ->  e = v_2(tr) in {0, 1, 2, 3}.
;;;       * Trailing-zero barrel:
;;;           Extract (k1, k2) = (e & 1, e >> 1) and arithmetic right-shift tr by e,
;;;           restoring tr to an odd signed integer!
;;;   - Letter per tick: 6 qubits (s0, s1, s2, s3, k1, k2).

;;; ── 2-Stage Conditional Right-Shift Barrel ────────────────────────

(define (strip-barrel-2stage-fwd! c k1 k2 tr)
  "Explicit 2-stage conditional arithmetic right-shift barrel:
     tr <- tr >>_arith (k1 + 2*k2)
   Precondition: low e = k1 + 2*k2 bits of tr are provably |0>, width w >= 5.
   Stage 1 (k1): conditional shift right by 1 + sign-fill top bit.
   Stage 2 (k2): conditional shift right by 2 + sign-fill top 2 bits."
  (let ((w (vector-length tr)))
    ;; Stage 1: shift right by 1 when k1 = 1
    (let loop1 ((j 0))
      (when (< j (- w 1))
        (w-cswap! c k1 (vector-ref tr j) (vector-ref tr (+ j 1)))
        (loop1 (+ j 1))))
    (w-ccx! c k1 (vector-ref tr (- w 2)) (vector-ref tr (- w 1)))
    ;; Stage 2: shift right by 2 when k2 = 1
    (let loop2 ((j 0))
      (when (< j (- w 2))
        (w-cswap! c k2 (vector-ref tr j) (vector-ref tr (+ j 2)))
        (loop2 (+ j 1))))
    (w-ccx! c k2 (vector-ref tr (- w 3)) (vector-ref tr (- w 2)))
    (w-ccx! c k2 (vector-ref tr (- w 3)) (vector-ref tr (- w 1)))))

(define (strip-barrel-2stage-rev! c k1 k2 tr)
  "Exact op-for-op inverse of strip-barrel-2stage-fwd!:
     tr <- tr << (k1 + 2*k2), restoring the e low |0> bits."
  (let ((w (vector-length tr)))
    ;; Undo Stage 2
    (w-ccx! c k2 (vector-ref tr (- w 3)) (vector-ref tr (- w 1)))
    (w-ccx! c k2 (vector-ref tr (- w 3)) (vector-ref tr (- w 2)))
    (let loop2 ((j (- w 3)))
      (when (>= j 0)
        (w-cswap! c k2 (vector-ref tr j) (vector-ref tr (+ j 2)))
        (loop2 (- j 1))))
    ;; Undo Stage 1
    (w-ccx! c k1 (vector-ref tr (- w 2)) (vector-ref tr (- w 1)))
    (let loop1 ((j (- w 2)))
      (when (>= j 0)
        (w-cswap! c k1 (vector-ref tr j) (vector-ref tr (+ j 1)))
        (loop1 (- j 1))))))

;;; ── 3-Reflection 1.5w-Toffoli Strip Barrel (leapfrog.rs / strip_barrel.rs) ──

(define (pp-refl-pairs n x)
  "Pairs (i . j) with i < j and j = (x - i) mod n for reflection rho_x."
  (let loop ((i 0) (acc '()))
    (if (= i n)
        (reverse acc)
        (let* ((d (- x i))
               (r (remainder d n))
               (j (if (< r 0) (+ r n) r)))
          (if (< i j)
              (loop (+ i 1) (cons (cons i j) acc))
              (loop (+ i 1) acc))))))

(define (strip-barrel-rot4! c k1 k2 tr inverse?)
  "4-way cyclic rotation out[i] = in[(i + e) mod w] (e = k1 + 2*k2) using
   Nov 2026's 3 controlled reflections (rho_1[k1], rho_0[k1^k2], rho_-2[k2]):
   1.5w - 2 Fredkins instead of 2w - 3."
  (let* ((w     (vector-length tr))
         (r1    (pp-refl-pairs w 1))
         (r0    (pp-refl-pairs w 0))
         (rm2   (pp-refl-pairs w -2))
         (apply-stage
           (lambda (kind pairs)
             (let ((ctrl (if (= kind 1) k1 k2)))
               (when (= kind 2) (w-cx! c k1 k2))
               (for-each (lambda (p)
                           (w-cswap! c ctrl (vector-ref tr (car p))
                                            (vector-ref tr (cdr p))))
                         pairs)
               (when (= kind 2) (w-cx! c k1 k2))))))
    (if (not inverse?)
        (begin
          (apply-stage 1 r1)
          (apply-stage 2 r0)
          (apply-stage 3 rm2))
        (begin
          (apply-stage 3 rm2)
          (apply-stage 2 r0)
          (apply-stage 1 r1)))))

(define (strip-barrel-sign-fill! c k1 k2 tr)
  "XOR sign bit tr[w-1] into low e = k1 + 2*k2 wires of tr (self-inverse).
   4 Toffoli (1 AND + 3 CCX, HMR uncompute of AND)."
  (let* ((w  (vector-length tr))
         (sg (vector-ref tr (- w 1)))
         (a  (w-and-new! c k1 k2)))
    (w-cx!  c k1 a)
    (w-cx!  c k2 a)              ; a = [e >= 1]
    (w-ccx! c a sg (vector-ref tr 0))
    (w-cx!  c k2 a)
    (w-cx!  c k1 a)              ; a = [e == 3]
    (w-ccx! c k2 sg (vector-ref tr 1))
    (w-ccx! c a sg (vector-ref tr 2))
    (w-and-uncompute! c a k1 k2)))

;;; ── Pascal-Basis SL_2(F_2[z]) 3-Block Rail Barrel (0 extra Q, -5 T fwd / -4 T rev) ──

(define *sl2-rail-cache* (make-hash-table))

(define (sl2-bit-disjoint? a b)
  "True iff (a & b) == 0 for non-negative integers a, b."
  (let loop ((x a) (y b))
    (cond
      ((or (= x 0) (= y 0)) #t)
      ((and (= (remainder x 2) 1) (= (remainder y 2) 1)) #f)
      (else (loop (quotient x 2) (quotient y 2))))))

(define (sl2-binv-dc lo hi acc)
  "Append O(n log n) divide-and-conquer Binv (z = t^2 / (1 + t)) CNOT pairs onto `acc` (reversed)."
  (let ((len (- hi lo)))
    (cond
      ((<= len 1) acc)
      ((= len 2)
       (cons (cons (+ lo 1) lo) (cons (cons lo (+ lo 1)) acc)))
      (else
       (let* ((h   (let lp-h ((p 1)) (if (< (* 4 p) len) (lp-h (* 2 p)) p)))
              (mid (+ lo (* 2 h)))
              (a1  (let lp-m ((i (- hi 1)) (ac acc))
                     (if (< i mid) ac (lp-m (- i 1) (cons (cons (- i h) i) ac)))))
              (a2  (sl2-binv-dc lo mid a1))
              (a3  (cons (cons (- mid 2) mid) a2)))
         (sl2-binv-dc mid hi a3))))))

(define (sl2-make-rail-plan jn)
  "Build cached O(jn log jn) Pascal + Binv CNOT basis transform and top-lane set for SL_2 rail_rot4."
  (let ((cnots '()))
    ;; 1. Pascal butterfly: v[j - step] ^= v[j] for step = 1, 2, 4, ...
    (let loop-s ((step 1))
      (when (< step jn)
        (let loop-b ((base step))
          (when (< base jn)
            (let ((lim (min jn (+ base step))))
              (let loop-j ((j base))
                (when (< j lim)
                  (set! cnots (cons (cons j (- j step)) cnots))
                  (loop-j (+ j 1)))))
            (loop-b (+ base (* 2 step)))))
        (loop-s (* step 2))))
    ;; 2. O(jn log jn) divide-and-conquer Binv (z = t^2 / (1 + t))
    (set! cnots (sl2-binv-dc 0 jn cnots))
    ;; 3. Top lanes contributing to t^{jn-1} (= tr[0]) via Lucas's theorem
    (let* ((m-slots (quotient (+ jn 1) 2))
           (top-lanes
             (let lp-k ((k 0) (acc '()))
               (if (= k m-slots)
                   (reverse acc)
                   (let ((d (- (- jn 1) (* 2 k))))
                     (if (< (+ (* 2 k) 1) jn)
                         (let* ((b0 (cond ((= k 0) (<= d 1))
                                          ((= k 1) (= d 0))
                                          (else (sl2-bit-disjoint? d (- k 2)))))
                                (b1 (if (= k 0) (= d 0) (sl2-bit-disjoint? d (- k 1))))
                                (a1 (if b0 (cons (* 2 k) acc) acc))
                                (a2 (if b1 (cons (+ (* 2 k) 1) a1) a1)))
                           (lp-k (+ k 1) a2))
                         (lp-k (+ k 1) (if (= d 0) (cons (* 2 k) acc) acc)))))))
           (even-top
             (let lp-e ((ls top-lanes) (best #f))
               (if (null? ls)
                   best
                   (let ((r (car ls)))
                     (lp-e (cdr ls) (if (= (remainder r 2) 0) r best))))))
           (top-has-1? (if (memv 1 top-lanes) #t #f))
           (fwd-cnots  (reverse cnots))
           (rev-cnots  cnots))
      (vector fwd-cnots rev-cnots top-lanes even-top top-has-1?))))

(define (sl2-get-rail-plan jn)
  (if (hash-table-exists? *sl2-rail-cache* jn)
      (hash-table-ref *sl2-rail-cache* jn)
      (let ((pl (sl2-make-rail-plan jn)))
        (hash-table-set! *sl2-rail-cache* jn pl)
        pl)))

(define (sl2-emit-t0! c k1 s q m-full)
  (let lp1 ((k 0))
    (when (< k m-full)
      (w-cx! c (vector-ref q (* 2 k)) (vector-ref q (+ (* 2 k) 1)))
      (w-cx! c (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
      (lp1 (+ k 1))))
  (let lp2 ((k 0))
    (when (< k m-full)
      (w-ccx! c k1 (vector-ref q (+ (* 2 k) 1)) (vector-ref q (* 2 k)))
      (lp2 (+ k 1))))
  (let lp3 ((k (- m-full 1)))
    (when (>= k 0)
      (w-cx! c (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
      (w-cx! c (vector-ref q (* 2 k)) (vector-ref q (+ (* 2 k) 1)))
      (lp3 (- k 1)))))

(define (strip-barrel-fwd! c k1 k2 tr)
  "Pascal-basis SL_2(F_2[z]) 3-block trailing-zero rail barrel:
     tr <- tr >>_arith (k1 + 2*k2)
   Precondition: low e = k1 + 2*k2 bits of tr are provably |0>, tr[e] = |1> (odd result), w >= 5.
   Eliminates sign-fill (-4 T) + MBU-free boundary gate (-1 T in streaming mode):
   saves -5 T/call (383/9/5 T at w=257/8/5), 0 extra ancilla qubits."
  (let* ((w          (vector-length tr))
         (jn         (- w 1))
         (m-full     (quotient jn 2))
         (rem        (remainder jn 2))
         (s          (vector-ref tr (- w 1)))
         (q          (make-vector jn #f))
         (pl         (sl2-get-rail-plan jn))
         (cnots      (vector-ref pl 0))
         (cnots-rev  (vector-ref pl 1))
         (top-lanes  (vector-ref pl 2))
         (even-top   (vector-ref pl 3))
         (top-has-1? (vector-ref pl 4))
         (stream?    (pp-streaming? c)))
    (let lp-q ((j 0))
      (when (< j jn)
        (vector-set! q j (vector-ref tr (- w 2 j)))
        (lp-q (+ j 1))))
    (for-each (lambda (p) (w-cx! c (vector-ref q (car p)) (vector-ref q (cdr p)))) cnots)
    (if (= rem 0)
        (begin
          (w-cx! c s (vector-ref q 1))
          (sl2-emit-t0! c k1 s q m-full)
          (cond
            ((and stream? even-top)
             (let* ((e-free even-top)
                    (kf     (quotient e-free 2)))
               ;; Full T_1 (ctrl = k1 ^ k2)
               (w-cx! c k1 k2)
               (let lp1 ((k (- m-full 1)))
                 (when (>= k 0)
                   (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
                   (lp1 (- k 1))))
               (w-cx! c k1 k2)
               ;; T_2 (ctrl = k2) for k != kf
               (let lp2 ((k (- m-full 1)))
                 (when (>= k 0)
                   (when (not (= k kf))
                     (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k))))
                   (lp2 (- k 1))))
               ;; MBU-free T_2(kf) via HMR + CZ_if
               (let ((src (if (= kf 0) s (vector-ref q (+ (* 2 (- kf 1)) 1))))
                     (tgt (vector-ref q e-free))
                     (m   (pp-alloc-bit! c)))
                 (for-each (lambda (r) (when (not (= r e-free)) (w-cx! c (vector-ref q r) tgt))) top-lanes)
                 (when top-has-1? (w-cx! c s tgt))
                 (w-x! c tgt)
                 (w-hmr! c tgt m)
                 (w-cz-if! c k2 src m)
                 (pp-free-bit! c m)
                 (w-x! c tgt)
                 (when top-has-1? (w-cx! c s tgt))
                 (for-each (lambda (r) (when (not (= r e-free)) (w-cx! c (vector-ref q r) tgt))) (reverse top-lanes)))))
            (stream?
             (let ((o-free (- (* 2 m-full) 1)))
               ;; T_1 for k < m-full - 1
               (w-cx! c k1 k2)
               (let lp1 ((k (- m-full 2)))
                 (when (>= k 0)
                   (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
                   (lp1 (- k 1))))
               (w-cx! c k1 k2)
               ;; MBU-free T_1(m-full - 1) before T_2
               (let ((src (if (= m-full 1) s (vector-ref q (* 2 (- m-full 2)))))
                     (tgt (vector-ref q o-free))
                     (m   (pp-alloc-bit! c)))
                 (for-each (lambda (r) (when (not (= r o-free)) (w-cx! c (vector-ref q r) tgt))) top-lanes)
                 (when top-has-1? (w-cx! c s tgt))
                 (w-x! c tgt)
                 (w-hmr! c tgt m)
                 (w-cx! c k1 k2)
                 (w-cz-if! c k2 src m)
                 (w-cx! c k1 k2)
                 (pp-free-bit! c m)
                 (w-x! c tgt)
                 (when top-has-1? (w-cx! c s tgt))
                 (for-each (lambda (r) (when (not (= r o-free)) (w-cx! c (vector-ref q r) tgt))) (reverse top-lanes)))
               ;; Full T_2
               (let lp2 ((k (- m-full 1)))
                 (when (>= k 0)
                   (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k)))
                   (lp2 (- k 1))))))
            (else
             ;; Non-streaming fallback: full T_1 + full T_2
             (w-cx! c k1 k2)
             (let lp1 ((k (- m-full 1)))
               (when (>= k 0)
                 (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
                 (lp1 (- k 1))))
             (w-cx! c k1 k2)
             (let lp2 ((k (- m-full 1)))
               (when (>= k 0)
                 (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k)))
                 (lp2 (- k 1))))))
          (w-cx! c s (vector-ref q 1)))
        ;; rem == 1 (odd jn, e.g. w=8): erase [e==0] on q[2*m-full] before T_0/T_1/T_2
        (let* ((top-q (* 2 m-full))
               (tq    (vector-ref q top-q)))
          (for-each (lambda (r) (when (not (= r top-q)) (w-cx! c (vector-ref q r) tq))) top-lanes)
          (w-x! c tq)
          (if stream?
              (let ((m (pp-alloc-bit! c)))
                (w-hmr! c tq m)
                (w-z-if! c k1 m)
                (w-z-if! c k2 m)
                (w-cz-if! c k1 k2 m)
                (pp-free-bit! c m))
              (begin
                (w-cx! c k1 tq)
                (w-cx! c k2 tq)
                (w-ccx! c k1 k2 tq)))
          (w-cx! c s (vector-ref q 1))
          (sl2-emit-t0! c k1 s q m-full)
          (w-cx! c k1 k2)
          (let lp1 ((k (- m-full 1)))
            (when (>= k 0)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
              (lp1 (- k 1))))
          (w-cx! c k1 k2)
          (let lp2 ((k (- m-full 1)))
            (when (>= k 0)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k)))
              (lp2 (- k 1))))
          (w-cx! c s (vector-ref q 1))
          (w-x! c tq)
          (for-each (lambda (r) (when (not (= r top-q)) (w-cx! c (vector-ref q r) tq))) top-lanes)))
    (for-each (lambda (p) (w-cx! c (vector-ref q (car p)) (vector-ref q (cdr p)))) cnots-rev)))

(define (strip-barrel-rev! c k1 k2 tr)
  "Exact inverse of strip-barrel-fwd! via Pascal-basis SL_2(F_2[z]) 3-block rail barrel:
     tr <- tr << (k1 + 2*k2), restoring the e low |0> bits (precondition: tr[0] = |1>).
   Saves -4 T/call (384/10/6 T at w=257/8/5), 0 extra ancilla qubits."
  (let* ((w         (vector-length tr))
         (jn        (- w 1))
         (m-full    (quotient jn 2))
         (rem       (remainder jn 2))
         (s         (vector-ref tr (- w 1)))
         (q         (make-vector jn #f))
         (pl        (sl2-get-rail-plan jn))
         (cnots     (vector-ref pl 0))
         (cnots-rev (vector-ref pl 1))
         (top-lanes (vector-ref pl 2)))
    (let lp-q ((j 0))
      (when (< j jn)
        (vector-set! q j (vector-ref tr (- w 2 j)))
        (lp-q (+ j 1))))
    (for-each (lambda (p) (w-cx! c (vector-ref q (car p)) (vector-ref q (cdr p)))) cnots)
    (if (= rem 0)
        (begin
          (w-cx! c s (vector-ref q 1))
          (let lp2 ((k 0))
            (when (< k m-full)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k)))
              (lp2 (+ k 1))))
          (w-cx! c k1 k2)
          (let lp1 ((k 0))
            (when (< k m-full)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
              (lp1 (+ k 1))))
          (w-cx! c k1 k2)
          (sl2-emit-t0! c k1 s q m-full)
          (w-cx! c s (vector-ref q 1)))
        (let* ((top-q (* 2 m-full))
               (tq    (vector-ref q top-q)))
          (for-each (lambda (r) (when (not (= r top-q)) (w-cx! c (vector-ref q r) tq))) top-lanes)
          (w-x! c tq)
          (w-cx! c s (vector-ref q 1))
          (let lp2 ((k 0))
            (when (< k m-full)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (+ (* 2 (- k 1)) 1))) (vector-ref q (* 2 k)))
              (lp2 (+ k 1))))
          (w-cx! c k1 k2)
          (let lp1 ((k 0))
            (when (< k m-full)
              (w-ccx! c k2 (if (= k 0) s (vector-ref q (* 2 (- k 1)))) (vector-ref q (+ (* 2 k) 1)))
              (lp1 (+ k 1))))
          (w-cx! c k1 k2)
          (sl2-emit-t0! c k1 s q m-full)
          (w-cx! c s (vector-ref q 1))
          (w-x! c tq)
          (w-cx! c k1 tq)
          (w-cx! c k2 tq)
          (w-ccx! c k1 k2 tq)
          (for-each (lambda (r) (when (not (= r top-q)) (w-cx! c (vector-ref q r) tq))) top-lanes)))
    (for-each (lambda (p) (w-cx! c (vector-ref q (car p)) (vector-ref q (cdr p)))) cnots-rev)))

;;; ── Leapfrog 3+1 Tick Primitives ──────────────────────────────────

(define (leapfrog-rail-add-halve! c sign br tr)
  "Exact signed rail step: tr <- (tr + (-1)^sign * br) / 2.
   Precondition: tr and br are odd signed two's-complement rails of equal width w.
   Temporarily sign-extends by 1 bit so sum cannot overflow, then shifts down
   and frees the provably-|0> low bit."
  (let* ((w    (vector-length tr))
         (t-ex (w-alloc-wire! c "lf-te-"))
         (b-ex (w-alloc-wire! c "lf-be-"))
         (tr+  (w-append-wire tr t-ex))
         (br+  (w-append-wire br b-ex)))
    (w-cx! c (vector-ref tr (- w 1)) t-ex)
    (w-cx! c (vector-ref br (- w 1)) b-ex)
    (w-signed-add! c sign br+ tr+)
    ;; Un-extend br
    (w-cx! c (vector-ref br (- w 1)) b-ex)
    (w-free-wire! c b-ex)
    ;; Shift tr+ right by 1 -> t-ex gets bit 0 of even sum = |0>!
    (w-rotate-down! c tr+)
    (w-free-wire! c t-ex)))

(define (leapfrog-rail-double-sub! c sign br tr)
  "Exact inverse of leapfrog-rail-add-halve!: tr <- 2*tr - (-1)^sign * br."
  (let* ((w    (vector-length tr))
         (t-ex (w-alloc-wire! c "lf-ter-"))
         (b-ex (w-alloc-wire! c "lf-ber-"))
         (tr+  (w-append-wire tr t-ex))
         (br+  (w-append-wire br b-ex)))
    ;; Shift tr left by 1 into tr+ (bit 0 becomes 0)
    (w-rotate-up! c tr+)
    (w-cx! c (vector-ref br (- w 1)) b-ex)
    ;; Subtract (-1)^sign * br == add (-1)^(1-sign) * br
    (w-x! c sign)
    (w-signed-add! c sign br+ tr+)
    (w-x! c sign)
    ;; Un-extend br and tr
    (w-cx! c (vector-ref br (- w 1)) b-ex)
    (w-free-wire! c b-ex)
    (w-cx! c (vector-ref tr (- w 1)) t-ex)
    (w-free-wire! c t-ex)))

(define (leapfrog-choice-xor! c tr br out use-sign2?)
  "Deep/flat 4th-step choice XORed into `out` (self-inverse; port of leapfrog.rs::choice_xor).
   Precondition: tr, br odd signed rails of width w >= 6.
   - dq = tr[1] ^ br[1] (deep candidate is D = tr + (-1)^{!dq} * br == 0 mod 4).
   - v0 rule (use-sign2? = #f): take deep iff D != 0 mod 32 (i.e. v_2(deep) <= 4),
     so out ^= dq ^ 1 ^ [D == 0 mod 32].
   - sign2 rule (use-sign2? = #t): also reject deep if e == 1 (v_2(D) == 2) and
     equal signs (sign(tr) == sign((-1)^{!dq}*br)), so out ^= dq ^ 1 ^ a2 ^ g."
  (let* ((w      (vector-length tr))
         (tt     (vector-ref tr (- w 1)))
         (bt     (vector-ref br (- w 1)))
         (dq     (w-alloc-wire! c "lf-dq-"))
         (sc-p   (w-alloc-wvec! c "lf-sc-" 5))
         (sc     (cdr sc-p))
         (bl-p   (w-alloc-wvec! c "lf-bl-" 5))
         (bl     (cdr bl-p)))
    (w-cx! c (vector-ref tr 1) dq)
    (w-cx! c (vector-ref br 1) dq)
    (w-cx-pairs! c (w-slice tr 0 5) sc)
    (w-cx-pairs! c (w-slice br 0 5) bl)
    ;; sc = (tr + (-1)^{!dq} * br) mod 32
    (w-x! c dq)
    (w-signed-add! c dq bl sc)
    (w-x! c dq)
    ;; a2 = (!sc[2]) & (!sc[3]) & (!sc[4]) == [D == 0 mod 32]
    (w-x! c (vector-ref sc 2))
    (w-x! c (vector-ref sc 3))
    (w-x! c (vector-ref sc 4))
    (let* ((a1 (w-and-new! c (vector-ref sc 2) (vector-ref sc 3)))
           (a2 (w-and-new! c a1 (vector-ref sc 4))))
      (w-cx! c dq out)
      (w-cx! c a2 out)
      (w-x!  c out)
      (w-and-uncompute! c a2 a1 (vector-ref sc 4))
      (w-and-uncompute! c a1 (vector-ref sc 2) (vector-ref sc 3)))
    (w-x! c (vector-ref sc 4))
    (w-x! c (vector-ref sc 3))
    (w-x! c (vector-ref sc 2))
    ;; Optional sign2 equal-sign veto at e = 1 (sc[2] = 1)
    (when use-sign2?
      (w-cx! c tt dq)
      (w-cx! c bt dq)
      (let ((g (w-and-new! c dq (vector-ref sc 2))))
        (w-cx! c g out)
        (w-and-uncompute! c g dq (vector-ref sc 2)))
      (w-cx! c bt dq)
      (w-cx! c tt dq))
    ;; Undo sc: sc += (-1)^{dq} * bl
    (w-signed-add! c dq bl sc)
    (w-cx-pairs! c (w-slice br 0 5) bl)
    (w-free-wvec! c bl-p)
    (w-cx-pairs! c (w-slice tr 0 5) sc)
    (w-free-wvec! c sc-p)
    (w-cx! c (vector-ref br 1) dq)
    (w-cx! c (vector-ref tr 1) dq)
    (w-free-wire! c dq)))

(define (leapfrog-barrel-bits-xor! c tr k1 k2)
  "XOR trailing-zero count e = v_2(tr) in {0, 1, 2, 3} into (k1, k2) where
   k1 = e & 1, k2 = e >> 1 (self-inverse; port of leapfrog.rs::barrel_bits_xor)."
  (let ((t0 (vector-ref tr 0))
        (t1 (vector-ref tr 1))
        (t2 (vector-ref tr 2)))
    (w-x!   c t0)
    (w-x!   c t1)
    (w-ccx! c t0 t1 k2)
    (let ((u (w-and-new! c t1 t2)))
      (w-x!   c u)
      (w-ccx! c t0 u k1)
      (w-x!   c u)
      (w-and-uncompute! c u t1 t2))
    (w-x! c t1)
    (w-x! c t0)))

(define (leapfrog-tick-fwd! c tr br letter . opts)
  "One forward Leapfrog 3+1 tick on odd signed rails (tr, br) of width w >= 6:
     - 3 forced Clifford Ping-Pong steps -> letter[0..2] = (s0, s1, s2)
     - 1 deep/flat choice step -> letter[3] = s3
     - trailing-zero extraction & strip barrel -> letter[4..5] = (k1, k2)
   `letter` is a clean |0> wire-vector of length 6.
   Optional args: (use-sign2? use-2stage-barrel?) — defaults (#f #f), i.e.,
   v0 rule (v_2(deep) <= 4) and 3-reflection strip-barrel-fwd!."
  (let ((use-sign2? (if (pair? opts) (car opts) #f))
        (use-2stage? (if (and (pair? opts) (pair? (cdr opts))) (car (cdr opts)) #f)))
    ;; 3 forced Clifford Ping-Pong steps
    (let loop ((i 0))
      (when (< i 3)
        (let ((si (vector-ref letter i)))
          (w-cx! c (vector-ref tr 1) si)
          (w-cx! c (vector-ref br 1) si)
          (leapfrog-rail-add-halve! c si br tr))
        (loop (+ i 1))))
    ;; 4th step: deep/flat choice
    (let ((s3 (vector-ref letter 3))
          (k1 (vector-ref letter 4))
          (k2 (vector-ref letter 5)))
      (leapfrog-choice-xor! c tr br s3 use-sign2?)
      (leapfrog-rail-add-halve! c s3 br tr)
      ;; Extract e = v_2(tr) in {0, 1, 2, 3} into (k1, k2) and strip via barrel
      (leapfrog-barrel-bits-xor! c tr k1 k2)
      (if use-2stage?
          (strip-barrel-2stage-fwd! c k1 k2 tr)
          (strip-barrel-fwd!        c k1 k2 tr)))))

(define (leapfrog-tick-rev! c tr br letter . opts)
  "Exact inverse of leapfrog-tick-fwd!: restores (tr, br) and cleanly
   uncomputes all 6 qubits of `letter` back to |0>."
  (let ((use-sign2? (if (pair? opts) (car opts) #f))
        (use-2stage? (if (and (pair? opts) (pair? (cdr opts))) (car (cdr opts)) #f))
        (s3 (vector-ref letter 3))
        (k1 (vector-ref letter 4))
        (k2 (vector-ref letter 5)))
    ;; Undo trailing-zero barrel and erase (k1, k2)
    (if use-2stage?
        (strip-barrel-2stage-rev! c k1 k2 tr)
        (strip-barrel-rev!        c k1 k2 tr))
    (leapfrog-barrel-bits-xor! c tr k1 k2)
    ;; Undo 4th deep/flat step and erase s3
    (leapfrog-rail-double-sub! c s3 br tr)
    (leapfrog-choice-xor! c tr br s3 use-sign2?)
    ;; Undo 3 forced Clifford Ping-Pong steps in reverse
    (let loop ((i 2))
      (when (>= i 0)
        (let ((si (vector-ref letter i)))
          (leapfrog-rail-double-sub! c si br tr)
          (w-cx! c (vector-ref br 1) si)
          (w-cx! c (vector-ref tr 1) si))
        (loop (- i 1))))))
