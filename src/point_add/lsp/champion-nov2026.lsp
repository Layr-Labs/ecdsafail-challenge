;;; champion-nov2026.lsp — End-to-End Nov 2026 Static-ABI secp256k1 Point-Addition Cell.
;;;
;;; Stitches the verified standalone Nov 2026 quantum primitives into a clean,
;;; zero-dirty-reset, 100%-reversible static 4x256-bit ABI elliptic-curve point
;;; addition circuit:
;;;   - Comparison-free Ping-Pong GCD modular divider (`pingpong-mod-div!`)
;;;   - 2-level Karatsuba modular square-subtract (`karatsuba-sub-square!`)
;;;     with `SQ_ROW0_COPY` analytical offset folded into `+ 3*x2`
;;;   - Time-reverse Ping-Pong GCD modular multiplier (`pingpong-mod-mul!`)
;;;   - 96-op `X;X` 48-bit `TAIL_NONCE` hook (`*nov2026-tail-nonce*`) for
;;;     Fiat-Shamir reseeding & `qecc_opt --preserve-tail-nonce`
;;;
;;; In-place 7-step affine point-addition algorithm (ZERO extra 256-bit
;;; persistent accumulators — only 2x256-bit quantum registers `tx`, `ty`
;;; plus 2x256-bit classical bit registers `ox`, `oy`):
;;;   Given quantum P = (x1, y1) and classical Q = (x2, y2):
;;;     1. tx <- (x1 - x2) mod p                     [dx]
;;;     2. ty <- (y1 - y2) mod p                     [dy]
;;;     3. ty <- dy * dx^{-1} mod p                  [lambda]   (pingpong-mod-div!)
;;;     4a. tx <- (dx + 3*x2 + offset) mod p         [coord]
;;;     4b. tx <- (tx - lambda^2 - offset) mod p     [x2 - x3]  (karatsuba-sub-square!)
;;;     5. ty <- lambda * (x2 - x3) mod p            [y3 + y2]  (pingpong-mod-mul!)
;;;     6. tx <- (x2 - tx) mod p                     [x3]
;;;     7. ty <- (ty - y2) mod p                     [y3]
;;;
;;; Usage (100% CPU-only):
;;;   ECDSA_COUNT_ONLY=1 lumbda --fast lumbda/champion-nov2026.lsp
;;;   lumbda --fast lumbda/champion-nov2026.lsp --count-only
;;;   lumbda --fast lumbda/champion-nov2026.lsp --emit /tmp/champion-nov2026.ops.bin
;;;   NOV2026_TAIL_NONCE=0 lumbda --fast lumbda/champion-nov2026.lsp --emit /tmp/champion-nov2026.ops.bin

(load "lumbda/emit-stream.lsp")
(load "lumbda/secp256k1.lsp")
(load "lumbda/leapfrog-gcd.lsp")
(load "lumbda/karatsuba-square.lsp")
(load "lumbda/coord-vented.lsp")

;; Wire leapfrog-gcd & pingpong-gcd sub-phase hooks to emit-stream telemetry.
(set! *pp-phase-enter-fn* stream-phase-enter!)
(set! *pp-phase-leave-fn* stream-phase-leave!)
(set! *lf-phase-enter-fn* stream-phase-enter!)
(set! *lf-phase-leave-fn* stream-phase-leave!)

;;; ── Configuration Knobs ──────────────────────────────────────────

;; GCD modular division/multiplication engine: 'leapfrog (Nov 2026 SOTA) | 'pingpong
(define *nov2026-gcd-engine*       'leapfrog)

;; LF_SEAMS (3x front/div-back/mul-back odd-lift coordinate seams, -154 T_dyn, 0 Q!)
(define *nov2026-use-lf-seams*     #t)

;; 48-bit Fiat-Shamir tail nonce:
;;   #f  -> omit tail nonce
;;   int -> emit 48 X;X identity pairs (96 unconditional X ops on tx[0]/tx[1])
(define *nov2026-tail-nonce*       #f)

;; Karatsuba & Ping-Pong overrides ('auto selects by mode):
(define *nov2026-sq-row0-copy*     'auto)  ; 'auto | #t | #f
(define *nov2026-ksq-exact-mod*    'auto)  ; 'auto | #t | #f
(define *nov2026-ksq-q-cap-explicit* #f)
(define *nov2026-ksq-inner-levels* 1)      ; 2-level Karatsuba (256->128->64)

;; Native C sink defaults for file emission
(define *nov2026-use-c-sink*       #t)
(define *nov2026-c-sink-format*    'ops1)

;;; ── Bit-List & Operand Helpers ───────────────────────────────────

(define (nov2026-make-bit-list base n)
  "Return classical bit-ID list (base base+1 ... base+n-1)."
  (let loop ((i (- n 1)) (acc '()))
    (if (< i 0)
        acc
        (loop (- i 1) (cons (+ base i) acc)))))

(define (nov2026-load-int! c wvec val)
  "XOR classical non-negative integer `val` into wire-vector `wvec` (self-inverse)."
  (let* ((n  (vector-length wvec))
         (bv (pp-int->bitvec val n)))
    (let loop ((i 0))
      (when (< i n)
        (when (= (vector-ref bv i) 1)
          (w-x! c (vector-ref wvec i)))
        (loop (+ i 1))))))

(define (nov2026-load-operand! c wvec operand n)
  "XOR classical operand into `wvec` (self-inverse).
   Supports both:
     - list of n classical bit IDs (static 4-register ABI: X conditioned on bit_i)
     - classical integer in [0, 2^n) (baked toy / sim.lsp mode: X on set bits)."
  (cond
    ((pair? operand)
     (let loop ((i 0) (bs operand))
       (when (and (< i n) (pair? bs))
         (w-x-if! c (vector-ref wvec i) (car bs))
         (loop (+ i 1) (cdr bs)))))
    ((integer? operand)
     (nov2026-load-int! c wvec operand))
    (else
     (error "nov2026-load-operand!: expected bit-ID list or integer" operand))))

(define (nov2026-unload-operand! c wvec operand n)
  "Exact inverse of nov2026-load-operand! (self-inverse)."
  (nov2026-load-operand! c wvec operand n))

;;; ── Exact In-Place Modular Coordinate Helpers (0 R resets) ───────

(define (nov2026-mod-add! c src-wv dst-wv p)
  "dst <- (dst + src) mod p, exact for all src, dst in [0, p), 0 R resets."
  (let ((sg (w-alloc-wire! c "nv-sg-")))
    (pp-mod-add-sub-exact! c sg src-wv dst-wv p)
    (w-free-wire! c sg)))

(define (nov2026-mod-sub! c src-wv dst-wv p)
  "dst <- (dst - src) mod p, exact for all src, dst in [0, p), 0 R resets."
  (let ((sg (w-alloc-wire! c "nv-sg-")))
    (w-x! c sg)
    (pp-mod-add-sub-exact! c sg src-wv dst-wv p)
    (w-x! c sg)
    (w-free-wire! c sg)))

(define (nov2026-mod-neg! c dst-wv p)
  "dst <- (-dst) mod p (maps 0 -> 0, x -> p - x), exact, 0 R resets."
  (let ((one (w-alloc-wire! c "nv-neg-")))
    (w-x! c one)
    (w-cond-mod-negate! c one dst-wv p 'exact)
    (w-x! c one)
    (w-free-wire! c one)))

;;; ── 48-bit Fiat-Shamir Tail Nonce (96 unconditional X ops) ───────

(define (nov2026-emit-tail-nonce! c tx-reg nonce)
  "Emit 48 X;X identity pairs (96 unconditional X ops) on tx[0] / tx[1],
   selected by bits 0..47 of `nonce`. Matches `qecc_has_tail_nonce` and
   `eval_circuit` / `island_hunter` Fiat-Shamir tail-nonce format."
  (let loop ((i 0) (v nonce))
    (when (< i 48)
      (let ((idx (remainder v 2)))
        (gate-x! c tx-reg idx)
        (gate-x! c tx-reg idx))
      (loop (+ i 1) (quotient v 2)))))

;;; ── Mode Resolution ──────────────────────────────────────────────

(define (nov2026-resolve-mode n mode)
  (cond
    ((eq? mode 'exact)    'exact)
    ((eq? mode 'pm-fused) 'nov2026)
    ((eq? mode 'nov2026)  'nov2026)
    (else (if (>= n 64) 'nov2026 'exact))))

(define (nov2026-max-bit-id operand)
  "Return max classical bit ID in bit-list operand, or -1 if integer/empty."
  (if (not (pair? operand))
      -1
      (let loop ((bs operand) (mx -1))
        (if (null? bs)
            mx
            (loop (cdr bs) (if (> (car bs) mx) (car bs) mx))))))

;;; ── Top-Level 7-Step In-Place Affine Point Addition ──────────────

(define (nov2026-point-add! c tx-reg ty-reg ox-bits oy-bits p n mode)
  "In-place reversible elliptic-curve point addition on (tx, ty) += (ox, oy):
     1. tx <- (x1 - x2) mod p
     2. ty <- (y1 - y2) mod p
     3. ty <- dy * dx^{-1} mod p                   (pingpong-mod-div!)
     4a. tx <- (dx + 3*x2 + offset) mod p
     4b. tx <- (tx - lambda^2 - offset) mod p      (karatsuba-sub-square!)
     5. ty <- lambda * (x2 - x3) mod p             (pingpong-mod-mul!)
     6. tx <- (x2 - tx) mod p
     7. ty <- (ty - y2) mod p

   Parameters:
     c       - circuit builder (accumulator/sim.lsp or streaming sink)
     tx-reg  - symbol of n-bit quantum x1 register
     ty-reg  - symbol of n-bit quantum y1 register
     ox-bits - list of n classical bit IDs (static ABI) OR integer x2 in [0, p)
     oy-bits - list of n classical bit IDs (static ABI) OR integer y2 in [0, p)
     p       - odd Solinas field prime (e.g. 251 or secp256k1-p)
     n       - field bit-width (e.g. 8 for p=251, 256 for secp256k1)
     mode    - 'auto | 'exact | 'nov2026 | 'pm-fused

   Zero extra persistent n-bit registers, zero dirty R resets, 100% reversible."
  (let* ((rmode      (nov2026-resolve-mode n mode))
         (is-nov?    (eq? rmode 'nov2026))
         (saved-pprm *pingpong-replay-mode*)
         (saved-r0   *sq-row0-copy*)
         (saved-kex  *ksq-exact-mod*)
         (saved-klv  *ksq-inner-levels*)
         (use-r0?    (if (eq? *nov2026-sq-row0-copy* 'auto)
                         is-nov?
                         *nov2026-sq-row0-copy*))
         (use-kex?   (if (eq? *nov2026-ksq-exact-mod* 'auto)
                         (not is-nov?)
                         *nov2026-ksq-exact-mod*))
         (tx-wv      (w-reg->wvec tx-reg n))
         (ty-wv      (w-reg->wvec ty-reg n))
         ;; Protect classical bit IDs owned by ox-bits / oy-bits from HMR writes!
         (min-bit    (+ 1 (max (nov2026-max-bit-id ox-bits)
                               (nov2026-max-bit-id oy-bits)))))
    (when (< *pp-bit-counter* min-bit)
      (set! *pp-bit-counter* min-bit))
    (set! *pingpong-replay-mode* (if is-nov? 'pm-fused 'exact))
    (set! *sq-row0-copy*         use-r0?)
    (set! *ksq-exact-mod*        use-kex?)
    (set! *ksq-inner-levels*     *nov2026-ksq-inner-levels*)
    (when (and (eq? *nov2026-gcd-engine* 'leapfrog)
               (not *nov2026-ksq-q-cap-explicit*))
      (let ((eff (lf-effective-q-cap)))
        (set! *ksq-q-cap* (if (> eff 1450) (min eff 1468) eff))))

    (let ((sq-offset (sq-karatsuba-const-offset n p))
          (lf-seams? (and *nov2026-use-lf-seams* (eq? *nov2026-gcd-engine* 'leapfrog))))
      (if lf-seams?
          (begin
            ;; ── Steps 1 & 2 (LF_SEAMS front seam): tx++ext <- odd_lift(x1 - x2), ty <- y1 - y2 ──
            (stream-phase-enter! "coord-sub-dx-dy")
            (let ((r0-ext (w-alloc-wire! c "nv-sr0-")))
              (coord-vented-sub-seed-r0! c tx-wv (vector r0-ext) ox-bits p n)
              (coord-vented-sub! c ty-wv oy-bits p n)
              (stream-phase-leave!)

              ;; ── Step 3: ty <- dy * dx^{-1} mod p  (pre-seeded R0 in, odd R0 out!) ──
              (stream-phase-enter! "leapfrog-div")
              (set! *lf-seam-in-ext* r0-ext)
              (set! *lf-seam-keep-out-ext* #t)
              (leapfrog-mod-div! c ty-reg tx-reg n p)
              (let ((div-ext *lf-seam-out-ext*))
                (set! *lf-seam-out-ext* #f)
                (stream-phase-leave!)

                ;; ── Step 4a (LF_SEAMS div back seam): tx <- (R0 + 3*x2 + sq-offset) mod p, clear div-ext ──
                (stream-phase-enter! "coord-add-3x2-offset")
                (coord-vented-seam-add-reduce! c (w-append tx-wv (vector div-ext)) ox-bits sq-offset p n)
                (w-free-wire! c div-ext)
                (stream-phase-leave!)))

            ;; ── Step 4b: tx <- (tx - lambda^2 - sq-offset) mod p = (x2 - x3) ─
            (stream-phase-enter! "karatsuba-sub-square")
            (ksq-reset-bits! *pp-bit-counter*)
            (karatsuba-sub-square! c tx-reg ty-reg n p)
            (when (> *ksq-bit-next* *pp-bit-counter*)
              (set! *pp-bit-counter* *ksq-bit-next*))
            (stream-phase-leave!)

            ;; ── Step 5: ty <- lambda * (x2 - x3) mod p = (y3 + y2) (odd R0 out!) ──
            (stream-phase-enter! "leapfrog-mul")
            (set! *lf-seam-keep-out-ext* #t)
            (leapfrog-mod-mul! c ty-reg tx-reg n p)
            (let ((mul-ext *lf-seam-out-ext*))
              (set! *lf-seam-out-ext* #f)
              (stream-phase-leave!)

              ;; ── Steps 6 & 7 (LF_SEAMS mul back seam): tx <- (x2 - R0) = x3, clear mul-ext, ty <- y3 ──
              (stream-phase-enter! "coord-finish-x3-y3")
              (coord-vented-seam-rsub-reduce! c (w-append tx-wv (vector mul-ext)) ox-bits p n)
              (w-free-wire! c mul-ext)
              (coord-vented-sub! c ty-wv oy-bits p n)
              (stream-phase-leave!)))
          (begin
            ;; ── Steps 1 & 2: tx <- (x1 - x2) mod p, ty <- (y1 - y2) mod p ──
            (stream-phase-enter! "coord-sub-dx-dy")
            (coord-vented-sub! c tx-wv ox-bits p n)
            (coord-vented-sub! c ty-wv oy-bits p n)
            (stream-phase-leave!)

            ;; ── Step 3: ty <- dy * dx^{-1} mod p  (ty = lambda, tx = dx) ──
            (if (eq? *nov2026-gcd-engine* 'leapfrog)
                (begin
                  (stream-phase-enter! "leapfrog-div")
                  (leapfrog-mod-div! c ty-reg tx-reg n p)
                  (stream-phase-leave!))
                (begin
                  (stream-phase-enter! "pingpong-div")
                  (pingpong-mod-div! c ty-reg tx-reg n p)
                  (stream-phase-leave!)))

            ;; ── Step 4a: tx <- (dx + 3*x2 + sq-offset) mod p ──────────────
            (stream-phase-enter! "coord-add-3x2-offset")
            (coord-vented-add3x-offset! c tx-wv ox-bits sq-offset p n)
            (stream-phase-leave!)

            ;; ── Step 4b: tx <- (tx - lambda^2 - sq-offset) mod p = (x2 - x3) ─
            (stream-phase-enter! "karatsuba-sub-square")
            (ksq-reset-bits! *pp-bit-counter*)
            (karatsuba-sub-square! c tx-reg ty-reg n p)
            (when (> *ksq-bit-next* *pp-bit-counter*)
              (set! *pp-bit-counter* *ksq-bit-next*))
            (stream-phase-leave!)

            ;; ── Step 5: ty <- lambda * (x2 - x3) mod p = (y3 + y2) ────────
            (if (eq? *nov2026-gcd-engine* 'leapfrog)
                (begin
                  (stream-phase-enter! "leapfrog-mul")
                  (leapfrog-mod-mul! c ty-reg tx-reg n p)
                  (stream-phase-leave!))
                (begin
                  (stream-phase-enter! "pingpong-mul")
                  (pingpong-mod-mul! c ty-reg tx-reg n p)
                  (stream-phase-leave!)))

            ;; ── Steps 6 & 7: tx <- (x2 - tx) = x3, ty <- (ty - y2) = y3 ───
            (stream-phase-enter! "coord-finish-x3-y3")
            (coord-vented-rsub! c tx-wv ox-bits p n)
            (coord-vented-sub!  c ty-wv oy-bits p n)
            (stream-phase-leave!))))

    ;; Restore global flags cleanly.
    (set! *pingpong-replay-mode* saved-pprm)
    (set! *sq-row0-copy*         saved-r0)
    (set! *ksq-exact-mod*        saved-kex)
    (set! *ksq-inner-levels*     saved-klv)))

;;; ── Streaming Static 4xN-Bit ABI Emitter ─────────────────────────

(define (emit-nov2026-point-add-stream! n p out-path count-only? mode)
  "Emit a static 4-register ABI (tx, ty, ox, oy) point-add circuit to
   `out-path` (or count-only dry-run when `count-only?` is #t).
   Returns the stream telemetry report alist."
  (pp-reset-state!)
  (set! *pp-bit-counter* (* 2 n))
  (ksq-reset-bits! (* 2 n))
  (let ((saved-pool   *stream-use-pool*)
        (saved-wpool  *stream-wire-pool*)
        (saved-fold   *allocator-aggressive-fold*)
        (saved-cnt    *stream-count-only*)
        (saved-csink  *stream-use-c-sink*)
        (saved-cfmt   *stream-c-sink-format*)
        (saved-static *static-circuit-mode*)
        (saved-natcc  *use-native-c-condition*))
    (set! *stream-use-pool*           #t)
    (set! *stream-wire-pool*          #t)
    (set! *allocator-aggressive-fold* #t)
    (set! *stream-count-only*         count-only?)
    (set! *stream-use-c-sink*         (and (not count-only?) *nov2026-use-c-sink*))
    (set! *stream-c-sink-format*      *nov2026-c-sink-format*)
    (set! *static-circuit-mode*       #t)
    (set! *use-native-c-condition*    #t)
    (let* ((use-c-sink? (and (not count-only?) *stream-use-c-sink*))
           (c-stream-id (if use-c-sink?
                            (circuit-stream-open! out-path *stream-c-sink-format*)
                            #f))
           (port        (if (or count-only? use-c-sink?)
                            #f
                            (open-binary-output-file out-path)))
           (port-box    (if use-c-sink?
                            (list (cons 'c-stream c-stream-id))
                            (list port)))
           (suite       (make-stream-sink port-box))
           (sink        (stream-sink-emit              suite))
           (flush       (stream-sink-flush             suite))
           (count-fn    (stream-sink-count             suite))
           (emit-reg    (stream-sink-emit-register     suite))
           (close-tr    (stream-sink-close-trace       suite))
           (emit-rbits  (stream-sink-emit-register-bits suite))
           (rep-fn      (stream-sink-report            suite))
           (c           (make-circuit))
           (ox-bits     (nov2026-make-bit-list 0 n))
           (oy-bits     (nov2026-make-bit-list n n)))
      (when port
        (write-string "QECCOPS1" port)
        (write-string (make-string 8 (integer->char 0)) port))
      ;; Static 4-register ABI:
      ;;   Reg 0: tx (n qubits), Reg 1: ty (n qubits),
      ;;   Reg 2: ox (n bits),   Reg 3: oy (n bits)
      (declare-register! c 'tx n)
      (declare-register! c 'ty n)
      (set-circ-emit-fn! c sink)
      (stream-phase-enter! "declared-registers")
      (pre-emit-declared-registers! c emit-reg)
      (emit-rbits 'ox ox-bits n)
      (emit-rbits 'oy oy-bits n)
      (stream-phase-leave!)
      ;; Core 7-step Nov 2026 point-add body
      (nov2026-point-add! c 'tx 'ty ox-bits oy-bits p n mode)
      ;; Optional 96-op X;X 48-bit TAIL_NONCE hook
      (when (and (integer? *nov2026-tail-nonce*) (>= *nov2026-tail-nonce* 0))
        (stream-phase-enter! "tail-nonce")
        (nov2026-emit-tail-nonce! c 'tx *nov2026-tail-nonce*)
        (stream-phase-leave!))
      (flush)
      (let ((n-ops (count-fn))
            (rep   (rep-fn)))
        (cond
          (use-c-sink?
           (circuit-stream-close! c-stream-id))
          (port
           (port-set-position! port 8)
           (write-string (u64-le n-ops) port)
           (close-port port))
          (else #t))
        (close-tr)
        ;; Restore globals
        (set! *stream-use-pool*           saved-pool)
        (set! *stream-wire-pool*          saved-wpool)
        (set! *allocator-aggressive-fold* saved-fold)
        (set! *stream-count-only*         saved-cnt)
        (set! *stream-use-c-sink*         saved-csink)
        (set! *stream-c-sink-format*      saved-cfmt)
        (set! *static-circuit-mode*       saved-static)
        (set! *use-native-c-condition*    saved-natcc)
        rep))))

;;; ── Summary Report Formatter ─────────────────────────────────────

(define (nov2026-print-summary rep)
  "Print telemetry summary, Q x T score, and comparison vs champion-clean-head.lsp."
  (stream-print-phase-report rep)
  (let* ((q-hi     (cdr (assq 'peak-qubits rep)))
         (q-act    (cdr (assq 'peak-active-qubits rep)))
         (tof      (cdr (assq 'toffoli rep)))
         (r-cnt    (cdr (assq 'r rep)))
         (qt-hi    (* q-hi tof))
         (qt-act   (* q-act tof))
         (ref-q    1448)
         (ref-t    1820115)
         (ref-qt   (* ref-q ref-t)))
    (display "=== Nov 2026 Champion Scoreboard ===") (newline)
    (display "  peak_qubits (hi)    : ") (display q-hi) (newline)
    (display "  peak_active_qubits  : ") (display q-act) (newline)
    (display "  Toffoli (T)         : ") (display tof) (newline)
    (display "  dirty R resets      : ") (display r-cnt) (newline)
    (display "  Q_hi  x T           : ") (display qt-hi) (newline)
    (display "  Q_act x T           : ") (display qt-act) (newline)
    (display "  vs champion-clean-head (1448q x 1820115T = ") (display ref-qt) (display "):") (newline)
    (display "    Q delta           : ") (display (- q-hi ref-q)) (newline)
    (display "    T delta           : ") (display (- tof ref-t)) (newline)
    (display "    Q x T speedup     : ")
    (display (/ (inexact ref-qt) (inexact (if (> qt-hi 0) qt-hi 1))))
    (display "x") (newline)))

;;; ── CLI Entry Point (skipped when loaded as library) ─────────────

(define (nov2026-parse-tick-pads spec)
  "Parse comma-separated `t:v` or `lo-hi:v` (hi exclusive) into a 140-element pad vector."
  (let ((vec (make-vector 140 0))
        (len (string-length spec)))
    (define (str-index s ch start end)
      (let lp ((i start))
        (cond ((>= i end) #f)
              ((char=? (string-ref s i) ch) i)
              (else (lp (+ i 1))))))
    (let lp ((pos 0))
      (when (< pos len)
        (let* ((cpos (or (str-index spec #\, pos len) len))
               (col  (str-index spec #\: pos cpos)))
          (when col
            (let* ((val  (string->number (substring spec (+ col 1) cpos)))
                   (dash (str-index spec #\- pos col)))
              (when (integer? val)
                (if dash
                    (let ((lo (string->number (substring spec pos dash)))
                          (hi (string->number (substring spec (+ dash 1) col))))
                      (when (and (integer? lo) (integer? hi))
                        (let lp2 ((t (max 0 lo)))
                          (when (and (< t hi) (< t 140))
                            (vector-set! vec t (+ (vector-ref vec t) val))
                            (lp2 (+ t 1))))))
                    (let ((t (string->number (substring spec pos col))))
                      (when (and (integer? t) (>= t 0) (< t 140))
                        (vector-set! vec t (+ (vector-ref vec t) val))))))))
          (lp (+ cpos 1)))))
    vec))

(define (nov2026-parse-int-list spec)
  "Parse comma-separated integers (e.g. `72,90`) into a list of integers."
  (let ((len (string-length spec)))
    (define (str-index s ch start end)
      (let lp ((i start))
        (cond ((>= i end) #f)
              ((char=? (string-ref s i) ch) i)
              (else (lp (+ i 1))))))
    (let lp ((pos 0) (acc '()))
      (if (>= pos len)
          (reverse acc)
          (let* ((cpos (or (str-index spec #\, pos len) len))
                 (v    (string->number (substring spec pos cpos))))
            (lp (+ cpos 1) (if (integer? v) (cons v acc) acc)))))))

(define (nov2026-parse-argv args)
  (let ((emit-path  (get-environment-variable "ECDSA_OUT_BIN"))
        (count-only (equal? (get-environment-variable "ECDSA_COUNT_ONLY") "1"))
        (mode       'nov2026))
    (let ((env-nonce (get-environment-variable "NOV2026_TAIL_NONCE")))
      (when (and env-nonce (> (string-length env-nonce) 0))
        (let ((nv (string->number env-nonce)))
          (when (and nv (integer? nv) (>= nv 0))
            (set! *nov2026-tail-nonce* nv)))))
    (let ((env-csink (get-environment-variable "NOV2026_C_SINK")))
      (when (equal? env-csink "0")
        (set! *nov2026-use-c-sink* #f)))
    (let loop ((rest args))
      (when (pair? rest)
        (let ((a (car rest)))
          (cond
            ((equal? a "--emit")
             (when (null? (cdr rest))
               (error "champion-nov2026: --emit requires <path>" a))
             (set! emit-path (car (cdr rest)))
             (set! count-only #f)
             (loop (cdr (cdr rest))))
            ((equal? a "--count-only")
             (set! count-only #t)
             (loop (cdr rest)))
            ((equal? a "--c-sink")
             (set! *nov2026-use-c-sink* #t)
             (loop (cdr rest)))
            ((equal? a "--no-c-sink")
             (set! *nov2026-use-c-sink* #f)
             (loop (cdr rest)))
            ((equal? a "--format")
             (when (null? (cdr rest))
               (error "champion-nov2026: --format requires ops1|ops2" a))
             (set! *nov2026-c-sink-format* (string->symbol (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--tail-nonce")
             (when (null? (cdr rest))
               (error "champion-nov2026: --tail-nonce requires integer" a))
             (set! *nov2026-tail-nonce* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--mode")
             (when (null? (cdr rest))
               (error "champion-nov2026: --mode requires nov2026|exact" a))
             (set! mode (string->symbol (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--no-row0-copy")
             (set! *nov2026-sq-row0-copy* #f)
             (loop (cdr rest)))
            ((equal? a "--exact-sq")
             (set! *nov2026-ksq-exact-mod* #t)
             (loop (cdr rest)))
            ((equal? a "--engine")
             (when (null? (cdr rest))
               (error "champion-nov2026: --engine requires leapfrog|pingpong" a))
             (set! *nov2026-gcd-engine* (string->symbol (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-emax")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-emax requires integer" a))
             (set! *lf-emax* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-extra-ticks")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-extra-ticks requires integer" a))
             (set! *lf-extra-ticks* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-q-cap")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-q-cap requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *lf-target-q-cap* v)
               (if (> v 1450)
                   (set! *ksq-q-cap* (min v 1468))
                   (set! *ksq-q-cap* v)))
             (loop (cdr (cdr rest))))
            ((equal? a "--ksq-q-cap")
             (when (null? (cdr rest))
               (error "champion-nov2026: --ksq-q-cap requires integer" a))
             (set! *ksq-q-cap* (string->number (car (cdr rest))))
             (set! *nov2026-ksq-q-cap-explicit* #t)
             (loop (cdr (cdr rest))))
            ((equal? a "--ksq-fold-guard")
             (when (null? (cdr rest))
               (error "champion-nov2026: --ksq-fold-guard requires integer" a))
             (set! *ksq-strk-fold-guard* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--ksq-erase-compare")
             (when (null? (cdr rest))
               (error "champion-nov2026: --ksq-erase-compare requires integer" a))
             (set! *ksq-strk-erase-compare* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--ksq-slide-g")
             (when (null? (cdr rest))
               (error "champion-nov2026: --ksq-slide-g requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *ksq-g1m-slide-g* v)
               (set! *ksq-sqc-g* v))
             (loop (cdr (cdr rest))))
            ((equal? a "--ksq-sqc-t")
             (when (null? (cdr rest))
               (error "champion-nov2026: --ksq-sqc-t requires integer" a))
             (set! *ksq-sqc-t* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-yp8-window")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-yp8-window requires integer" a))
             (set! *lf-yp8-window* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--flag-compare")
             (when (null? (cdr rest))
               (error "champion-nov2026: --flag-compare requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *pingpong-flag-compare* v)
               (set! *lf-flag-compare* v))
             (loop (cdr (cdr rest))))
            ((equal? a "--chunk-compare")
             (when (null? (cdr rest))
               (error "champion-nov2026: --chunk-compare requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *pingpong-chunk-compare* v)
               (set! *lf-chunk-compare* v))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-cmp-floor")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-cmp-floor requires integer" a))
             (set! *lf-cmp-floor* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-chunk-floor")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-chunk-floor requires integer" a))
             (set! *lf-chunk-floor* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-flag-floor")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-flag-floor requires integer" a))
             (set! *lf-flag-floor* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-chunk-deltas")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-chunk-deltas requires spec" a))
             (set! *lf-chunk-cmp-deltas* (nov2026-parse-tick-pads (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-flag-deltas")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-flag-deltas requires spec" a))
             (set! *lf-flag-cmp-deltas* (nov2026-parse-tick-pads (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ;; Repeat for each tail tick. The existing chunk and flag deltas select widths;
            ;; the two floors replace the usual 14 and 18 only at the specified tick.
            ((equal? a "--lf-tail-floors")
             (when (< (length rest) 4)
               (error "--lf-tail-floors requires TICK COMPARE_MIN MUL_MIN"))
             (let ((tick (string->number (cadr rest)))
                   (cmp  (string->number (caddr rest)))
                   (mul  (string->number (cadddr rest))))
               (unless (and (integer? tick) (>= tick 119) (<= tick 124)
                            (integer? cmp) (>= cmp 1) (<= cmp 14)
                            (integer? mul) (>= mul 1) (<= mul 18))
                 (error "--lf-tail-floors expects tick 119..124, compare minimum 1..14, mul minimum 1..18"))
               (vector-set! *lf-tail-floors* (- tick 119) (cons cmp mul)))
             (loop (cddr (cddr rest))))
            ((equal? a "--lf-fold-rev-delta")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-fold-rev-delta requires integer" a))
             (set! *lf-fold-rev-delta* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--coord-fold-guard")
             (when (null? (cdr rest))
               (error "champion-nov2026: --coord-fold-guard requires integer" a))
             (set! *coord-vented-fold-guard* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--coord-erase-compare")
             (when (null? (cdr rest))
               (error "champion-nov2026: --coord-erase-compare requires integer" a))
             (set! *coord-vented-erase-compare* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--fold-window")
             (when (null? (cdr rest))
               (error "champion-nov2026: --fold-window requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *pingpong-fold-window* v)
               (set! *lf-fold-window* v))
             (loop (cdr (cdr rest))))
            ((equal? a "--width-pad")
             (when (null? (cdr rest))
               (error "champion-nov2026: --width-pad requires integer" a))
             (let ((v (string->number (car (cdr rest)))))
               (set! *pingpong-width-pad* v)
               (set! *lf-width-pad* v))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-tail-pad")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-tail-pad requires integer" a))
             (set! *lf-tail-pad* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-tail-pad-from")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-tail-pad-from requires integer" a))
             (set! *lf-tail-pad-from* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-tail-pad-to")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-tail-pad-to requires integer" a))
             (set! *lf-tail-pad-to* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-tick-pads")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-tick-pads requires spec" a))
             (set! *lf-tick-pads* (nov2026-parse-tick-pads (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-mixed-m3")
             (set! *lf-mixed-m3* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-hard-q-cap")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-hard-q-cap requires integer" a))
             (set! *lf-hard-q-cap* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-q62x4")
             (set! *lf-use-q62x4* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-no-q62x4")
             (set! *lf-use-q62x4* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-q62x4-nsb")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-q62x4-nsb requires integer" a))
             (set! *lf-q62x4-nsb* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-q62x4-nsb10")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-q62x4-nsb10 requires integer" a))
             (set! *lf-q62x4-nsb10* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-use-q24")
             (set! *lf-use-q24* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-q24-w5-40")
             (set! *lf-q24-w5-widen* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-no-q18")
             (set! *lf-use-q18* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-q18-lab4b")
             (set! *lf-q18-lab4b* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-no-q18-lab4b")
             (set! *lf-q18-lab4b* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-q24-mul-lo24")
             (set! *lf-q24-mul-lo24* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-q24-cache-mul")
             (set! *lf-q24-cache-mul* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-no-q24-cache-mul")
             (set! *lf-q24-cache-mul* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-q24-cache-mul-min-s")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-q24-cache-mul-min-s requires integer" a))
             (set! *lf-q24-cache-mul-min-s* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-no-revchunk")
             (set! *lf-use-revchunk* #f)
             (loop (cdr rest)))
            ((equal? a "--lf-q18-solo")
             (set! *lf-q18-solo* #t)
             (loop (cdr rest)))
            ((equal? a "--lf-q18-starts")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-q18-starts requires comma-separated ints" a))
             (set! *lf-q18-starts* (nov2026-parse-int-list (car (cdr rest))))
             (set! *lf-q18-solo* #t)
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-revchunk-margin")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-revchunk-margin requires integer" a))
             (set! *lf-revchunk-margin* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-n2")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-n2 requires integer" a))
             (set! *lf-n2-from* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-ahead")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-ahead requires integer" a))
             (set! *lf-reorder-ahead* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--lf-w2-min-rm")
             (when (null? (cdr rest))
               (error "champion-nov2026: --lf-w2-min-rm requires integer" a))
             (set! *lf-w2-min-rm* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            ((equal? a "--extra-tail")
             (when (null? (cdr rest))
               (error "champion-nov2026: --extra-tail requires integer" a))
             (set! *pingpong-extra-tail* (string->number (car (cdr rest))))
             (loop (cdr (cdr rest))))
            (else
             (error "champion-nov2026: unknown option" a))))))
    (list count-only (or emit-path (default-out-bin)) mode)))

(unless (guard (e (#t #f)) *nov2026-library-only*)
  (let* ((raw-args   (guard (e (#t '())) *argv*))
         (parsed     (nov2026-parse-argv raw-args))
         (count-only (car parsed))
         (out-path   (car (cdr parsed)))
         (mode       (car (cdr (cdr parsed)))))
    (display "=== champion-nov2026.lsp (secp256k1 4x256-bit static ABI) ===") (newline)
    (display "  mode        : ") (display mode) (newline)
    (display "  count_only  : ") (display count-only) (newline)
    (unless count-only
      (display "  out_path    : ") (display out-path) (newline)
      (display "  c_sink      : ") (display *nov2026-use-c-sink*)
      (display " (") (display *nov2026-c-sink-format*) (display ")") (newline))
    (display "  tail_nonce  : ") (display *nov2026-tail-nonce*) (newline)
    (let ((rep (emit-nov2026-point-add-stream! 256 secp256k1-p out-path count-only mode)))
      (nov2026-print-summary rep))))
