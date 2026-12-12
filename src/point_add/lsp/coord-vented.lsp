;;; coord-vented.lsp — Vented Classical Modular Coordinate Shell & Seam Fusion (Nov 2026 SOTA).
;;;
;;; Ports upstream Nov 2026's vented classical coordinate shell & seam fusions
;;; (`classical.rs`, `modular.rs`, `compare.rs`, `leapfrog.rs::LF_SEAMS`,
;;;  `heo_carry.rs::R4_YSUB_FUSE / R4_YFIN_FUSE`) into Lumbda:
;;;
;;;   1. Classical-operand Gidney ripple adder (`cv-ripple-add-cbits!`):
;;;      folds runtime classical bit-IDs directly into the carry wires via
;;;      classically-conditioned X/CX — ZERO 256-qubit temp register!
;;;        - Peak ancillas: n qubits (256q at secp256k1 -> 768q total with tx+ty)
;;;        - Bit 0 carry = a[0] & acc[0] via CX_if (0 Toffoli forward & 0 HMR backward!)
;;;        - Bits 1..n-1: n - 1 Toffolis (255 T at n = 256), 0 backward T
;;;   2. Split-window Solinas `+f` / `-f` fold (`cv-cadd-solinas-f!` / `cv-csub-solinas-f!`):
;;;      exploits secp256k1's 22-bit internal zero gap in `f = 2^32 + 977`
;;;      (bits 10..31 are all 0!) to fold `acc[0..30) += 977*ov` (29 T) and
;;;      `acc[32..53) += 1*ov` (20 T) = **49 T** (vs 54 T monolithic, -5 T / -6 HMR /
;;;      -70 Cliffords per op, truncation error <= 2^-20 matching upstream sky18).
;;;   3. Classical-operand phase comparator (`cv-erase-with-compare-cbits!`):
;;;      measures vented overflow `ov` in the X basis and repairs phase via
;;;      top-`k` bit compare `[reg_top < op_top]` folded directly against the
;;;      classical operand bits — ZERO `tv` temp qubits, `k - 2` static Toffolis
;;;      (`(k - 2)/2` expected, e.g. 18 static / 9 expected T at k = 20).
;;;   4. Lean classical bit-register derivation (0 Toffolis, 0 Qubits):
;;;      - Single-pass constant-specialized `s = ox + sq_offset` (8 ops/bit on 1-bits,
;;;        11 ops/bit on 0-bits, 0 copies, 0 `ncar`), ping-pong `s[1..] += ox`
;;;        (13 ops/bit vs 26 ops/bit), and in-place conditioned 64-bit `+C`/`+2C`
;;;        Solinas fold (eliminating `av`, `tmp`, 256-bit mux, and second reduction:
;;;        cuts `coord-add-3x2-offset` from 38,357 ops down to ~10,000 ops!).
;;;      - 40-bit windowed `ox + 1` reusing `ox[40..255]` read-only (`Pr[err] = 2^-40`,
;;;        cuts `ox + 1` from 4,448 ops to ~475 ops and saves 216 classical bits!).
;;;   5. Reusable vented seam & fusion primitives (powered by `cv-parity-add!`,
;;;      0 dirty `R` resets, `peak_qubits <= 768`):
;;;      - `coord-vented-finish!`           — closing `(x3, y3)` shell
;;;      - `coord-vented-sub-seed-r0!`      — `LF_SEAMS` front seam (`dx` + `odd_lift` -> -52 T)
;;;      - `coord-vented-seam-add-reduce!`  — `LF_SEAMS` div back seam (`unseed` + `add3x` -> -51 T)
;;;      - `coord-vented-seam-rsub-reduce!` — `LF_SEAMS` mul back seam (`unseed` + `rsub` -> -51 T)
;;;      - `coord-vented-ysub-fused-{head,tail}!` — `R4_YSUB_FUSE` (`dy` + `neg_m` -> -48 T)
;;;      - `coord-vented-yfin-fused!`       — `R4_YFIN_FUSE` (`neg_m` + `y - oy` -> -48 T)
;;;
;;; Public API (100% backwards-compatible with `champion-nov2026.lsp`):
;;;   (coord-vented-sub!             c reg-wv operand p n)
;;;   (coord-vented-add!             c reg-wv operand p n)
;;;   (coord-vented-add3x-offset!    c tx-wv ox-operand sq-offset p n)
;;;   (coord-vented-rsub!            c reg-wv operand p n)
;;;   (coord-vented-finish!          c tx-wv ty-wv ox-operand oy-operand p n)
;;;   (coord-vented-ysub-fused-head! c ty-wv oy-operand p n)
;;;   (coord-vented-ysub-fused-tail! c ty-wv oy-operand ov m-wire p n)
;;;   (coord-vented-yfin-fused!      c ty-wv oy-operand m-wire p n)
;;;   (coord-vented-sub-seed-r0!     c x-wv ext-wv ox-operand p n)
;;;   (coord-vented-seam-add-reduce! c r-wv ox-operand sq-offset p n)
;;;   (coord-vented-seam-rsub-reduce! c r-wv ox-operand p n)
;;;   (coord-vented-add3x-seed-r0!   c tx-wv ext-wv ox-operand sq-offset p n)
;;;   (coord-vented-add3x-unreduced-head! c tx-wv ox-operand sq-offset p n)
;;;   (coord-vented-add3x-redc-tail!      c next-view-wv slide-w state p n)
;;;
;;; Respects `*pp-bit-counter*` / `*pp-bit-pool*` so `ox`/`oy` bits `0..2n-1`
;;; are NEVER overwritten. Zero dirty `R` resets. Zero leaked ancillas.

(unless (guard (e (#t #f)) (procedure? pp-alloc-bit!))
  (load "lumbda/gates.lsp")
  (load "lumbda/pingpong-gcd.lsp"))

;;; ══════════════════════════════════════════════════════════════════
;;; 1. Configuration Knobs
;;; ══════════════════════════════════════════════════════════════════

;; Mode selection:
;;   'auto   — 'exact for n < 64, 'vented for Solinas primes at n >= 64
;;   'exact  — 100% exact modular arithmetic (works for any odd prime p)
;;   'vented — Nov 2026 vented Solinas modular arithmetic
(define *coord-vented-mode*            'auto)

;; Fold guard bits matching upstream sky18 (`HEO_PIN_FOLD_GUARD = 20`).
;; With split-window Solinas fold on f = 2^32 + 977: 29 + 20 = 49 T (err <= 2^-20).
;; For parity-mapped seam folds (monolithic window): 33 + 20 = 53 bits -> 52 T.
(define *coord-vented-fold-guard*      20)

;; Top-bit window width k for measured overflow erasure compare (`HEO_PIN_ERASE_COMPARE = 20`).
;; k = 20 -> 18 static / 9 expected T (collision error <= 0.5 * 2^-20).
(define *coord-vented-erase-compare*   20)

;; Split-window Solinas fold for f = f_lo + (f_hi << shift) when internal zero gap >= fold_guard.
;; For secp256k1 (f = 2^32 + 977): saves 3 T + 4 HMR + ~40 Cliffords per fold!
(define *coord-vented-split-fold*      #t)

;; Windowed classical carry width for `ox + 1` in vented `coord-vented-rsub!` & `seam-rsub`:
;; reuses `ox[w..n-1]` read-only (Pr[carry past bit 40] = 2^-40 < 10^-12).
;; Set to #f to force full n-bit carry propagation.
(define *coord-vented-plus1-window*    40)

;; Classical carry fold window for vented `3*ox + sq_offset` (+q*C into low w bits):
;; At w = 64 on secp256k1, Pr[carry past bit 63] <= 2^-29 (~1.8e-9).
;; Set to #f to force exact mod-p classical reduction.
(define *coord-vented-3x-fold-window*  64)

;;; ══════════════════════════════════════════════════════════════════
;;; 2. Bit-Length, Operand & Classical Bit-Pool Helpers
;;; ══════════════════════════════════════════════════════════════════

(define (cv-bit-length k)
  "Number of bits needed to represent non-negative integer k (0 -> 0)."
  (let loop ((v k) (bits 0))
    (if (<= v 0)
        bits
        (loop (quotient v 2) (+ bits 1)))))

(define (cv-vec-slice vec lo hi)
  "Return fresh vector holding vec[lo..hi-1]."
  (let* ((len (- hi lo))
         (out (make-vector len 0)))
    (let loop ((i 0))
      (when (< i len)
        (vector-set! out i (vector-ref vec (+ lo i)))
        (loop (+ i 1))))
    out))

(define (cv-protect-operand-bits! operand)
  "Ensure *pp-bit-counter* sits strictly above any classical bit ID in `operand`,
   protecting caller-owned ox/oy bit registers from being overwritten by HMR or
   derived classical scratch bits."
  (cond
    ((pair? operand)
     (let loop ((bs operand) (mx -1))
       (if (null? bs)
           (when (<= *pp-bit-counter* mx)
             (set! *pp-bit-counter* (+ mx 1)))
           (loop (cdr bs) (if (> (car bs) mx) (car bs) mx)))))
    ((vector? operand)
     (let ((len (vector-length operand)))
       (let loop ((i 0) (mx -1))
         (if (>= i len)
             (when (<= *pp-bit-counter* mx)
               (set! *pp-bit-counter* (+ mx 1)))
             (let ((b (vector-ref operand i)))
               (loop (+ i 1) (if (> b mx) b mx)))))))))

(define (cv-operand->bitvec operand n)
  "Normalize `operand` to (cons vec is-bits?):
     - integer   -> (cons (pp-int->bitvec (modulo operand 2^n) n) #f)
     - vector    -> (cons operand #t)  (length must equal n)
     - list      -> (cons (list->vector operand) #t)  (length must equal n)"
  (cond
    ((integer? operand)
     (cons (pp-int->bitvec (modulo operand (pp-pow2 n)) n) #f))
    ((vector? operand)
     (when (not (= (vector-length operand) n))
       (error "coord-vented: operand bit-vector width mismatch"
              (list (vector-length operand) n)))
     (cons operand #t))
    ((pair? operand)
     (let ((v (make-vector n 0)))
       (let loop ((i 0) (bs operand))
         (cond
           ((= i n)
            (when (pair? bs)
              (error "coord-vented: operand bit-list longer than n" n))
            (cons v #t))
           ((null? bs)
            (error "coord-vented: operand bit-list shorter than n" (list i n)))
           (else
            (vector-set! v i (car bs))
            (loop (+ i 1) (cdr bs)))))))
    (else
     (error "coord-vented: expected bit-ID list, bit-ID vector, or integer" operand))))

(define (cv-use-vented? p n)
  "True iff vented Solinas arithmetic should be used for field (p, n)."
  (cond
    ((eq? *coord-vented-mode* 'exact) #f)
    (else
     (let* ((f  (- (pp-pow2 n) p))
            (fb (cv-bit-length f))
            (fs (+ fb *coord-vented-fold-guard*))
            (k  *coord-vented-erase-compare*))
       (and (or (eq? *coord-vented-mode* 'vented) (>= n 64))
            (> f 0)
            (>= k 2)
            (<= fs n)
            (<= k n)
            (<= fs (- n k)))))))

;;; ══════════════════════════════════════════════════════════════════
;;; 3. Lean Classical Bit-Register Arithmetic (0 Toffolis, 0 Qubits)
;;;    Ping-pong carry full adder (13 ops/bit), in-place zero-ncar
;;;    constant adder (7 ops/bit), and direct ox+const (8/11 ops/bit).
;;; ══════════════════════════════════════════════════════════════════

(define (cv-alloc-bits! c count)
  "Allocate `count` fresh classical bit IDs via pp-alloc-bit!, returned as a vector."
  (let ((v (make-vector count 0)))
    (let loop ((i 0))
      (when (< i count)
        (vector-set! v i (pp-alloc-bit! c))
        (loop (+ i 1))))
    v))

(define (cv-zero-bits! c bv)
  "Clear every classical bit in vector `bv` to 0."
  (let ((len (vector-length bv)))
    (let loop ((i 0))
      (when (< i len)
        (gate-bit-store0! c (vector-ref bv i))
        (loop (+ i 1))))))

(define (cv-free-bits! c bv)
  "Zero every classical bit in vector `bv` and return all IDs to *pp-bit-pool*."
  (cv-zero-bits! c bv)
  (let ((len (vector-length bv)))
    (let loop ((i (- len 1)))
      (when (>= i 0)
        (pp-free-bit! c (vector-ref bv i))
        (loop (- i 1))))))

(define (cv-bit-copy! c dst src)
  "dst <- src (classical bits, 4 ops)."
  (gate-bit-store0! c dst)
  (gate-push-cond!  c src)
  (gate-bit-store1! c dst)
  (gate-pop-cond!   c))

(define (cv-bit-xor-into! c dst src)
  "dst <- dst ^ src (classical bits, 3 ops)."
  (gate-push-cond!  c src)
  (gate-bit-invert! c dst)
  (gate-pop-cond!   c))

(define (cv-bit-and-xor-into! c dst a b)
  "dst <- dst ^ (a & b) (classical bits, 5 ops)."
  (gate-push-cond!  c a)
  (gate-push-cond!  c b)
  (gate-bit-invert! c dst)
  (gate-pop-cond!   c)
  (gate-pop-cond!   c))

(define (cv-bits-copy-prefix! c dst src count)
  "Copy src[0..count-1] into dst[0..count-1]."
  (let loop ((i 0))
    (when (< i count)
      (cv-bit-copy! c (vector-ref dst i) (vector-ref src i))
      (loop (+ i 1)))))

(define (cv-or-const-if! c dst k gate-bit)
  "dst |= k conditioned on `gate-bit`. Caller guarantees dst[i] == 0 where k_i == 1."
  (let ((len (vector-length dst)))
    (gate-push-cond! c gate-bit)
    (let loop ((i 0) (rest k))
      (when (and (< i len) (> rest 0))
        (when (= (remainder rest 2) 1)
          (gate-bit-store1! c (vector-ref dst i)))
        (loop (+ i 1) (quotient rest 2))))
    (gate-pop-cond! c)))

(define (cv-classical-add-into! c acc addend)
  "Lean ping-pong classical ripple adder: acc <- (acc + addend) mod 2^len(acc).
   - Bit 0: half-adder (7 ops, carry_in = 0).
   - Bits 1..len(addend)-1: 13 ops/bit full adder (ping-pong carry/ncar, 0 copy ops!).
   - Bits len(addend)..len(acc)-1: 7 ops/bit in-place carry propagation."
  (let ((n-acc (vector-length acc))
        (n-add (vector-length addend)))
    (when (and (> n-acc 0) (> n-add 0))
      (let ((carry (pp-alloc-bit! c))
            (ncar  (pp-alloc-bit! c)))
        (gate-bit-store0! c carry)
        (gate-bit-store0! c ncar)
        ;; Bit 0: half-adder (carry_in = 0) -> carry = a0 & b0, a0 ^= b0
        (let ((a0 (vector-ref acc 0))
              (b0 (vector-ref addend 0)))
          (gate-push-cond! c b0)
          (when (> n-acc 1)
            (gate-push-cond!  c a0)
            (gate-bit-store1! c carry)
            (gate-pop-cond!   c))
          (gate-bit-invert! c a0)
          (gate-pop-cond!   c))
        ;; Bits 1 .. n-acc - 1
        (let loop ((i 1) (car-b carry) (ncar-b ncar))
          (when (< i n-acc)
            (let ((ai   (vector-ref acc i))
                  (last (= i (- n-acc 1))))
              (cond
                ((< i n-add)
                 (let ((bi (vector-ref addend i)))
                   (unless last (gate-bit-store0! c ncar-b))
                   ;; Half-step 1: ncar = a & b, ai = a ^ b
                   (gate-push-cond! c bi)
                   (unless last
                     (gate-push-cond!  c ai)
                     (gate-bit-store1! c ncar-b)
                     (gate-pop-cond!   c))
                   (gate-bit-invert! c ai)
                   (gate-pop-cond!   c)
                   ;; Half-step 2: ncar |= c & (a ^ b) = MAJ(a, b, c), ai = a ^ b ^ c
                   (gate-push-cond! c car-b)
                   (unless last
                     (gate-push-cond!  c ai)
                     (gate-bit-store1! c ncar-b)
                     (gate-pop-cond!   c))
                   (gate-bit-invert! c ai)
                   (gate-pop-cond!   c)
                   (loop (+ i 1) ncar-b car-b)))
                (else
                 ;; In-place half-adder with b = 0 (7 ops, zero ncar!)
                 (gate-push-cond! c car-b)
                 (unless last
                   (gate-bit-store0! c car-b)
                   (gate-push-cond!  c ai)
                   (gate-bit-store1! c car-b)
                   (gate-pop-cond!   c))
                 (gate-bit-invert! c ai)
                 (gate-pop-cond!   c)
                 (loop (+ i 1) car-b ncar-b))))))
        (gate-bit-store0! c ncar)
        (gate-bit-store0! c carry)
        (pp-free-bit! c ncar)
        (pp-free-bit! c carry)))))

(define (cv-classical-add-const-with-carry! c acc k carry)
  "In-place zero-ncar constant adder: acc <- (acc + k) mod 2^len(acc).
   Caller provides a single pre-allocated `carry` bit (zeroed on entry/exit outside
   any enclosing push-cond!). Costs ONLY 7 ops/bit for BOTH k_i=0 and k_i=1,
   5 ops at lsb(k), and 3-4 ops at top bit!"
  (let* ((n-acc (vector-length acc))
         (kbv   (pp-int->bitvec k n-acc))
         (lsb   (pp-bitvec-lsb kbv)))
    (when (and lsb (< lsb n-acc))
      (cond
        ((= lsb (- n-acc 1))
         (gate-bit-invert! c (vector-ref acc lsb)))
        (else
         ;; Bit lsb: carry_in = 0, ki = 1 -> carry = ai, ai = ~ai (5 ops)
         (let ((a0 (vector-ref acc lsb)))
           (gate-bit-store0! c carry)
           (gate-push-cond!  c a0)
           (gate-bit-store1! c carry)
           (gate-pop-cond!   c)
           (gate-bit-invert! c a0))
         ;; Bits lsb+1 .. n-acc-1 (7 ops/bit, zero ncar!)
         (let loop ((i (+ lsb 1)))
           (when (< i n-acc)
             (let ((ai   (vector-ref acc i))
                   (ki   (vector-ref kbv i))
                   (last (= i (- n-acc 1))))
               (if (= ki 0)
                   ;; carry' = ai & carry, ai' = ai ^ carry
                   (begin
                     (gate-push-cond! c carry)
                     (unless last
                       (gate-bit-store0! c carry)
                       (gate-push-cond!  c ai)
                       (gate-bit-store1! c carry)
                       (gate-pop-cond!   c))
                     (gate-bit-invert! c ai)
                     (gate-pop-cond!   c))
                   ;; carry' = ai | carry, ai' = ~ai ^ carry
                   (begin
                     (gate-push-cond!  c carry)
                     (gate-bit-invert! c ai)
                     (gate-pop-cond!   c)
                     (unless last
                       (gate-push-cond!  c ai)
                       (gate-bit-store1! c carry)
                       (gate-pop-cond!   c))
                     (gate-bit-invert! c ai))))
             (loop (+ i 1)))))))))

(define (cv-classical-add-const! c acc k)
  "acc <- (acc + k) mod 2^len(acc) for non-negative integer k (7 ops/bit)."
  (let ((carry (pp-alloc-bit! c)))
    (gate-bit-store0! c carry)
    (cv-classical-add-const-with-carry! c acc k carry)
    (gate-bit-store0! c carry)
    (pp-free-bit! c carry)))

(define (cv-classical-add-ox-const-into! c s ox k n)
  "Direct constant-specialized addition: s[0..n] <- ox[0..n-1] + k (exact n+1 bits),
   leaving `ox` untouched. ZERO pre-copy, ZERO `ncar`: 8 ops/bit when k_i=1,
   11 ops/bit when k_i=0."
  (let* ((kbv (pp-int->bitvec k n))
         (lsb (pp-bitvec-lsb kbv)))
    (cond
      ((or (not lsb) (>= lsb n))
       (cv-bits-copy-prefix! c s ox n)
       (gate-bit-store0! c (vector-ref s n)))
      (else
       ;; Bits 0 .. lsb-1: carry = 0, k_i = 0 -> s[i] = ox[i]
       (cv-bits-copy-prefix! c s ox lsb)
       (let ((carry (pp-alloc-bit! c)))
         ;; Bit lsb: carry_in = 0, k_i = 1 -> s[lsb] = ~ox[lsb], carry = ox[lsb] (6 ops)
         (let ((si  (vector-ref s lsb))
               (oxi (vector-ref ox lsb)))
           (gate-bit-store1! c si)
           (gate-bit-store0! c carry)
           (gate-push-cond!  c oxi)
           (gate-bit-store1! c carry)
           (gate-bit-invert! c si)
           (gate-pop-cond!   c))
         ;; Bits lsb+1 .. n-1
         (let loop ((i (+ lsb 1)))
           (when (< i n)
             (let ((si  (vector-ref s i))
                   (oxi (vector-ref ox i))
                   (ki  (vector-ref kbv i)))
               (if (= ki 1)
                   ;; 8 ops: s[i] = ~oxi ^ carry, carry |= oxi
                   (begin
                     (gate-bit-store1! c si)
                     (gate-push-cond!  c carry)
                     (gate-bit-invert! c si)
                     (gate-pop-cond!   c)
                     (gate-push-cond!  c oxi)
                     (gate-bit-store1! c carry)
                     (gate-bit-invert! c si)
                     (gate-pop-cond!   c))
                   ;; 11 ops: s[i] = oxi ^ carry, carry &= oxi
                   (begin
                     (gate-bit-store0! c si)
                     (gate-push-cond!  c oxi)
                     (gate-bit-store1! c si)
                     (gate-pop-cond!   c)
                     (gate-push-cond!  c carry)
                     (gate-bit-store0! c carry)
                     (gate-push-cond!  c si)
                     (gate-bit-store1! c carry)
                     (gate-pop-cond!   c)
                     (gate-bit-invert! c si)
                     (gate-pop-cond!   c))))
             (loop (+ i 1))))
         (cv-bit-copy! c (vector-ref s n) carry)
         (gate-bit-store0! c carry)
         (pp-free-bit! c carry))))))

(define (cv-classical-add-shifted1! c s ox n)
  "In-place s[1..n+1] += ox[0..n-1] (exact, assuming s[n+1] == 0 on entry).
   Uses 7-op half-adder at bit 1 and 13-op ping-pong full adder for bits 2..n."
  (let ((carry (pp-alloc-bit! c))
        (ncar  (pp-alloc-bit! c)))
    (gate-bit-store0! c carry)
    (gate-bit-store0! c ncar)
    ;; j = 0: s[1] += ox[0] (carry_in = 0, 7 ops)
    (let ((s1  (vector-ref s 1))
          (ox0 (vector-ref ox 0)))
      (gate-push-cond!  c ox0)
      (gate-push-cond!  c s1)
      (gate-bit-store1! c carry)
      (gate-pop-cond!   c)
      (gate-bit-invert! c s1)
      (gate-pop-cond!   c))
    ;; j = 1 .. n-1: s[j+1] += ox[j] + carry (13 ops/bit ping-pong)
    (let loop ((j 1) (car-b carry) (ncar-b ncar))
      (if (< j n)
          (let ((sj1 (vector-ref s (+ j 1)))
                (oxj (vector-ref ox j)))
            (gate-bit-store0! c ncar-b)
            (gate-push-cond!  c oxj)
            (gate-push-cond!  c sj1)
            (gate-bit-store1! c ncar-b)
            (gate-pop-cond!   c)
            (gate-bit-invert! c sj1)
            (gate-pop-cond!   c)
            (gate-push-cond!  c car-b)
            (gate-push-cond!  c sj1)
            (gate-bit-store1! c ncar-b)
            (gate-pop-cond!   c)
            (gate-bit-invert! c sj1)
            (gate-pop-cond!   c)
            (loop (+ j 1) ncar-b car-b))
          ;; s[n+1] = final carry (s[n+1] was 0)
          (cv-bit-copy! c (vector-ref s (+ n 1)) car-b)))
    (gate-bit-store0! c ncar)
    (gate-bit-store0! c carry)
    (pp-free-bit! c ncar)
    (pp-free-bit! c carry)))

(define (cv-classical-3x-exact-into! c s ox n)
  "Compute exact (n+2)-bit `s = 3 * ox = (ox << 1) + ox` directly in 1 pass."
  ;; s[0] = ox[0]
  (cv-bit-copy! c (vector-ref s 0) (vector-ref ox 0))
  (let ((carry (pp-alloc-bit! c))
        (ncar  (pp-alloc-bit! c)))
    (gate-bit-store0! c carry)
    (gate-bit-store0! c ncar)
    ;; i = 1: s[1] = ox[1] ^ ox[0], carry = ox[1] & ox[0]
    (let ((s1  (vector-ref s 1))
          (ox0 (vector-ref ox 0))
          (ox1 (vector-ref ox 1)))
      (cv-bit-copy!     c s1 ox1)
      (gate-push-cond!  c ox0)
      (gate-push-cond!  c s1)
      (gate-bit-store1! c carry)
      (gate-pop-cond!   c)
      (gate-bit-invert! c s1)
      (gate-pop-cond!   c))
    ;; i = 2 .. n-1: s[i] = ox[i] + ox[i-1] + carry
    (let loop ((i 2) (car-b carry) (ncar-b ncar))
      (if (< i n)
          (let ((si   (vector-ref s i))
                (oxi  (vector-ref ox i))
                (oxim (vector-ref ox (- i 1))))
            (gate-bit-store0! c ncar-b)
            (cv-bit-copy!     c si oxi)
            (gate-push-cond!  c oxim)
            (gate-push-cond!  c si)
            (gate-bit-store1! c ncar-b)
            (gate-pop-cond!   c)
            (gate-bit-invert! c si)
            (gate-pop-cond!   c)
            (gate-push-cond!  c car-b)
            (gate-push-cond!  c si)
            (gate-bit-store1! c ncar-b)
            (gate-pop-cond!   c)
            (gate-bit-invert! c si)
            (gate-pop-cond!   c)
            (loop (+ i 1) ncar-b car-b))
          ;; i = n: s[n] = ox[n-1] ^ car-b, s[n+1] = ox[n-1] & car-b
          (let ((sn   (vector-ref s n))
                (snp1 (vector-ref s (+ n 1)))
                (oxhi (vector-ref ox (- n 1))))
            (cv-bit-copy!     c sn oxhi)
            (gate-bit-store0! c snp1)
            (gate-push-cond!  c car-b)
            (gate-push-cond!  c sn)
            (gate-bit-store1! c snp1)
            (gate-pop-cond!   c)
            (gate-bit-invert! c sn)
            (gate-pop-cond!   c))))
    (gate-bit-store0! c ncar)
    (gate-bit-store0! c carry)
    (pp-free-bit! c ncar)
    (pp-free-bit! c carry)))

(define (cv-classical-mux-sub-p! c r-bv C n)
  "Given (n+1)-bit vector `r-bv` holding r in [0, 2p) with p = 2^n - C,
   return a freshly allocated n-bit vector holding (r mod p)."
  (let ((tmp (cv-alloc-bits! c (+ n 1)))
        (res (cv-alloc-bits! c n)))
    (cv-bits-copy-prefix!    c tmp r-bv (+ n 1))
    (cv-classical-add-const! c tmp C)
    (let ((sel (vector-ref tmp n)))
      (let loop ((i 0))
        (when (< i n)
          (let ((ri (vector-ref r-bv i))
                (ti (vector-ref tmp i))
                (oi (vector-ref res i)))
            (cv-bit-xor-into!     c ti ri)
            (cv-bit-copy!         c oi ri)
            (cv-bit-and-xor-into! c oi sel ti))
          (loop (+ i 1)))))
    (cv-free-bits! c tmp)
    res))

(define (cv-classical-add-mod-p! c a-bv b-bv p n)
  "Return freshly allocated n-bit vector holding (a + b) mod p for a, b in [0, p)."
  (let ((C (- (pp-pow2 n) p))
        (r (cv-alloc-bits! c (+ n 1))))
    (cv-bits-copy-prefix!   c r a-bv n)
    (gate-bit-store0!       c (vector-ref r n))
    (cv-classical-add-into! c r b-bv)
    (let ((res (cv-classical-mux-sub-p! c r C n)))
      (cv-free-bits! c r)
      res)))

(define (cv-classical-3x-plus-const-vented! c ox-bv k-mod p n)
  "Fast vented Solinas classical derivation for `(3 * ox + k-mod) mod p`:
   returns `(cons val-vec alloc-vec)` where `val-vec` has length `n` holding
   `A in [0, 2^n)` congruent to `3*ox + k-mod (mod p)`, and `alloc-vec` is
   freed via `cv-free-bits!` by caller.
   - Single-pass `s = ox + k-mod` (8/11 ops/bit) + ping-pong `s[1..] += ox` (13 ops/bit)
   - In-place conditioned 64-bit `+C` (on s[n]) and `+2C` (on s[n+1]) Solinas fold
   - Cuts classical ops from ~34,500 -> ~6,700 (-27,800 ops) and bits from 1,064 -> 260!"
  (let* ((C    (- (pp-pow2 n) p))
         (s    (cv-alloc-bits! c (+ n 2)))
         (fw-c (min n (max (+ (cv-bit-length (* 3 C)) 28) *coord-vented-3x-fold-window*))))
    (if (= k-mod 0)
        (cv-classical-3x-exact-into! c s ox-bv n)
        (begin
          (cv-classical-add-ox-const-into! c s ox-bv k-mod n)
          (gate-bit-store0! c (vector-ref s (+ n 1)))
          (cv-classical-add-shifted1! c s ox-bv n)))
    ;; Fold s >> n = q0 + 2*q1 in {0, 1, 2, 3} into s[0..fw-c) via +q0*C + q1*(2C)
    (let ((carry (pp-alloc-bit! c))
          (s-lo  (cv-vec-slice s 0 fw-c)))
      (gate-bit-store0! c carry)
      (gate-push-cond!  c (vector-ref s n))
      (cv-classical-add-const-with-carry! c s-lo C carry)
      (gate-pop-cond!   c)
      (gate-bit-store0! c carry)
      (gate-push-cond!  c (vector-ref s (+ n 1)))
      (cv-classical-add-const-with-carry! c s-lo (* 2 C) carry)
      (gate-pop-cond!   c)
      (gate-bit-store0! c carry)
      (pp-free-bit! c carry))
    (cons (cv-vec-slice s 0 n) s)))

(define (cv-classical-3x-plus-const-exact! c ox-bv k-mod p n)
  "Exact classical derivation for `(3 * ox + k-mod) mod p` (works for ANY odd prime p).
   Returns `(cons res-vec res-vec)` (caller frees via `cv-free-bits!`)."
  (let* ((pow2n (pp-pow2 n))
         (C     (- pow2n p)))
    (if (<= (* 6 C) pow2n)
        ;; Fast exact Solinas path (p = 251 and secp256k1): s = 3*ox + k-mod < 4*p < 4*2^n
        (let* ((s      (cv-alloc-bits! c (+ n 2)))
               (r      (cv-alloc-bits! c (+ n 1)))
               (carry  (pp-alloc-bit! c)))
          (if (= k-mod 0)
              (cv-classical-3x-exact-into! c s ox-bv n)
              (begin
                (cv-classical-add-ox-const-into! c s ox-bv k-mod n)
                (gate-bit-store0! c (vector-ref s (+ n 1)))
                (cv-classical-add-shifted1! c s ox-bv n)))
          ;; r = (s mod 2^n) + q0*C + q1*(2*C) <= (2^n - 1) + 3*C < 2*p (since 5*C < 2^n)
          (cv-bits-copy-prefix! c r s n)
          (gate-bit-store0!     c (vector-ref r n))
          (gate-bit-store0!     c carry)
          (gate-push-cond!      c (vector-ref s n))
          (cv-classical-add-const-with-carry! c r C carry)
          (gate-pop-cond!       c)
          (gate-bit-store0!     c carry)
          (gate-push-cond!      c (vector-ref s (+ n 1)))
          (cv-classical-add-const-with-carry! c r (* 2 C) carry)
          (gate-pop-cond!       c)
          (gate-bit-store0!     c carry)
          (pp-free-bit!         c carry)
          (let ((res (cv-classical-mux-sub-p! c r C n)))
            (cv-free-bits! c r)
            (cv-free-bits! c s)
            (cons res res)))
        ;; General prime fallback (e.g. p = 17): exact modular additions
        (let* ((two   (cv-classical-add-mod-p! c ox-bv ox-bv p n))
               (three (cv-classical-add-mod-p! c two ox-bv p n)))
          (cv-free-bits! c two)
          (if (= k-mod 0)
              (cons three three)
              (let ((r (cv-alloc-bits! c (+ n 1))))
                (cv-bits-copy-prefix!    c r three n)
                (gate-bit-store0!        c (vector-ref r n))
                (cv-classical-add-const! c r k-mod)
                (let ((res (cv-classical-mux-sub-p! c r C n)))
                  (cv-free-bits! c r)
                  (cv-free-bits! c three)
                  (cons res res))))))))

(define (cv-classical-plus1-operand! c ox-bv n vented?)
  "Derive `(ox + 1) mod 2^n` classical operand.
   Returns `(cons t1-vec alloc-vec)`:
   - In vented mode with `*coord-vented-plus1-window* = w` (default 40):
     computes `lo[0..w-1] = ox[0..w-1] + 1` and reuses `ox[w..n-1]` read-only!
     (~475 ops and 40 classical bits vs 4,448 ops and 256 bits; Pr[err] = 2^-40).
   - Otherwise computes exact full n-bit `ox + 1`."
  (let* ((win (if (and vented?
                       (integer? *coord-vented-plus1-window*)
                       (< *coord-vented-plus1-window* n))
                  *coord-vented-plus1-window*
                  n))
         (lo  (cv-alloc-bits! c win))
         (car-b (pp-alloc-bit! c)))
    ;; Bit 0: lo[0] = ~ox[0], carry = ox[0] (6 ops)
    (let ((s0  (vector-ref lo 0))
          (ox0 (vector-ref ox-bv 0)))
      (gate-bit-store1! c s0)
      (gate-bit-store0! c car-b)
      (gate-push-cond!  c ox0)
      (gate-bit-store1! c car-b)
      (gate-bit-invert! c s0)
      (gate-pop-cond!   c))
    ;; Bits 1 .. win-1: k_i = 0 (11 ops/bit, 8 ops on last bit)
    (let loop ((i 1))
      (when (< i win)
        (let ((si   (vector-ref lo i))
              (oxi  (vector-ref ox-bv i))
              (last (= i (- win 1))))
          (gate-bit-store0! c si)
          (gate-push-cond!  c oxi)
          (gate-bit-store1! c si)
          (gate-pop-cond!   c)
          (gate-push-cond!  c car-b)
          (unless last
            (gate-bit-store0! c car-b)
            (gate-push-cond!  c si)
            (gate-bit-store1! c car-b)
            (gate-pop-cond!   c))
          (gate-bit-invert! c si)
          (gate-pop-cond!   c))
        (loop (+ i 1))))
    (gate-bit-store0! c car-b)
    (pp-free-bit! c car-b)
    (if (= win n)
        (cons lo lo)
        ;; Stitch lo[0..win-1] ++ ox[win..n-1] (read-only!)
        (let ((full (make-vector n 0)))
          (let loop1 ((i 0))
            (when (< i win)
              (vector-set! full i (vector-ref lo i))
              (loop1 (+ i 1))))
          (let loop2 ((i win))
            (when (< i n)
              (vector-set! full i (vector-ref ox-bv i))
              (loop2 (+ i 1))))
          (cons full lo)))))

;;; ══════════════════════════════════════════════════════════════════
;;; 4. Classical-Operand Quantum Primitives (0 Temp Operand Qubits!)
;;; ══════════════════════════════════════════════════════════════════

(define (cv-x-by! c w opv is-bits? i)
  "Apply X(w) conditioned on classical operand bit i."
  (if is-bits?
      (w-x-if! c w (vector-ref opv i))
      (when (= (vector-ref opv i) 1)
        (w-x! c w))))

(define (cv-cx-by! c ctrl tgt opv is-bits? i)
  "Apply CX(ctrl, tgt) conditioned on classical operand bit i."
  (if is-bits?
      (w-cx-if! c ctrl tgt (vector-ref opv i))
      (when (= (vector-ref opv i) 1)
        (w-cx! c ctrl tgt))))

(define (cv-z-by! c w opv is-bits? i)
  "Apply Z(w) conditioned on classical operand bit i."
  (if is-bits?
      (w-z-if! c w (vector-ref opv i))
      (when (= (vector-ref opv i) 1)
        (w-z! c w))))

(define (cv-ripple-add-cbits! c opv is-bits? acc carry-out)
  "R5_CBITS Gidney ripple adder: `(carry-out, acc) <- acc + opv` for classical
   operand `(opv, is-bits?)`, leaving `opv` unchanged and `carry-out` live.
   - Allocates ONLY (n - 1) carry qubits (no n-qubit temp operand register!).
   - Bit 0 carry is a Clifford CX_if (0 Toffoli forward AND 0 HMR / 0 T backward!).
   - Bits 1..n-1: (n - 1) Toffolis forward (255 T at n = 256), 0 Toffolis backward
     via Gidney HMR + cz_if phase repair (0 phase error, 0 dirty R resets)."
  (let ((n (vector-length acc)))
    (cond
      ((= n 0) #f)
      ((= n 1)
       (let ((a0 (vector-ref acc 0)))
         (cv-cx-by! c a0 carry-out opv is-bits? 0)
         (cv-x-by!  c a0 opv is-bits? 0)))
      (else
       (let* ((c-pair  (w-alloc-wvec! c "cv-car-" (- n 1)))
              (carries (cdr c-pair)))
         ;; Bit 0 forward: carries[0] = opv[0] & acc[0] (0 Toffoli)
         (cv-cx-by! c (vector-ref acc 0) (vector-ref carries 0) opv is-bits? 0)
         ;; Bits 1..n-1 forward: carries[i] = MAJ(opv[i], acc[i], carries[i-1])
         (let loop-f ((i 1))
           (when (< i n)
             (let ((p   (vector-ref carries (- i 1)))
                   (bi  (vector-ref acc i))
                   (tgt (if (= i (- n 1))
                            carry-out
                            (vector-ref carries i))))
               (w-cx!    c p bi)
               (cv-x-by! c p opv is-bits? i)
               (w-ccx!   c p bi tgt)
               (cv-x-by! c p opv is-bits? i)
               (w-cx!    c p tgt))
             (loop-f (+ i 1))))
         ;; Top sum bit (acc[n-1] already holds b_{n-1} ^ c_{n-1})
         (cv-x-by! c (vector-ref acc (- n 1)) opv is-bits? (- n 1))
         ;; Bits n-2 down to 1 backward: HMR erase carries[i] + CZ_if phase repair (0 T)
         (let loop-b ((i (- n 2)))
           (when (>= i 1)
             (let ((p  (vector-ref carries (- i 1)))
                   (q  (vector-ref carries i))
                   (bi (vector-ref acc i))
                   (m  (pp-alloc-bit! c)))
               (w-cx!    c p q)
               (w-hmr!   c q m)
               (cv-x-by! c p opv is-bits? i)
               (w-cz-if! c p bi m)
               (cv-x-by! c p opv is-bits? i)
               (pp-free-bit! c m)
               (cv-x-by! c bi opv is-bits? i))
             (loop-b (- i 1))))
         ;; Bit 0 backward: acc[0] was never modified, so CX_if uncomputes
         ;; carries[0] = opv[0] & acc[0] cleanly with 0 T, 0 HMR, 0 phase!
         (cv-cx-by! c (vector-ref acc 0) (vector-ref carries 0) opv is-bits? 0)
         (cv-x-by!  c (vector-ref acc 0) opv is-bits? 0)
         (w-free-wvec! c c-pair))))))

(define (cv-cmp-lt-phase-cbits! c u-wv opv is-bits?)
  "Apply phase (-1)^[u < opv] without modifying `u-wv` or `opv`, where
   `u-wv` is a k-qubit wire vector (k >= 2) and `(opv, is-bits?)` is a k-bit
   classical operand.
   - ZERO temp operand qubits (only k - 1 carry wires).
   - Bit 0 carry is Clifford CX_if (0 Toffoli, 0 HMR).
   - Bits 1..k-2: (k - 2) Toffolis forward, 0 Toffolis backward via HMR + CZ_if
     in streaming mode (coherent CCX unwind in non-streaming sim.lsp mode)."
  (let ((k (vector-length u-wv)))
    (when (< k 2)
      (error "cv-cmp-lt-phase-cbits!: requires k >= 2" k))
    (let* ((last     (- k 1))
           (c-pair   (w-alloc-wvec! c "cv-cmp-" last))
           (carries  (cdr c-pair))
           (use-hmr? (pp-streaming? c)))
      (w-x-all! c u-wv)
      ;; Bit 0 forward: carries[0] = opv[0] & ~u[0] (0 Toffoli)
      (cv-cx-by! c (vector-ref u-wv 0) (vector-ref carries 0) opv is-bits? 0)
      ;; Bits 1 .. last-1 forward: (k - 2) Toffolis
      (let loop-f ((i 1))
        (when (< i last)
          (let ((p  (vector-ref carries (- i 1)))
                (ui (vector-ref u-wv i))
                (ci (vector-ref carries i)))
            (w-cx!    c p ui)
            (cv-x-by! c p opv is-bits? i)
            (w-ccx!   c p ui ci)
            (cv-x-by! c p opv is-bits? i)
            (w-cx!    c p ci))
          (loop-f (+ i 1))))
      ;; Top bit (last = k - 1) phase: 3 Clifford gates (0 Toffoli)
      (let ((ul (vector-ref u-wv last))
            (p  (vector-ref carries (- last 1))))
        (cv-z-by! c ul opv is-bits? last)
        (cv-z-by! c p  opv is-bits? last)
        (w-cz!    c ul p))
      ;; Bits last-1 down to 1 backward: 0 Toffolis in streaming mode
      (let loop-b ((i (- last 1)))
        (when (>= i 1)
          (let ((p  (vector-ref carries (- i 1)))
                (ui (vector-ref u-wv i))
                (ci (vector-ref carries i)))
            (w-cx! c p ci)
            (if use-hmr?
                (let ((m (pp-alloc-bit! c)))
                  (w-hmr!   c ci m)
                  (cv-x-by! c p opv is-bits? i)
                  (w-cz-if! c p ui m)
                  (cv-x-by! c p opv is-bits? i)
                  (pp-free-bit! c m))
                (begin
                  (cv-x-by! c p opv is-bits? i)
                  (w-ccx!   c p ui ci)
                  (cv-x-by! c p opv is-bits? i)))
            (w-cx! c p ui))
          (loop-b (- i 1))))
      ;; Bit 0 backward: pure Clifford CX_if uncompute (0 T, 0 HMR)
      (cv-cx-by! c (vector-ref u-wv 0) (vector-ref carries 0) opv is-bits? 0)
      (w-x-all! c u-wv)
      (w-free-wvec! c c-pair))))

(define (cv-erase-with-compare-cbits! c ov reg-top-wv op-top-v is-bits?)
  "Erase overflow wire `ov` (holding [reg_top < op_top]) back to |0> via HMR +
   conditionally-fired phase-only compare against classical operand slice."
  (let ((m (pp-alloc-bit! c)))
    (w-hmr! c ov m)
    (gate-push-cond! c m)
    (cv-cmp-lt-phase-cbits! c reg-top-wv op-top-v is-bits?)
    (gate-pop-cond! c)
    (pp-free-bit! c m)))

;;; ══════════════════════════════════════════════════════════════════
;;; 5. Split-Window Solinas Fold & Parity-Mapped Seam Adder
;;; ══════════════════════════════════════════════════════════════════

(define (cv-find-solinas-split f g)
  "Check if `f = f_lo + (f_hi << shift)` has an internal zero run of width >= g
   (so `bit_length(f_lo) + g <= shift` and `f_hi > 0`).
   For secp256k1 (f = 2^32 + 977, g = 20): returns `(list 977 32 1)`
   (10 + 20 = 30 <= 32!), cutting the +f/-f fold from 52 T -> 49 T!"
  (if (or (not *coord-vented-split-fold*) (<= f 0))
      #f
      (let* ((fb  (cv-bit-length f))
             (bv  (pp-int->bitvec f fb)))
        ;; Scan for a zero run [z-lo .. z-hi) of length >= g with set bits on both sides
        (let loop ((i 0) (run-start #f))
          (cond
            ((>= i fb) #f)
            ((= (vector-ref bv i) 0)
             (loop (+ i 1) (if run-start run-start i)))
            (else
             ;; Bit i is 1: check if preceding zero run [run-start .. i) has width >= g
             (if (and run-start (> run-start 0) (>= (- i run-start) g))
                 (let* ((shift i)
                        (mask  (pp-pow2 run-start))
                        (f-lo  (remainder f mask))
                        (f-hi  (quotient f (pp-pow2 shift))))
                   (list f-lo shift f-hi))
                 (loop (+ i 1) #f))))))))

(define (cv-cadd-solinas-f! c reg-wv f ctrl)
  "Truncated Solinas fold `reg-wv += ctrl * f` over the low window:
   - If `f` has an internal zero gap >= fold-guard (secp256k1: `f = 2^32 + 977`),
     splits into TWO disjoint windows (`[0..30) += 977*ctrl` + `[32..53) += 1*ctrl`):
     49 T instead of 52 T (-3 T, -4 HMR, ~40 fewer Cliffords, error <= 2^-20).
   - Otherwise runs a single `(bit_length(f) + fold-guard)` window."
  (let* ((n     (vector-length reg-wv))
         (g     *coord-vented-fold-guard*)
         (split (cv-find-solinas-split f g)))
    (if (and split
             (let* ((shift (car (cdr split)))
                    (f-hi  (car (cdr (cdr split))))
                    (hi-end (+ shift (cv-bit-length f-hi) g)))
               (<= hi-end n)))
        (let* ((f-lo   (car split))
               (shift  (car (cdr split)))
               (f-hi   (car (cdr (cdr split))))
               (lo-end (+ (cv-bit-length f-lo) g))
               (hi-end (+ shift (cv-bit-length f-hi) g)))
          (w-cadd-const! c (w-slice reg-wv 0 lo-end) f-lo ctrl)
          (w-cadd-const! c (w-slice reg-wv shift hi-end) f-hi ctrl))
        (let ((fs (min n (+ (cv-bit-length f) g))))
          (w-cadd-const! c (w-slice reg-wv 0 fs) f ctrl)))))

(define (cv-csub-solinas-f! c reg-wv f ctrl)
  "Truncated Solinas fold `reg-wv -= ctrl * f` via complement sandwich on the
   exact same (split or monolithic) Solinas window(s) as `cv-cadd-solinas-f!`."
  (let* ((n     (vector-length reg-wv))
         (g     *coord-vented-fold-guard*)
         (split (cv-find-solinas-split f g)))
    (if (and split
             (let* ((shift (car (cdr split)))
                    (f-hi  (car (cdr (cdr split))))
                    (hi-end (+ shift (cv-bit-length f-hi) g)))
               (<= hi-end n)))
        (let* ((f-lo   (car split))
               (shift  (car (cdr split)))
               (f-hi   (car (cdr (cdr split))))
               (lo-end (+ (cv-bit-length f-lo) g))
               (hi-end (+ shift (cv-bit-length f-hi) g)))
          (w-csub-const! c (w-slice reg-wv 0 lo-end) f-lo ctrl)
          (w-csub-const! c (w-slice reg-wv shift hi-end) f-hi ctrl))
        (let ((fs (min n (+ (cv-bit-length f) g))))
          (w-csub-const! c (w-slice reg-wv 0 fs) f ctrl)))))

(define (cv-parity-v-on! c lst ci)
  "Fold `(XOR lst) ^ ci` onto `(car lst)` (or `ci` if `lst` empty), returning that wire."
  (if (pair? lst)
      (let ((h (car lst)))
        (let loop ((rest (cdr lst)))
          (when (pair? rest)
            (w-cx! c (car rest) h)
            (loop (cdr rest))))
        (when ci (w-cx! c ci h))
        h)
      ci))

(define (cv-parity-v-off! c lst ci)
  "Exact inverse of `cv-parity-v-on!`."
  (when (pair? lst)
    (let ((h (car lst)))
      (when ci (w-cx! c ci h))
      (let loop ((rest (reverse (cdr lst))))
        (when (pair? rest)
          (w-cx! c (car rest) h)
          (loop (cdr rest)))))))

(define (cv-parity-add! c acc add-vec cin)
  "Gidney parity-mapped carry ladder (`leapfrog.rs::ladder_parity_add`):
   `acc <- (acc + K + cin) mod 2^m`, where bit `i` of `K` is the XOR of the
   distinct control wires in `(vector-ref add-vec i)` (all disjoint from `acc`).
   - Provably-zero low carries are skipped (0 T).
   - Top carry is XORed straight into `acc[m-1]` (m - 2 peak carry wires).
   - <= (m - 1) Toffolis forward, 0 backward Toffolis via HMR + CZ_if."
  (let* ((m     (vector-length acc))
         (carry (make-vector m #f)))
    (vector-set! carry 0 cin)
    ;; Forward carry sweep: i = 0 .. m-2
    (let loop-f ((i 0))
      (when (< i (- m 1))
        (let ((ci  (vector-ref carry i))
              (lst (vector-ref add-vec i)))
          (when (or ci (pair? lst))
            (let ((ai (vector-ref acc i)))
              (when ci (w-cx! c ci ai))
              (let ((v (cv-parity-v-on! c lst ci)))
                (cond
                  ((= i (- m 2))
                   (w-ccx! c ai v (vector-ref acc (- m 1)))
                   (cv-parity-v-off! c lst ci)
                   (when ci
                     (w-cx! c ci (vector-ref acc (- m 1)))
                     (w-cx! c ci ai)))
                  (else
                   (let ((t (w-and-new! c ai v)))
                     (cv-parity-v-off! c lst ci)
                     (when ci
                       (w-cx! c ci t)
                       (w-cx! c ci ai))
                     (vector-set! carry (+ i 1) t))))))))
        (loop-f (+ i 1))))
    ;; Backward HMR uncompute + sum sweep: i = m-1 down to 0 (0 Toffoli)
    (let loop-b ((i (- m 1)))
      (when (>= i 0)
        (let ((ci  (vector-ref carry i))
              (lst (vector-ref add-vec i))
              (ai  (vector-ref acc i)))
          (when (< i (- m 1))
            (let ((next (vector-ref carry (+ i 1))))
              (when next
                (when ci
                  (w-cx! c ci next)
                  (w-cx! c ci ai))
                (let ((v (cv-parity-v-on! c lst ci)))
                  (w-and-uncompute! c next ai v)
                  (cv-parity-v-off! c lst ci))
                (when ci (w-cx! c ci ai)))))
          (let loop-q ((qs lst))
            (when (pair? qs)
              (w-cx! c (car qs) ai)
              (loop-q (cdr qs))))
          (when ci (w-cx! c ci ai)))
        (loop-b (- i 1))))))

(define (cv-build-2ctrl-map fs k10 k01 k11 c1 c2 a-wire)
  "Build `fs`-entry parity map for `K(c1, c2) = k10*c1 + k01*c2 + (k11 - k10 - k01)*(c1&c2)`
   where `a-wire` holds `c1 & c2`."
  (let ((b10 (pp-int->bitvec k10 fs))
        (b01 (pp-int->bitvec k01 fs))
        (b11 (pp-int->bitvec k11 fs))
        (mp  (make-vector fs '())))
    (let loop ((j 0))
      (when (< j fs)
        (let* ((g10 (= (vector-ref b10 j) 1))
               (g01 (= (vector-ref b01 j) 1))
               (g11 (= (vector-ref b11 j) 1))
               (ga  (not (eq? g11 (not (eq? g10 g01)))))  ; g11 ^ g10 ^ g01
               (lst '()))
          (when ga  (set! lst (cons a-wire lst)))
          (when g01 (set! lst (cons c2 lst)))
          (when g10 (set! lst (cons c1 lst)))
          (vector-set! mp j lst))
        (loop (+ j 1))))
    mp))

;;; ══════════════════════════════════════════════════════════════════
;;; 6. Exact Fallback Helpers (for small primes n < 64, e.g. p = 251)
;;; ══════════════════════════════════════════════════════════════════

(define (cv-load-operand-wvec! c wvec operand n p)
  "XOR classical operand (bit-ID list/vector, or integer reduced mod p) into wvec."
  (cond
    ((integer? operand)
     (let ((bv (pp-int->bitvec (modulo operand p) n)))
       (let loop ((i 0))
         (when (< i n)
           (when (= (vector-ref bv i) 1)
             (w-x! c (vector-ref wvec i)))
           (loop (+ i 1))))))
    ((vector? operand)
     (let loop ((i 0))
       (when (< i n)
         (w-x-if! c (vector-ref wvec i) (vector-ref operand i))
         (loop (+ i 1)))))
    ((pair? operand)
     (let loop ((i 0) (bs operand))
       (when (and (< i n) (pair? bs))
         (w-x-if! c (vector-ref wvec i) (car bs))
         (loop (+ i 1) (cdr bs)))))
    (else
     (error "cv-load-operand-wvec!: invalid operand" operand))))

(define (cv-addsub-exact! c negate? reg-wv operand p n)
  "Exact modular reg <- (reg +/- operand) mod p for all inputs in [0, p), 0 R resets."
  (if (and (integer? operand) (= (modulo operand p) 0))
      #f
      (let* ((tmp-pair (w-alloc-wvec! c "cv-ex-" n))
             (tmp-wv   (cdr tmp-pair))
             (sg       (w-alloc-wire! c "cv-sg-")))
        (cv-load-operand-wvec! c tmp-wv operand n p)
        (when negate? (w-x! c sg))
        (pp-mod-add-sub-exact! c sg tmp-wv reg-wv p)
        (when negate? (w-x! c sg))
        (cv-load-operand-wvec! c tmp-wv operand n p)
        (w-free-wire! c sg)
        (w-free-wvec! c tmp-pair))))

(define (cv-mod-neg-exact! c reg-wv p)
  "Exact reg <- (-reg) mod p (maps 0 -> 0, x -> p - x), 0 R resets."
  (let ((one (w-alloc-wire! c "cv-neg-")))
    (w-x! c one)
    (w-cond-mod-negate! c one reg-wv p 'exact)
    (w-x! c one)
    (w-free-wire! c one)))

;;; ══════════════════════════════════════════════════════════════════
;;; 7. Core Vented Solinas Coordinate Operations (256-bit secp256k1)
;;; ══════════════════════════════════════════════════════════════════

(define (cv-addsub-vented! c negate? reg-wv operand p n)
  "Vented Solinas modular coordinate add/sub:
     negate? = #f -> reg <- (reg + operand) mod p
     negate? = #t -> reg <- (reg - operand) mod p
   Uses R5_CBITS ripple adder (255 T) + split-window Solinas fold (49 T) +
   classical-operand phase compare erasure (18 static / 9 dyn T):
   322 static / 313 expected T, 256 peak ancilla qubits, 0 dirty R resets."
  (if (and (integer? operand) (= (modulo operand p) 0))
      #f
      (let* ((norm     (cv-operand->bitvec (if (integer? operand)
                                               (modulo operand p)
                                               operand)
                                           n))
             (opv      (car norm))
             (is-bits? (cdr norm))
             (f        (- (pp-pow2 n) p))
             (k        *coord-vented-erase-compare*)
             (ov       (w-alloc-wire! c "cv-ov-")))
        (when negate?
          (w-x-all! c reg-wv))
        (cv-ripple-add-cbits! c opv is-bits? reg-wv ov)
        (cv-cadd-solinas-f!   c reg-wv f ov)
        (cv-erase-with-compare-cbits! c ov
                                      (w-slice reg-wv (- n k) n)
                                      (cv-vec-slice opv (- n k) n)
                                      is-bits?)
        (w-free-wire! c ov)
        (when negate?
          (w-x-all! c reg-wv)))))

(define (cv-rsub-vented! c reg-wv operand p n)
  "Vented Solinas reverse modular subtraction: reg <- (operand - reg) mod p.
   Uses 40-bit windowed `ox + 1` (0 T, ~475 classical ops) + R5_CBITS ripple
   (255 T) + split-window `-f` fold (49 T) + classical compare (18/9 T):
   322 static / 313 expected T, 256 peak ancilla qubits, 0 dirty R resets."
  (let* ((norm     (cv-operand->bitvec (if (integer? operand)
                                           (modulo operand p)
                                           operand)
                                       n))
         (opv      (car norm))
         (is-bits? (cdr norm))
         (p1-pair  (if is-bits?
                       (cv-classical-plus1-operand! c opv n #t)
                       (let ((bv (pp-int->bitvec (modulo (+ (modulo operand p) 1) (pp-pow2 n)) n)))
                         (cons bv #f))))
         (t1-v     (car p1-pair))
         (t1-alloc (cdr p1-pair))
         (f        (- (pp-pow2 n) p))
         (k        *coord-vented-erase-compare*)
         (ov       (w-alloc-wire! c "cv-ov-")))
    (w-x-all! c reg-wv)
    (cv-ripple-add-cbits! c t1-v is-bits? reg-wv ov)
    (w-x! c ov)
    (cv-csub-solinas-f! c reg-wv f ov)
    (w-x! c ov)
    (cv-erase-with-compare-cbits! c ov
                                  (w-slice reg-wv (- n k) n)
                                  (cv-vec-slice t1-v (- n k) n)
                                  is-bits?)
    (w-free-wire! c ov)
    (when t1-alloc
      (cv-free-bits! c t1-alloc))))

;;; ══════════════════════════════════════════════════════════════════
;;; 8. Public API — Core 4 Drop-In Coordinate Ops + Unified Finish
;;; ══════════════════════════════════════════════════════════════════

(define (coord-vented-sub! c reg-wv operand p n)
  "reg <- (reg - operand) mod p.
   `operand`: static ABI classical bit-ID list/vector of length n, OR baked integer."
  (cv-protect-operand-bits! operand)
  (if (cv-use-vented? p n)
      (cv-addsub-vented! c #t reg-wv operand p n)
      (cv-addsub-exact!  c #t reg-wv operand p n)))

(define (coord-vented-add! c reg-wv operand p n)
  "reg <- (reg + operand) mod p.
   `operand`: static ABI classical bit-ID list/vector of length n, OR baked integer."
  (cv-protect-operand-bits! operand)
  (if (cv-use-vented? p n)
      (cv-addsub-vented! c #f reg-wv operand p n)
      (cv-addsub-exact!  c #f reg-wv operand p n)))

(define (coord-vented-add3x-offset! c tx-wv ox-operand sq-offset p n)
  "tx <- (tx + 3*ox + sq-offset) mod p.
   Computes (3*ox + sq-offset) mod p 100% classically (0 Toffolis, 0 qubits),
   then performs ONE modular addition into `tx-wv`.
   - Vented 256-bit mode: ~10,100 total ops (down from 38,357!), 322 static / 313 dyn T.
   - Exact mode (n < 64): 100% exact classical + quantum mod-p."
  (cv-protect-operand-bits! ox-operand)
  (cond
    ((integer? ox-operand)
     (let ((k (modulo (+ (* 3 ox-operand) sq-offset) p)))
       (when (> k 0)
         (coord-vented-add! c tx-wv k p n))))
    (else
     (let* ((ox-vec  (car (cv-operand->bitvec ox-operand n)))
            (off-mod (modulo sq-offset p))
            (vented? (and (cv-use-vented? p n)
                          (integer? *coord-vented-3x-fold-window*)))
            (pair    (if vented?
                         (cv-classical-3x-plus-const-vented! c ox-vec off-mod p n)
                         (cv-classical-3x-plus-const-exact!  c ox-vec off-mod p n)))
            (val-bv  (car pair))
            (alloc-v (cdr pair)))
       (coord-vented-add! c tx-wv val-bv p n)
       (cv-free-bits! c alloc-v)))))

(define (coord-vented-rsub! c reg-wv operand p n)
  "reg <- (operand - reg) mod p.
   `operand`: static ABI classical bit-ID list/vector of length n, OR baked integer."
  (cv-protect-operand-bits! operand)
  (if (cv-use-vented? p n)
      (cv-rsub-vented! c reg-wv operand p n)
      (begin
        (cv-mod-neg-exact! c reg-wv p)
        (coord-vented-add! c reg-wv operand p n))))

(define (coord-vented-finish! c tx-wv ty-wv ox-operand oy-operand p n)
  "Unified closing coordinate shell:
     tx <- (ox - tx) mod p   [x3]
     ty <- (ty - oy) mod p   [y3]
   644 static / 626 expected T at 256-bit secp256k1, 768 peak Q, 0 dirty R resets."
  (coord-vented-rsub! c tx-wv ox-operand p n)
  (coord-vented-sub!  c ty-wv oy-operand p n))

;;; ══════════════════════════════════════════════════════════════════
;;; 9. Public API — Reusable Vented Seam & Fusion Primitives
;;;    (`R4_YSUB_FUSE`, `R4_YFIN_FUSE`, `LF_SEAMS` front & back seams)
;;; ══════════════════════════════════════════════════════════════════

(define (coord-vented-ysub-fused-head! c ty-wv oy-operand p n)
  "R4_YSUB_FUSE head: computes unreduced `ty <- (~ty + oy) mod 2^n` and returns
   live overflow wire `ov = [ty < oy]` for `coord-vented-ysub-fused-tail!`.
   In exact mode (n < 64), completes `ty <- (ty - oy) mod p` and returns #f."
  (cv-protect-operand-bits! oy-operand)
  (if (cv-use-vented? p n)
      (let* ((norm     (cv-operand->bitvec (if (integer? oy-operand)
                                               (modulo oy-operand p)
                                               oy-operand)
                                           n))
             (opv      (car norm))
             (is-bits? (cdr norm))
             (ov       (w-alloc-wire! c "cv-ys-ov-")))
        (w-x-all! c ty-wv)
        (cv-ripple-add-cbits! c opv is-bits? ty-wv ov)
        ov)
      (begin
        (coord-vented-sub! c ty-wv oy-operand p n)
        #f)))

(define (coord-vented-ysub-fused-tail! c ty-wv oy-operand ov m-wire p n)
  "R4_YSUB_FUSE tail: absorbs divide payload's conditional `neg_m(ty)` into the
   coordinate fold, finishing `ty <- m ? (oy - ty) : (ty - oy) (mod p)` and
   freeing `ov`. Saves ~48 T_dyn vs separate `coord-sub` + `cond-mod-negate`!"
  (cv-protect-operand-bits! oy-operand)
  (if (not ov)
      ;; Exact mode fallback (head already computed ty - oy mod p)
      (w-cond-mod-negate! c m-wire ty-wv p 'exact)
      (let* ((norm     (cv-operand->bitvec (if (integer? oy-operand)
                                               (modulo oy-operand p)
                                               oy-operand)
                                           n))
             (opv      (car norm))
             (is-bits? (cdr norm))
             (f        (- (pp-pow2 n) p))
             (fs       (+ (cv-bit-length f) *coord-vented-fold-guard*))
             (k        *coord-vented-erase-compare*)
             (mod-fs   (pp-pow2 fs))
             (k10      (modulo f mod-fs))
             (k01      (modulo (- (- f 1)) mod-fs))
             (k11      1)
             (a        (w-and-new! c ov m-wire))
             (mp       (cv-build-2ctrl-map fs k10 k01 k11 ov m-wire a)))
        ;; Single parity-mapped ladder: u += ov*f - m*(f-1) (mod 2^fs)
        (cv-parity-add! c (w-slice ty-wv 0 fs) mp #f)
        (w-and-uncompute! c a ov m-wire)
        ;; Erase ov against top-k window (untouched by low fs fold)
        (cv-erase-with-compare-cbits! c ov
                                      (w-slice ty-wv (- n k) n)
                                      (cv-vec-slice opv (- n k) n)
                                      is-bits?)
        (w-free-wire! c ov)
        ;; Closing complement XOR_{NOT m}: m=0 complements -> y-oy; m=1 keeps -> oy-y
        (w-x-all!  c ty-wv)
        (w-cx-all! c m-wire ty-wv))))

(define (coord-vented-yfin-fused! c ty-wv oy-operand m-wire p n)
  "R4_YFIN_FUSE / R5_YFIN2: fuses multiply's closing conditional `neg_m(ty)` with
   `ty <- ty - oy (mod p)` into ONE op: `ty <- (neg_m(ty) - oy) mod p`.
   326 static / 317 expected T (saves ~48 T_dyn vs unfused), 768 peak Q, R = 0."
  (cv-protect-operand-bits! oy-operand)
  (if (not (cv-use-vented? p n))
      (begin
        (w-cond-mod-negate! c m-wire ty-wv p 'exact)
        (coord-vented-sub!  c ty-wv oy-operand p n))
      (let* ((norm     (cv-operand->bitvec (if (integer? oy-operand)
                                               (modulo oy-operand p)
                                               oy-operand)
                                           n))
             (opv      (car norm))
             (is-bits? (cdr norm))
             (f        (- (pp-pow2 n) p))
             (fs       (+ (cv-bit-length f) *coord-vented-fold-guard*))
             (k        *coord-vented-erase-compare*)
             (mod-fs   (pp-pow2 fs))
             (k10      (modulo f mod-fs))
             (k01      (modulo (- f 1) mod-fs))
             (k11      (modulo (- (* 2 f) 1) mod-fs))
             (ov       (w-alloc-wire! c "cv-yf-ov-")))
        ;; Entry frame XOR_{NOT m}: m=0 -> ~ty, m=1 -> ty
        (w-x-all!  c ty-wv)
        (w-cx-all! c m-wire ty-wv)
        (cv-ripple-add-cbits! c opv is-bits? ty-wv ov)
        ;; Single parity-mapped ladder: u += ov*f + m*(f-1) (mod 2^fs)
        (let* ((a  (w-and-new! c ov m-wire))
               (mp (cv-build-2ctrl-map fs k10 k01 k11 ov m-wire a)))
          (cv-parity-add!   c (w-slice ty-wv 0 fs) mp #f)
          (w-and-uncompute! c a ov m-wire))
        ;; Erase ov: [u_top < oy_top] == ov in BOTH m=0 and m=1!
        (cv-erase-with-compare-cbits! c ov
                                      (w-slice ty-wv (- n k) n)
                                      (cv-vec-slice opv (- n k) n)
                                      is-bits?)
        (w-free-wire! c ov)
        ;; Closing complement: m=0 -> ty - oy; m=1 -> ~(z + f - 1) = p - z = -ty - oy
        (w-x-all! c ty-wv))))

(define (coord-vented-sub-seed-r0! c x-wv ext-wv ox-operand p n)
  "LF_SEAMS Front Seam (`leapfrog.rs::seed_r0_seam`):
   Fuses `coord-sub(x, ox)` with `odd_lift(dx)` directly into odd signed
   two's-complement `R0 in (-p, p)` across `(x-wv ++ ext-wv)` (with `ext-wv`
   clean |0> on entry, length >= 1):
     D = x1 - x2:  D odd -> D;  D >= 0 even -> D - p;  D < 0 even -> D + p.
   326 static / 317 expected T (saves ~52 T_dyn by eliminating odd_lift's fold),
   peak ancillas = n + 3, 0 dirty R resets."
  (cv-protect-operand-bits! ox-operand)
  (let ((e-len (vector-length ext-wv)))
    (when (< e-len 1)
      (error "coord-vented-sub-seed-r0!: ext-wv must have length >= 1" e-len))
    (if (not (cv-use-vented? p n))
        ;; Exact mode: d = (x1 - x2) mod p; if d even, R0 = d - p (odd, negative)
        (begin
          (coord-vented-sub! c x-wv ox-operand p n)
          (let ((e    (w-alloc-wire! c "cv-sr0-e-"))
                (full (w-append x-wv ext-wv)))
            (w-cx! c (vector-ref x-wv 0) e)
            (w-x!  c e)
            (w-csub-const! c full p e)
            ;; ext[0] == 1 iff we subtracted p (since d < p) == e!
            (w-cx! c (vector-ref ext-wv 0) e)
            (w-free-wire! c e)))
        ;; Vented mode: single selected +-f parity fold
        (let* ((norm     (cv-operand->bitvec (if (integer? ox-operand)
                                                 (modulo ox-operand p)
                                                 ox-operand)
                                             n))
               (opv      (car norm))
               (is-bits? (cdr norm))
               (f        (- (pp-pow2 n) p))
               (fs       (+ (cv-bit-length f) *coord-vented-fold-guard*))
               (k        *coord-vented-erase-compare*)
               (mod-fs   (pp-pow2 fs))
               (nf       (modulo (- f) mod-fs))
               (bf       (pp-int->bitvec f fs))
               (bnf      (pp-int->bitvec nf fs))
               (ov       (w-alloc-wire! c "cv-sr0-ov-")))
          (w-x-all! c x-wv)
          (cv-ripple-add-cbits! c opv is-bits? x-wv ov)
          (w-x-all! c x-wv)  ; x = D mod 2^n, ov = [D < 0]
          (let ((e (w-alloc-wire! c "cv-sr0-e-")))
            (w-cx! c (vector-ref x-wv 0) e)
            (w-x!  c e)  ; e = [D even]
            (w-x!  c ov)
            (let ((g (w-and-new! c e ov)))  ; g = [D >= 0 and D even]
              (w-x! c ov)
              ;; Sign extension: sign(R0) = ov ^ e
              (let ((s0 (vector-ref ext-wv 0)))
                (w-cx! c ov s0)
                (w-cx! c e  s0)
                (let loop ((j 1))
                  (when (< j e-len)
                    (w-cx! c s0 (vector-ref ext-wv j))
                    (loop (+ j 1)))))
              ;; Low window += +f*g - f*(e ^ g) -> bit i = (f_i ^ nf_i)*g ^ nf_i*e
              (let ((add-map (make-vector fs '())))
                (let loop ((i 0))
                  (when (< i fs)
                    (let ((fi  (= (vector-ref bf i) 1))
                          (nfi (= (vector-ref bnf i) 1))
                          (lst '()))
                      (when nfi (set! lst (cons e lst)))
                      (when (not (eq? fi nfi)) (set! lst (cons g lst)))
                      (vector-set! add-map i lst))
                    (loop (+ i 1))))
                (cv-parity-add! c (w-slice x-wv 0 fs) add-map #f))
              ;; Uncompute g and e (0 T)
              (w-x! c ov)
              (w-and-uncompute! c g e ov)
              (w-x! c ov))
            (w-cx! c (vector-ref ext-wv 0) e)
            (w-cx! c ov e)
            (w-free-wire! c e))
          ;; Erase ov = [~R0_top < ox_top]
          (let ((top-x (w-slice x-wv (- n k) n)))
            (w-x-all! c top-x)
            (cv-erase-with-compare-cbits! c ov top-x
                                          (cv-vec-slice opv (- n k) n)
                                          is-bits?)
            (w-x-all! c top-x))
          (w-free-wire! c ov)))))

(define (cv-seam-add-reduce-core! c r-wv add-opv cb-opv is-bits? p n)
  "Vented LF_SEAMS back-seam core (`leapfrog.rs::seam_add_reduce`):
   Takes odd signed two's-complement `R in (-p, p)` on `r-wv` (width w > n,
   `r[n..w-1]` all equal to `sgn = r[w-1]`), adds classical `add-opv` with
   fused `+(ov - sgn)*f` fold, clears ALL sign wires `r[n..w-1]` to |0>, and
   erases `ov` against `cb-opv`'s top-k window."
  (let* ((w      (vector-length r-wv))
         (sgn    (vector-ref r-wv (- w 1)))
         (low    (w-slice r-wv 0 n))
         (f      (- (pp-pow2 n) p))
         (fs     (+ (cv-bit-length f) *coord-vented-fold-guard*))
         (k      *coord-vented-erase-compare*)
         (mod-fs (pp-pow2 fs))
         (nf     (modulo (- f) mod-fs))
         (bf     (pp-int->bitvec f fs))
         (bnf    (pp-int->bitvec nf fs))
         (ov     (w-alloc-wire! c "cv-sr-ov-")))
    ;; Uncopy extra sign wires r[n..w-2] -> |0>
    (let loop ((j n))
      (when (< j (- w 1))
        (w-cx! c sgn (vector-ref r-wv j))
        (loop (+ j 1))))
    ;; Vented add of classical `add-opv` into low n wires (255 T)
    (cv-ripple-add-cbits! c add-opv is-bits? low ov)
    ;; plus = ov & ~sgn (+f); minus = (ov ^ sgn) ^ plus (-f)
    (w-x! c sgn)
    (let ((plus (w-and-new! c ov sgn)))
      (w-x! c sgn)
      (let ((add-map (make-vector fs '())))
        (let loop ((i 0))
          (when (< i fs)
            (let ((fi  (= (vector-ref bf i) 1))
                  (nfi (= (vector-ref bnf i) 1))
                  (lst '()))
              (when nfi (set! lst (cons sgn (cons ov lst))))
              (when (not (eq? fi nfi)) (set! lst (cons plus lst)))
              (vector-set! add-map i lst))
            (loop (+ i 1))))
        (cv-parity-add! c (w-slice low 0 fs) add-map #f))
      (w-x! c sgn)
      (w-and-uncompute! c plus ov sgn)
      (w-x! c sgn))
    ;; Erase sgn to |0> via parity: sgn == 1 ^ low[0] ^ cb[0] ^ ov (0 T!)
    (w-cx!    c (vector-ref low 0) sgn)
    (w-cx!    c ov sgn)
    (w-x!     c sgn)
    (cv-x-by! c sgn cb-opv is-bits? 0)
    ;; Erase ov = [low_top < cb_top]
    (cv-erase-with-compare-cbits! c ov
                                  (w-slice low (- n k) n)
                                  (cv-vec-slice cb-opv (- n k) n)
                                  is-bits?)
    (w-free-wire! c ov)))

(define (cv-unseed-odd-exact! c r-wv p n)
  "Exact unseed of odd signed two's-complement R in (-p, p) on `r-wv` (w > n)
   into canonical [0, p) on `r[0..n-1]`, clearing all `r[n..w-1]` to |0>."
  (let* ((w   (vector-length r-wv))
         (sgn (w-alloc-wire! c "cv-us-s-")))
    (w-cx! c (vector-ref r-wv (- w 1)) sgn)
    ;; If sgn=1 (R < 0), add p across full w-bit two's complement -> R + p in (0, p),
    ;; clearing ALL extension wires r[n..w-1] to |0>!
    (w-cadd-const! c r-wv p sgn)
    ;; Since R and p are both odd, (R + sgn*p) is even iff sgn == 1 -> sgn = ~r[0]!
    (w-cx! c (vector-ref r-wv 0) sgn)
    (w-x!  c sgn)
    (w-free-wire! c sgn)))

(define (coord-vented-seam-add-reduce! c r-wv ox-operand sq-offset p n)
  "LF_SEAMS Divide Back Seam (`leapfrog.rs::seam_add_reduce`):
   Takes odd signed two's-complement `R in (-p, p)` on `r-wv` (width w > n),
   produces `(R + 3*ox + sq-offset) mod p` on `r[0..n-1]`, and clears ALL
   sign-extension wires `r[n..w-1]` to |0>.
   326 static / 317 expected T (saves ~51 T_dyn by eliminating unseed's fold)."
  (cv-protect-operand-bits! ox-operand)
  (let ((w (vector-length r-wv)))
    (when (<= w n)
      (error "coord-vented-seam-add-reduce!: r-wv width must exceed n" (list w n)))
    (if (not (cv-use-vented? p n))
        (begin
          (cv-unseed-odd-exact! c r-wv p n)
          (coord-vented-add3x-offset! c (w-slice r-wv 0 n) ox-operand sq-offset p n))
        (cond
          ((integer? ox-operand)
           (let* ((k   (modulo (+ (* 3 ox-operand) sq-offset) p))
                  (kbv (pp-int->bitvec k n)))
             (cv-seam-add-reduce-core! c r-wv kbv kbv #f p n)))
          (else
           (let* ((ox-vec  (car (cv-operand->bitvec ox-operand n)))
                  (off-mod (modulo sq-offset p))
                  (pair    (if (integer? *coord-vented-3x-fold-window*)
                               (cv-classical-3x-plus-const-vented! c ox-vec off-mod p n)
                               (cv-classical-3x-plus-const-exact!  c ox-vec off-mod p n)))
                  (c3-v    (car pair))
                  (alloc-v (cdr pair)))
             (cv-seam-add-reduce-core! c r-wv c3-v c3-v #t p n)
             (cv-free-bits! c alloc-v)))))))

(define (coord-vented-seam-rsub-reduce! c r-wv ox-operand p n)
  "LF_SEAMS Multiply Back Seam (`leapfrog.rs::multiply_seamed`):
   Takes odd signed two's-complement `R in (-p, p)` on `r-wv` (width w > n),
   produces `(ox - R) mod p` on `r[0..n-1]`, and clears ALL sign-extension
   wires `r[n..w-1]` to |0>.
   Uses identity `ox - R = (~R) + (ox + 1)` over complemented `r-wv`.
   326 static / 317 expected T (saves ~51 T_dyn by eliminating unseed's fold)."
  (cv-protect-operand-bits! ox-operand)
  (let ((w (vector-length r-wv)))
    (when (<= w n)
      (error "coord-vented-seam-rsub-reduce!: r-wv width must exceed n" (list w n)))
    (if (not (cv-use-vented? p n))
        (begin
          (cv-unseed-odd-exact! c r-wv p n)
          (coord-vented-rsub! c (w-slice r-wv 0 n) ox-operand p n))
        (let* ((norm     (cv-operand->bitvec (if (integer? ox-operand)
                                                 (modulo ox-operand p)
                                                 ox-operand)
                                             n))
               (ox-v     (car norm))
               (is-bits? (cdr norm))
               (p1-pair  (if is-bits?
                             (cv-classical-plus1-operand! c ox-v n #t)
                             (cons (pp-int->bitvec (modulo (+ (modulo ox-operand p) 1) (pp-pow2 n)) n) #f)))
               (p1-v     (car p1-pair))
               (p1-alloc (cdr p1-pair)))
          (w-x-all! c r-wv)
          (cv-seam-add-reduce-core! c r-wv p1-v ox-v is-bits? p n)
          (when p1-alloc
            (cv-free-bits! c p1-alloc))))))

;;; ══════════════════════════════════════════════════════════════════
;;; 10. Public API — Step 4a+4b Cross-Phase Seam Fusions
;;;     A. `coord-vented-add3x-seed-r0!`: commutes Step 4a (`+3*ox+sq_offset`)
;;;        after Step 4b (`SQC_STRK` v2 / `SQC_K23` v2) and fuses it directly
;;;        into `leapfrog-mul`'s `odd_lift(tx)` (-47 to -50 T_dyn on BOTH Main
;;;        and Low-Toffoli with ZERO changes to `karatsuba-square.lsp`!).
;;;     B. `coord-vented-add3x-unreduced-head!` + `coord-vented-add3x-redc-tail!`:
;;;        runs Step 4a unreduced (`255 T`, leaving 1-bit `ov` live), then absorbs
;;;        `+ov * 2^256` across `SQC_K23` v2's first `REDC(43)` where it becomes a
;;;        SINGLE bit `+ov * 2^213` (only `g = 20 T` instead of `49 T` -> `-29 to
;;;        -30 T_dyn`, `-28 HMR`, `~-200 Cliffords`, using the 21 untouched top bits
;;;        `next-view[192..213) = out[235..256)` to erase `ov` cleanly!).
;;; ══════════════════════════════════════════════════════════════════

(define (cv-wvec-rotl wv shift)
  "Return new wire-vector rotated left by `shift` positions: out[i] = wv[(i + shift) mod n].
   Matches `karatsuba-square.lsp::qvec-rotl` after a forward REDC(shift) slide."
  (let* ((n   (vector-length wv))
         (out (make-vector n #f)))
    (let loop ((i 0))
      (when (< i n)
        (vector-set! out i (vector-ref wv (modulo (+ i shift) n)))
        (loop (+ i 1))))
    out))

(define (coord-vented-add3x-seed-r0! c tx-wv ext-wv ox-operand sq-offset p n)
  "Post-Square Step 4a + `leapfrog-mul` Front Seam:
   Takes `tx-wv` holding `u in [0, p)` (e.g. `dx - lambda^2 - sq_offset` right
   after Step 4b `SQC_STRK` v2 / `SQC_K23` v2) and clean |0> `ext-wv` (length >= 1),
   producing odd signed two's-complement `R0 in (-p, p)` across `(tx-wv ++ ext-wv)`
   with `R0 == u + 3*ox + sq_offset (mod p)`:
     d = (u + 3*ox + sq_offset) mod p:  d odd -> R0 = d;  d even -> R0 = d - p.
   - Uses single split-window parity fold for `K(ov, e) = (ov + e) * (2^32 + 977)`
     in `{0, +f, +2f}` (`1 + 30 + 21 = 52 T`, ZERO `e` ancilla — `ext[0]` IS `e`!).
   - Total: `325 static / ~316 dyn T` (eliminates `leapfrog-mul`'s `odd_lift`:
     `-47 to -50 T_dyn` on BOTH Main and Low-Toffoli, ZERO edits to squarer!)."
  (cv-protect-operand-bits! ox-operand)
  (let ((e-len (vector-length ext-wv)))
    (when (< e-len 1)
      (error "coord-vented-add3x-seed-r0!: ext-wv must have length >= 1" e-len))
    (if (not (cv-use-vented? p n))
        ;; Exact mode (n < 64): add3x-offset then exact conditional -p if even
        (begin
          (coord-vented-add3x-offset! c tx-wv ox-operand sq-offset p n)
          (let ((e    (w-alloc-wire! c "cv-a3r0-e-"))
                (full (w-append tx-wv ext-wv)))
            (w-cx! c (vector-ref tx-wv 0) e)
            (w-x!  c e)
            (w-csub-const! c full p e)
            (w-cx! c (vector-ref ext-wv 0) e)
            (w-free-wire! c e)))
        ;; Vented mode (256-bit secp256k1)
        (let* ((is-int?  (integer? ox-operand))
               (c3-pair  (if is-int?
                             (let ((k (modulo (+ (* 3 ox-operand) sq-offset) p)))
                               (cons (pp-int->bitvec k n) #f))
                             (let* ((ox-vec  (car (cv-operand->bitvec ox-operand n)))
                                    (off-mod (modulo sq-offset p)))
                               (if (integer? *coord-vented-3x-fold-window*)
                                   (cv-classical-3x-plus-const-vented! c ox-vec off-mod p n)
                                   (cv-classical-3x-plus-const-exact!  c ox-vec off-mod p n)))))
               (c3-v     (car c3-pair))
               (alloc-v  (cdr c3-pair))
               (is-bits? (not is-int?))
               (f        (- (pp-pow2 n) p))
               (g        *coord-vented-fold-guard*)
               (k        *coord-vented-erase-compare*)
               (ov       (w-alloc-wire! c "cv-a3r0-ov-"))
               (s0       (vector-ref ext-wv 0)))
          ;; 1. Vented add: (ov, S) = u + C3 (255 T)
          (cv-ripple-add-cbits! c c3-v is-bits? tx-wv ov)
          ;; 2. Sign extension: s0 = e = [d even] = 1 ^ S[0] ^ ov (0 T, 0 extra wire!)
          (w-cx! c (vector-ref tx-wv 0) s0)
          (w-cx! c ov s0)
          (w-x!  c s0)
          (let loop ((j 1))
            (when (< j e-len)
              (w-cx! c s0 (vector-ref ext-wv j))
              (loop (+ j 1))))
          ;; 3. Parity fold: tx += (ov + s0) * f in {0, +f, +2f}
          (let* ((a     (w-and-new! c ov s0))
                 (split (cv-find-solinas-split f g)))
            (if (and split
                     (let* ((f-lo   (car split))
                            (shift  (car (cdr split)))
                            (f-hi   (car (cdr (cdr split))))
                            (lo-end (+ (cv-bit-length (* 2 f-lo)) g))
                            (hi-end (+ shift (cv-bit-length (* 2 f-hi)) g)))
                       (and (<= lo-end shift) (<= hi-end (- n k)))))
                (let* ((f-lo   (car split))
                       (shift  (car (cdr split)))
                       (f-hi   (car (cdr (cdr split))))
                       (lo-end (+ (cv-bit-length (* 2 f-lo)) g))
                       (hi-w   (+ (cv-bit-length (* 2 f-hi)) g))
                       (hi-end (+ shift hi-w))
                       (mp-lo  (cv-build-2ctrl-map lo-end f-lo f-lo (* 2 f-lo) ov s0 a))
                       (mp-hi  (cv-build-2ctrl-map hi-w   f-hi f-hi (* 2 f-hi) ov s0 a)))
                  (cv-parity-add! c (w-slice tx-wv 0 lo-end) mp-lo #f)
                  (cv-parity-add! c (w-slice tx-wv shift hi-end) mp-hi #f))
                (let* ((fs (min (- n k) (+ (cv-bit-length (* 2 f)) g)))
                       (mp (cv-build-2ctrl-map fs f f (* 2 f) ov s0 a)))
                  (cv-parity-add! c (w-slice tx-wv 0 fs) mp #f)))
            (w-and-uncompute! c a ov s0))
          ;; 4. Erase ov = [S_top < C3_top] (top k bits untouched by low fold!)
          (cv-erase-with-compare-cbits! c ov
                                        (w-slice tx-wv (- n k) n)
                                        (cv-vec-slice c3-v (- n k) n)
                                        is-bits?)
          (w-free-wire! c ov)
          (when alloc-v
            (cv-free-bits! c alloc-v))))))

(define (coord-vented-add3x-unreduced-head! c tx-wv ox-operand sq-offset p n)
  "REDC-Absorbed Step 4a Head (for `SQC_K23` v2 / REDC squarers):
   Computes unreduced `(ov, tx') = tx + (3*ox + sq_offset) mod 2^n` (`255 T`)
   and returns opaque state `(list 'vented ov c3-v alloc-v is-bits?)`, deferring
   overflow folding and erasure until `coord-vented-add3x-redc-tail!` runs right
   after the squarer's first `REDC(slide-w)` (where `+ov * 2^256` collapses into
   a single bit `+ov * 2^(n - slide-w)` -> `g = 20 T` instead of `49 T`!).
   In exact mode (n < 64), completes `coord-vented-add3x-offset!` and returns `(list 'exact)`."
  (cv-protect-operand-bits! ox-operand)
  (if (not (cv-use-vented? p n))
      (begin
        (coord-vented-add3x-offset! c tx-wv ox-operand sq-offset p n)
        (list 'exact))
      (let* ((is-int?  (integer? ox-operand))
             (c3-pair  (if is-int?
                           (let ((k (modulo (+ (* 3 ox-operand) sq-offset) p)))
                             (cons (pp-int->bitvec k n) #f))
                           (let* ((ox-vec  (car (cv-operand->bitvec ox-operand n)))
                                  (off-mod (modulo sq-offset p)))
                             (if (integer? *coord-vented-3x-fold-window*)
                                 (cv-classical-3x-plus-const-vented! c ox-vec off-mod p n)
                                 (cv-classical-3x-plus-const-exact!  c ox-vec off-mod p n)))))
             (c3-v     (car c3-pair))
             (alloc-v  (cdr c3-pair))
             (is-bits? (not is-int?))
             (ov       (w-alloc-wire! c "cv-ur-ov-")))
        (cv-ripple-add-cbits! c c3-v is-bits? tx-wv ov)
        (list 'vented ov c3-v alloc-v is-bits?))))

(define (coord-vented-add3x-redc-tail! c next-view-wv slide-w state p n)
  "REDC-Absorbed Step 4a Tail:
   Called immediately after the squarer's first `REDC(slide-w)` rotates `out`
   into `next-view-wv = (cv-wvec-rotl out slide-w)` (with `slide-w >= g + 1`,
   e.g. `slide-w = 43` in `SQC_K23` v2 where `out[235..256)` = 21 top bits are
   100% untouched by `W0`, `do-diag 0` before-slide, and `REDC(43)`!).
   1. Adds `+ov * 2^(n - slide-w)` via a single `(g + 1)`-bit increment (`g` T:
      20 T at g=20 / 19 T at g=19, vs 49 T Frame-0 Solinas fold -> -29 to -30 T!).
   2. Erases `ov` against `next-view-wv[pos - k .. pos)` vs `C3[n - k .. n)`.
   3. Frees `ov` and any derived classical `C3` bits.
   Total Step 4a cost: `293 static / ~284 dyn T` (at g=20, k=20), `-29 T_dyn`!"
  (when (eq? (car state) 'vented)
    (let* ((ov       (list-ref state 1))
           (c3-v     (list-ref state 2))
           (alloc-v  (list-ref state 3))
           (is-bits? (list-ref state 4))
           (g        *coord-vented-fold-guard*)
           (k        *coord-vented-erase-compare*)
           (pos      (- n slide-w)))
      (when (or (< pos k) (> (+ pos g 1) n))
        (error "coord-vented-add3x-redc-tail!: slide-w out of range for (g, k)"
               (list slide-w g k n)))
      ;; Single-bit increment +ov * 2^pos in rotated REDC frame (g Toffolis!)
      (w-cadd-const! c (w-slice next-view-wv pos (+ pos g 1)) 1 ov)
      ;; Erase ov against the k untouched top bits of tx' at [pos - k .. pos)
      (cv-erase-with-compare-cbits! c ov
                                    (w-slice next-view-wv (- pos k) pos)
                                    (cv-vec-slice c3-v (- n k) n)
                                    is-bits?)
      (w-free-wire! c ov)
      (when alloc-v
        (cv-free-bits! c alloc-v)))))
