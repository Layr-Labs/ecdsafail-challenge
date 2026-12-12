;;; y15-onefold.lsp — Batched 3-Add "One-Fold" Modular Payload Replay
;;;
;;; Ports upstream Nov 2026's y15 one-fold payload tick
;;; (`y15_onefold.rs`, `y15_fold_core.rs`, `y33_clears.rs`) into lumbda.
;;;
;;; ── Mathematical Specification ────────────────────────────────────
;;;
;;; Given a Solinas prime p = 2^n - c (with c odd and 15*c < 2^n,
;;; covering toy p = 251 = 2^8 - 5, p = 65521 = 2^16 - 15, and full
;;; 256-bit secp256k1 p = 2^256 - (2^32 + 977)), an n-bit target
;;; register T in [0, p), an n-bit source register S in [0, p), and
;;; 3 sign qubits (s0, s1, s2) where s_i = 0 means +S and s_i = 1
;;; means -S:
;;;
;;;   Forward tick (`y15-onefold-tick-fwd!`):
;;;     T' = (T + (-1)^s0 * S + 2 * (-1)^s1 * S + 4 * (-1)^s2 * S)
;;;          * 2^(-3) mod p,  with T' in [0, p)
;;;
;;;   Reverse tick (`y15-onefold-tick-rev!`):
;;;     T  = (8 * T' - (-1)^s0 * S - 2 * (-1)^s1 * S - 4 * (-1)^s2 * S)
;;;          mod p,           with T  in [0, p)
;;;
;;; Both leave S and (s0, s1, s2) unchanged, with 0 ancilla garbage and
;;; 0 phase leakage across all shots (verified via sim.lsp and CPU
;;; sim_cpu.c 64-shot phase simulation).
;;;
;;; ── Algorithm Overview ──────────────────────────────────────────
;;;
;;; 1. Three Unreduced Adds (zero folds between adds):
;;;    Let S'_i = S if s_i = 0 else (2^n - 1 - S), and
;;;    N_m = s0 + 2*s1 + 4*s2 in [0, 7].
;;;    Compute the (n+3)-bit integer:
;;;      X = T + S'_0 + 2*S'_1 + 4*S'_2 = L + E * 2^n
;;;    where L = X mod 2^n in [0, 2^n) and E = floor(X / 2^n) in [0, 7].
;;;    Cost: 3n Toffoli (fast HMR ripple adders, 0 backward Toffoli).
;;;
;;; 2. Single Sparse-NAF Solinas Fold:
;;;    V = T + K*S = L + N_m + (E - N_m)*c + (E - N_m)*p.
;;;    Choose unique 3-bit low quotient m in [0, 7] such that
;;;      Z = L + N_m + (E - N_m)*c + m*p
;;;        = L + N_m + (E - N_m - m)*c + m*2^n  == 0 (mod 8),
;;;    namely m = (E - N_m - (L + N_m) * p^(-1)) mod 8
;;;    (for secp256k1 where p == -1 mod 8, m = (L + E) mod 8).
;;;    Compute Delta = N_m + (E - N_m - m) * c via sparse NAF of c
;;;    (for secp256k1: c = 1 + 2^4 - 2^6 + 2^10 + 2^32, only 5 terms!)
;;;    and add Delta once into (L, m, neg). The low 3 bits vanish
;;;    identically (000), shift right by 3 yields T_raw = Z / 8 in
;;;    (-c, p + c), and one sparse canonical fix (only low w_c bits!)
;;;    maps T_raw into canonical T' in [0, p).
;;;
;;; 3. Clean Uncomputation (0 backward Toffoli via HMR + 1-op cz_if):
;;;    All internal carries, NAF fold wires, and top overflow/reduction
;;;    ancillas are uncomputed via measured HMR + 1-op gate-cz-if! /
;;;    gate-z-if! phase twins (y33_clears / Gidney measured uncompute),
;;;    guaranteeing exact phase = 0x0 and ancilla = 0 on all inputs.
;;;
;;; 4. Windowed Upstream y15 Mode (`y15-onefold-windowed-fwd!` / `-rev!`):
;;;    Also provides a direct port of upstream Nov 2026 `y15_onefold.rs`
;;;    for 256-bit secp256k1 (MW = 56 fold window, W = low(X) + E +
;;;    (E - Nm - m)*(c - 1), cyclic rotation by 3, esh_out + measured
;;;    20-bit top-carry erase) alongside `y15-naive-3step-ref!` (3
;;;    separate exact signed modular add-halve steps) for direct
;;;    apples-to-apples benchmarking.

(load "lumbda/gates.lsp")
(load "lumbda/adder.lsp")
(load "lumbda/mod-arith.lsp")

;;; ── Classical Bit Allocator (disjoint monotonic IDs for HMR) ─────
;;;
;;; Every HMR in a circuit receives a distinct classical bit ID so that
;;; both sim.lsp's classical reverse check and sim_cpu.c's 64-shot
;;; phase simulator verify cleanly without bit-slot collisions.

(define *y15-bit-base*  1000)
(define *y15-bit-next*  1000)

(define (y15-reset-bits! . base-rest)
  "Reset the y15 HMR classical bit counter (optional starting base)."
  (let ((b (cond ((null? base-rest) *y15-bit-base*)
                 (else (car base-rest)))))
    (set! *y15-bit-base* b)
    (set! *y15-bit-next* b)))

(define (y15-alloc-bit!)
  "Allocate a fresh monotonic classical bit ID for y15 HMR clears."
  (let ((b *y15-bit-next*))
    (set! *y15-bit-next* (+ b 1))
    b))

;;; ── Classical Arithmetic Helpers ─────────────────────────────────

(define (y15-bit-length v)
  "Number of bits needed to represent non-negative integer v (0 -> 0)."
  (let loop ((x v) (bits 0))
    (cond
      ((<= x 0) bits)
      (else (loop (quotient x 2) (+ bits 1))))))

(define (y15-bit-set? k i)
  "Return #t iff bit i (0-indexed) of non-negative integer k is 1."
  (= 1 (remainder (quotient k (expt 2 i)) 2)))

(define (y15-naf c)
  "Compute the Non-Adjacent Form of positive integer c as a list of
   (sign . shift) pairs in ascending shift order, where sign in {1, -1}
   and sum(sign * 2^shift) = c.
   Examples:
     c = 5              -> ((1 . 0) (1 . 2))
     c = 15             -> ((-1 . 0) (1 . 4))
     c = 2^32 + 977     -> ((1 . 0) (1 . 4) (-1 . 6) (1 . 10) (1 . 32))"
  (let loop ((v c) (sh 0) (acc '()))
    (cond
      ((= v 0) (reverse acc))
      ((= (remainder v 2) 0)
       (loop (quotient v 2) (+ sh 1) acc))
      (else
       (let ((d (- 2 (remainder v 4))))
         (loop (quotient (- v d) 2) (+ sh 1) (cons (cons d sh) acc)))))))

(define (y15-mod-inv-2-pow-3 p)
  "Compute 2^(-3) mod p for odd prime p."
  ;; Since p is odd, inv2 = (p + 1) / 2; inv8 = inv2^3 mod p.
  (let* ((inv2 (quotient (+ p 1) 2))
         (inv4 (modulo (* inv2 inv2) p)))
    (modulo (* inv4 inv2) p)))

(define (y15-classical-fwd T S s0 s1 s2 p)
  "Classical ground truth for y15-onefold-tick-fwd!:
   T' = (T + (-1)^s0*S + 2*(-1)^s1*S + 4*(-1)^s2*S) * 2^(-3) mod p."
  (let* ((k0 (cond ((= s0 0) 1) (else -1)))
         (k1 (cond ((= s1 0) 2) (else -2)))
         (k2 (cond ((= s2 0) 4) (else -4)))
         (v  (modulo (+ T (* (+ k0 k1 k2) S)) p)))
    (modulo (* v (y15-mod-inv-2-pow-3 p)) p)))

(define (y15-classical-rev T-prime S s0 s1 s2 p)
  "Classical ground truth for y15-onefold-tick-rev!:
   T = (8*T' - (-1)^s0*S - 2*(-1)^s1*S - 4*(-1)^s2*S) mod p."
  (let* ((k0 (cond ((= s0 0) 1) (else -1)))
         (k1 (cond ((= s1 0) 2) (else -2)))
         (k2 (cond ((= s2 0) 4) (else -4))))
    (modulo (- (* 8 T-prime) (* (+ k0 k1 k2) S)) p)))

;;; ── Qubit-Ref & Linear-Form (Lin) Micro-Engine ───────────────────
;;;
;;; A qref is (reg . idx).
;;; A Lin form is (const . qrefs) where const in {0, 1} and qrefs is
;;; a deduplicated list of qrefs representing their GF(2) XOR sum.
;;;
;;; Mirrors upstream `y15_onefold.rs`'s `Lin` / `lin_and` /
;;; `lin_and_erase` / `maj_wire` / `maj_wire_erase` + `y33_clears`
;;; 1-op `gate-cz-if!` measured uncompute (0 backward Toffoli, 0 phase).

(define (qref reg idx) (cons reg idx))
(define (qref-reg q)   (car q))
(define (qref-idx q)   (cdr q))
(define (qref=? a b)
  (and (eq? (car a) (car b)) (= (cdr a) (cdr b))))

(define (y15-swap-qrefs! c qa qb)
  "Swap two qubits via 3 CNOTs (portable across sim.lsp and sim_cpu.c)."
  (let ((ra (car qa)) (ia (cdr qa))
        (rb (car qb)) (ib (cdr qb)))
    (gate-cx! c ra ia rb ib)
    (gate-cx! c rb ib ra ia)
    (gate-cx! c ra ia rb ib)))

(define (y15-move-to-zero! c src-q dst-zero-q)
  "Move qubit src-q into dst-zero-q (known |0>), leaving src-q = |0>.
   Costs 2 CNOTs instead of 3."
  (let ((rs (car src-q))      (is (cdr src-q))
        (rd (car dst-zero-q)) (id (cdr dst-zero-q)))
    (gate-cx! c rs is rd id)
    (gate-cx! c rd id rs is)))

(define (lin-zero)       (cons 0 '()))
(define (lin-one)        (cons 1 '()))
(define (lin-const b)    (cons (remainder b 2) '()))
(define (lin-q reg idx)  (cons 0 (list (cons reg idx))))
(define (lin-qref qr)    (cons 0 (list qr)))

(define (qref-mem? q lst)
  (let loop ((rest lst))
    (cond
      ((null? rest) #f)
      ((qref=? q (car rest)) #t)
      (else (loop (cdr rest))))))

(define (qref-remove q lst)
  (let loop ((rest lst) (acc '()))
    (cond
      ((null? rest) (reverse acc))
      ((qref=? q (car rest)) (loop (cdr rest) acc))
      (else (loop (cdr rest) (cons (car rest) acc))))))

(define (lin-xor a b)
  "GF(2) XOR of two Lin forms, canceling duplicate qrefs."
  (let ((c (remainder (+ (car a) (car b)) 2)))
    (let loop ((rest (cdr b)) (qs (cdr a)))
      (cond
        ((null? rest) (cons c qs))
        ((qref-mem? (car rest) qs)
         (loop (cdr rest) (qref-remove (car rest) qs)))
        (else
         (loop (cdr rest) (cons (car rest) qs)))))))

(define (lin-not a)
  (cons (- 1 (car a)) (cdr a)))

(define (lin-same-qset? q1 q2)
  (and (= (length q1) (length q2))
       (let loop ((rest q1))
         (cond
           ((null? rest) #t)
           ((qref-mem? (car rest) q2) (loop (cdr rest)))
           (else #f)))))

(define (lin-find-diff q1 q2)
  "Find first element of q1 not in q2, or #f."
  (let loop ((rest q1))
    (cond
      ((null? rest) #f)
      ((not (qref-mem? (car rest) q2)) (car rest))
      (else (loop (cdr rest))))))

(define (lin-xor-into! c form tgt-reg tgt-idx)
  "tgt ^= eval(form). Pure Clifford (0 Toffoli)."
  (when (= (car form) 1)
    (gate-x! c tgt-reg tgt-idx))
  (let loop ((rest (cdr form)))
    (when (pair? rest)
      (let ((q (car rest)))
        (gate-cx! c (car q) (cdr q) tgt-reg tgt-idx))
      (loop (cdr rest)))))

(define (lin-fold-onto-pivot! c qs pivot)
  "XOR all elements of qs \\ {pivot} into pivot. Self-inverse."
  (let loop ((rest qs))
    (when (pair? rest)
      (let ((q (car rest)))
        (unless (qref=? q pivot)
          (gate-cx! c (car q) (cdr q) (car pivot) (cdr pivot))))
      (loop (cdr rest)))))

(define (lin-with-pair! c f1 f2 body-fn)
  "Temporarily fold non-empty distinct Lin forms f1, f2 onto two
   distinct pivot qubits (p1, p2), invoke (body-fn p1 p2), and unfold
   exact reverse. Zero extra ancilla qubits."
  (let* ((c1 (car f1)) (q1 (cdr f1))
         (c2 (car f2)) (q2 (cdr f2))
         (d1 (lin-find-diff q1 q2)))
    (cond
      (d1
       ;; d1 in q1 \ q2: fold q1 onto d1 first, then q2 onto (car q2).
       (let ((p1 d1) (p2 (car q2)))
         (lin-fold-onto-pivot! c q1 p1)
         (lin-fold-onto-pivot! c q2 p2)
         (when (= c1 1) (gate-x! c (car p1) (cdr p1)))
         (when (= c2 1) (gate-x! c (car p2) (cdr p2)))
         (body-fn p1 p2)
         (when (= c2 1) (gate-x! c (car p2) (cdr p2)))
         (when (= c1 1) (gate-x! c (car p1) (cdr p1)))
         (lin-fold-onto-pivot! c q2 p2)
         (lin-fold-onto-pivot! c q1 p1)))
      (else
       ;; q1 subset of q2, q1 != q2: d2 in q2 \ q1 exists.
       (let ((p1 (car q1)) (p2 (lin-find-diff q2 q1)))
         (lin-fold-onto-pivot! c q2 p2)
         (lin-fold-onto-pivot! c q1 p1)
         (when (= c1 1) (gate-x! c (car p1) (cdr p1)))
         (when (= c2 1) (gate-x! c (car p2) (cdr p2)))
         (body-fn p1 p2)
         (when (= c2 1) (gate-x! c (car p2) (cdr p2)))
         (when (= c1 1) (gate-x! c (car p1) (cdr p1)))
         (lin-fold-onto-pivot! c q1 p1)
         (lin-fold-onto-pivot! c q2 p2))))))

(define (lin-and! c f1 f2 tgt-reg tgt-idx)
  "tgt ^= eval(f1) & eval(f2). At most 1 CCX, 0 extra ancillas."
  (let ((c1 (car f1)) (q1 (cdr f1))
        (c2 (car f2)) (q2 (cdr f2)))
    (cond
      ((null? q1)
       (when (= c1 1) (lin-xor-into! c f2 tgt-reg tgt-idx)))
      ((null? q2)
       (when (= c2 1) (lin-xor-into! c f1 tgt-reg tgt-idx)))
      ((lin-same-qset? q1 q2)
       (when (= c1 c2) (lin-xor-into! c f1 tgt-reg tgt-idx)))
      (else
       (lin-with-pair!
         c f1 f2
         (lambda (p1 p2)
           (gate-ccx! c (car p1) (cdr p1) (car p2) (cdr p2)
                      tgt-reg tgt-idx)))))))

(define (lin-and-erase! c f1 f2 tgt-reg tgt-idx)
  "Erase tgt (holding eval(f1) & eval(f2)) back to |0> with 0 Toffoli
   and 0 phase leakage via HMR + 1-op gate-cz-if! (y33_clears)."
  (let ((c1 (car f1)) (q1 (cdr f1))
        (c2 (car f2)) (q2 (cdr f2)))
    (cond
      ((null? q1)
       (when (= c1 1) (lin-xor-into! c f2 tgt-reg tgt-idx)))
      ((null? q2)
       (when (= c2 1) (lin-xor-into! c f1 tgt-reg tgt-idx)))
      ((lin-same-qset? q1 q2)
       (when (= c1 c2) (lin-xor-into! c f1 tgt-reg tgt-idx)))
      (else
       (let ((m (y15-alloc-bit!)))
         (gate-hmr! c tgt-reg tgt-idx m)
         (lin-with-pair!
           c f1 f2
           (lambda (p1 p2)
             (gate-cz-if! c (car p1) (cdr p1) (car p2) (cdr p2) m))))))))

(define (lin-maj! c x y ci tgt-reg tgt-idx)
  "tgt ^= MAJ(x, y, ci) = ((x^ci) & (y^ci)) ^ ci. At most 1 CCX."
  (lin-and! c (lin-xor x ci) (lin-xor y ci) tgt-reg tgt-idx)
  (lin-xor-into! c ci tgt-reg tgt-idx))

(define (lin-maj-erase! c x y ci tgt-reg tgt-idx)
  "Erase tgt = MAJ(x, y, ci) back to |0> with 0 Toffoli, 0 phase."
  (lin-xor-into! c ci tgt-reg tgt-idx)
  (lin-and-erase! c (lin-xor x ci) (lin-xor y ci) tgt-reg tgt-idx))

;;; ── Record-Stack Wire Arena for Lin-Based Arithmetic ─────────────
;;;
;;; Allocates helper wires out of a pre-allocated ancilla pool register
;;; and records (and/maj) recipes so `y15-arena-uncompute!` erases all
;;; helpers in reverse order with 0 Toffoli via HMR + 1-op gate-cz-if!.

(define (y15-make-arena reg capacity)
  ;; #(reg capacity next-idx recs-list)
  (vector reg capacity 0 '()))

(define (y15-arena-alloc-idx! arena)
  (let ((idx (vector-ref arena 2))
        (cap (vector-ref arena 1)))
    (when (>= idx cap)
      (error "y15-arena capacity exceeded" (list (vector-ref arena 0) idx cap)))
    (vector-set! arena 2 (+ idx 1))
    idx))

(define (y15-r-and! c arena f1 f2)
  "Compute f1 & f2 on a fresh arena wire (or simplify if constant/equal)."
  (let ((c1 (car f1)) (q1 (cdr f1))
        (c2 (car f2)) (q2 (cdr f2)))
    (cond
      ((null? q1) (cond ((= c1 1) f2) (else (lin-zero))))
      ((null? q2) (cond ((= c2 1) f1) (else (lin-zero))))
      ((lin-same-qset? q1 q2) (cond ((= c1 c2) f1) (else (lin-zero))))
      (else
       (let ((reg (vector-ref arena 0))
             (idx (y15-arena-alloc-idx! arena)))
         (lin-and! c f1 f2 reg idx)
         (vector-set! arena 3
           (cons (list 'and reg idx f1 f2) (vector-ref arena 3)))
         (lin-q reg idx))))))

(define (y15-r-maj! c arena x y ci)
  "Compute MAJ(x, y, ci) = ((x^ci) & (y^ci)) ^ ci on a fresh 1-qubit
   arena wire (mirroring upstream `y15_onefold.rs::r_maj`), keeping
   every carry a 1-qubit Lin form so linear-form lengths never blow up."
  (let* ((a  (lin-xor x ci))
         (b  (lin-xor y ci))
         (c1 (car a)) (q1 (cdr a))
         (c2 (car b)) (q2 (cdr b)))
    (cond
      ((null? q1) (cond ((= c1 1) (lin-xor b ci)) (else ci)))
      ((null? q2) (cond ((= c2 1) (lin-xor a ci)) (else ci)))
      ((lin-same-qset? q1 q2) (cond ((= c1 c2) (lin-xor a ci)) (else ci)))
      (else
       (let ((reg (vector-ref arena 0))
             (idx (y15-arena-alloc-idx! arena)))
         (lin-and! c a b reg idx)
         (lin-xor-into! c ci reg idx)
         (vector-set! arena 3
           (cons (list (quote maj) reg idx a b ci) (vector-ref arena 3)))
         (lin-q reg idx))))))

(define (y15-r-copy! c arena form)
  "If `form` has > 1 qubit, materialize it onto 1 fresh arena wire
   (0 Toffoli; uncomputed via CX in reverse order) so repeated reads
   across an n-bit carry chain touch only 1 qubit per bit."
  (cond
    ((<= (length (cdr form)) 1) form)
    (else
     (let ((reg (vector-ref arena 0))
           (idx (y15-arena-alloc-idx! arena)))
       (lin-xor-into! c form reg idx)
       (vector-set! arena 3
         (cons (list (quote copy) reg idx form) (vector-ref arena 3)))
       (lin-q reg idx)))))

(define (y15-arena-pop-to! c arena mark)
  "Uncompute arena records back to `mark` (length of recs at mark) with
   0 Toffoli via HMR + 1-op gate-cz-if!."
  (let loop ()
    (let ((recs (vector-ref arena 3)))
      (when (> (length recs) mark)
        (let ((r (car recs)))
          (vector-set! arena 3 (cdr recs))
          (cond
            ((eq? (car r) (quote and))
             (lin-and-erase! c (list-ref r 3) (list-ref r 4)
                             (list-ref r 1) (list-ref r 2)))
            ((eq? (car r) (quote maj))
             (lin-xor-into! c (list-ref r 5) (list-ref r 1) (list-ref r 2))
             (lin-and-erase! c (list-ref r 3) (list-ref r 4)
                             (list-ref r 1) (list-ref r 2)))
            ((eq? (car r) (quote copy))
             (lin-xor-into! c (list-ref r 3) (list-ref r 1) (list-ref r 2)))
            (else
             (error "y15-arena-pop-to!: unknown rec" (car r)))))
        (loop)))))

(define (y15-arena-uncompute! c arena)
  "Erase all recorded arena wires back to |0> (0 Toffoli, 0 phase)."
  (y15-arena-pop-to! c arena 0))

;;; ── Small-Width Lin-Vector Arithmetic (Signed Two's Complement) ──

(define (lin-vec-bit v i signed?)
  (let ((len (vector-length v)))
    (cond
      ((< i len) (vector-ref v i))
      (signed?   (vector-ref v (- len 1)))
      (else      (lin-zero)))))

(define (y15-lin-add c arena va vb w a-signed? b-signed?)
  "Return w-bit Lin vector for (va + vb) mod 2^w."
  (let ((out (make-vector w (lin-zero))))
    (let loop ((i 0) (ci (lin-zero)))
      (when (< i w)
        (let ((ai (lin-vec-bit va i a-signed?))
              (bi (lin-vec-bit vb i b-signed?)))
          (vector-set! out i (lin-xor (lin-xor ai bi) ci))
          (if (< (+ i 1) w)
              (loop (+ i 1) (y15-r-maj! c arena ai bi ci))
              #t))))
    out))

(define (y15-lin-sub c arena va vb w a-signed? b-signed?)
  "Return w-bit Lin vector for (va - vb) mod 2^w via va + ~vb + 1."
  (let ((out (make-vector w (lin-zero))))
    (let loop ((i 0) (ci (lin-one)))
      (when (< i w)
        (let ((ai (lin-vec-bit va i a-signed?))
              (bi (lin-not (lin-vec-bit vb i b-signed?))))
          (vector-set! out i (lin-xor (lin-xor ai bi) ci))
          (if (< (+ i 1) w)
              (loop (+ i 1) (y15-r-maj! c arena ai bi ci))
              #t))))
    out))

(define (y15-lin-add-const-shift! c arena acc active-hi-box k-vec sign sh w)
  "In-place on Lin-vector `acc` (length w, sign-extended above
   active-hi): acc += sign * (k-vec << sh), where k-vec is signed
   two's complement. Exploits gaps in sparse NAF (e.g. bits 16..31
   of secp256k1 c = 2^32 + 977 cost 0 Toffoli!)."
  (let* ((kw    (vector-length k-vec))
         (ah    (car active-hi-box))
         (lo    sh)
         (hi    (let ((cand (cond
                              ((> lo ah) (+ lo kw))
                              (else (+ (cond ((> ah (+ lo kw)) ah)
                                             (else (+ lo kw)))
                                       1)))))
                  (cond ((>= cand w) (- w 1)) (else cand)))))
    (when (< lo w)
      (let loop ((i lo) (ci (cond ((= sign 1) (lin-zero)) (else (lin-one)))))
        (when (<= i hi)
          (let* ((ai  (vector-ref acc i))
                 (ki0 (lin-vec-bit k-vec (- i lo) #t))
                 (bi  (cond ((= sign 1) ki0) (else (lin-not ki0)))))
            (vector-set! acc i (lin-xor (lin-xor ai bi) ci))
            (when (< i hi)
              (loop (+ i 1) (y15-r-maj! c arena ai bi ci))))))
      ;; Sign-extend acc[hi] into acc[hi+1 .. w-1]
      (let ((sbit (vector-ref acc hi)))
        (let loop ((j (+ hi 1)))
          (when (< j w)
            (vector-set! acc j sbit)
            (loop (+ j 1)))))
      (set-car! active-hi-box hi))))

(define (y15-lin-sparse-mul-c c arena offset-vec offset-signed? k-vec c-naf w)
  "Compute w-bit signed Lin-vector for (offset + k * c) using sparse
   NAF `c-naf`. For secp256k1 c = 2^32 + 977 (5 NAF terms), uses only
   ~30 Toffoli total (and 0 Toffoli to uncompute via HMR)."
  (let* ((acc (make-vector w (lin-zero)))
         (olen (vector-length offset-vec))
         (ah-box (list (cond ((> olen 0) (- olen 1)) (else 0)))))
    (let loop ((i 0))
      (when (< i w)
        (vector-set! acc i (lin-vec-bit offset-vec i offset-signed?))
        (loop (+ i 1))))
    (let loop ((terms c-naf))
      (when (pair? terms)
        (let* ((term (car terms))
               (sign (car term))
               (sh   (cdr term)))
          (y15-lin-add-const-shift! c arena acc ah-box k-vec sign sh w)
          (loop (cdr terms)))))
    ;; Materialize top sign bit onto 1 wire so upper bits of n-bit
    ;; carry chains pay only 1 qubit per bit (0 Toffoli!).
    (when (> w 0)
      (let ((sbit (y15-r-copy! c arena (vector-ref acc (- w 1)))))
        (let ((ah (car ah-box)))
          (let loop ((j ah))
            (when (< j w)
              (vector-set! acc j sbit)
              (loop (+ j 1)))))))
    acc))

(define (y15-lin-mul-mod8 c arena x-vec mult)
  "Return 3-bit Lin-vector for (x * mult) mod 8 where mult in {1,3,5,7}."
  (let ((x0 (vector-ref x-vec 0))
        (x1 (vector-ref x-vec 1))
        (x2 (vector-ref x-vec 2)))
    (cond
      ((= mult 1)
       (vector x0 x1 x2))
      ((= mult 3)
       ;; 3x = x + 2x mod 8
       (let ((v2x (vector (lin-zero) x0 x1)))
         (y15-lin-add c arena x-vec v2x 3 #f #f)))
      ((= mult 5)
       ;; 5x = x + 4x mod 8 (0 CCX!)
       (vector x0 x1 (lin-xor x2 x0)))
      ((= mult 7)
       ;; 7x = -x = ~x + 1 mod 8
       (y15-lin-sub c arena (vector (lin-zero) (lin-zero) (lin-zero))
                    x-vec 3 #f #f))
      (else
       (error "y15-lin-mul-mod8: mult must be odd in {1,3,5,7}" mult)))))

;;; ── Fast HMR Ripple Adders & Carry Chains (0-Toffoli Backward) ───

(define (y15-add-qrefs-fast! c a-qrefs acc-qrefs carries-reg)
  "acc[0..m] += a[0..m-1] mod 2^(m+1) where (vector-length a-qrefs) = m
   and (vector-length acc-qrefs) = M >= m + 1.
   If M == m + 1: carry-out is XORed into acc[m] (caller ensures acc[m]=0
   or wants mod-2 carry XOR).
   If M > m + 1: ripples carry into acc[m..M-1] (full add mod 2^M).
   `carries-reg` has width >= M - 1, |0> in/out via HMR + 1-op cz_if.
   Toffoli cost: (M - 1) CCX (0 backward CCX, 0 phase leakage)."
  (let ((m (vector-length a-qrefs))
        (M (vector-length acc-qrefs)))
    (cond
      ((<= M 1)
       (when (= m 1)
         (let ((a0 (vector-ref a-qrefs 0))
               (b0 (vector-ref acc-qrefs 0)))
           (gate-cx! c (car a0) (cdr a0) (car b0) (cdr b0)))))
      (else
       ;; Forward carry sweep: i = 0 .. M - 2
       (let ((a0 (vector-ref a-qrefs 0))
             (b0 (vector-ref acc-qrefs 0)))
         (gate-ccx! c (car a0) (cdr a0) (car b0) (cdr b0) carries-reg 0))
       (let loop-f ((i 1))
         (when (< i (- M 1))
           (let ((bi (vector-ref acc-qrefs i)))
             (cond
               ((< i m)
                (let ((ai (vector-ref a-qrefs i)))
                  (gate-cx!  c carries-reg (- i 1) (car ai) (cdr ai))
                  (gate-cx!  c carries-reg (- i 1) (car bi) (cdr bi))
                  (gate-ccx! c (car ai) (cdr ai) (car bi) (cdr bi) carries-reg i)
                  (gate-cx!  c carries-reg (- i 1) carries-reg i)))
               (else
                ;; Above a's width: a[i] = 0, so carry[i] = bi & carry[i-1]
                (gate-ccx! c carries-reg (- i 1) (car bi) (cdr bi) carries-reg i))))
           (loop-f (+ i 1))))
       ;; Top bit M - 1
       (let ((btop (vector-ref acc-qrefs (- M 1))))
         (gate-cx! c carries-reg (- M 2) (car btop) (cdr btop))
         (when (< (- M 1) m)
           (let ((atop (vector-ref a-qrefs (- M 1))))
             (gate-cx! c (car atop) (cdr atop) (car btop) (cdr btop)))))
       ;; Backward HMR uncompute + sum write (0 Toffoli)
       (let loop-b ((i (- M 2)))
         (when (>= i 1)
           (let ((bi (vector-ref acc-qrefs i))
                 (bid (y15-alloc-bit!)))
             (cond
               ((< i m)
                (let ((ai (vector-ref a-qrefs i)))
                  (gate-cx!    c carries-reg (- i 1) carries-reg i)
                  (gate-hmr!   c carries-reg i bid)
                  (gate-cz-if! c (car ai) (cdr ai) (car bi) (cdr bi) bid)
                  (gate-cx!    c carries-reg (- i 1) (car ai) (cdr ai))
                  (gate-cx!    c (car ai) (cdr ai) (car bi) (cdr bi))))
               (else
                (gate-hmr!   c carries-reg i bid)
                (gate-cz-if! c carries-reg (- i 1) (car bi) (cdr bi) bid)
                (gate-cx!    c carries-reg (- i 1) (car bi) (cdr bi)))))
           (loop-b (- i 1))))
       ;; Step 0 backward
       (let ((a0 (vector-ref a-qrefs 0))
             (b0 (vector-ref acc-qrefs 0))
             (bid (y15-alloc-bit!)))
         (gate-hmr!   c carries-reg 0 bid)
         (gate-cz-if! c (car a0) (cdr a0) (car b0) (cdr b0) bid)
         (gate-cx!    c (car a0) (cdr a0) (car b0) (cdr b0)))))))

(define (y15-add-signed-lin-into-qrefs! c lin-vec acc-qrefs carries-reg)
  "acc[0..M-1] += sign-extend(lin-vec) mod 2^M.
   lin-vec must NOT depend on any qubit in acc-qrefs.
   `carries-reg` has width >= M - 1, |0> in/out via HMR + 1-op cz_if.
   Toffoli cost: <= M - 1 CCX (0 backward CCX, 0 phase leakage)."
  (let ((w (vector-length lin-vec))
        (M (vector-length acc-qrefs)))
    (cond
      ((= M 0) #t)
      ((= M 1)
       (let ((b0 (vector-ref acc-qrefs 0)))
         (lin-xor-into! c (vector-ref lin-vec 0) (car b0) (cdr b0))))
      (else
       ;; Forward carries: i = 0 .. M - 2
       (let ((b0 (vector-ref acc-qrefs 0))
             (a0 (lin-vec-bit lin-vec 0 #t)))
         (lin-and! c (lin-qref b0) a0 carries-reg 0))
       (let loop-f ((i 1))
         (when (< i (- M 1))
           (let ((bi (vector-ref acc-qrefs i))
                 (ai (lin-vec-bit lin-vec i #t)))
             (lin-maj! c (lin-qref bi) ai (lin-q carries-reg (- i 1))
                       carries-reg i))
           (loop-f (+ i 1))))
       ;; Top bit M - 1
       (let ((btop (vector-ref acc-qrefs (- M 1)))
             (atop (lin-vec-bit lin-vec (- M 1) #t)))
         (lin-xor-into! c atop (car btop) (cdr btop))
         (gate-cx! c carries-reg (- M 2) (car btop) (cdr btop)))
       ;; Backward HMR uncompute carries (while acc[i] still holds pre-sum!)
       ;; then write sum into acc[i].
       (let loop-b ((i (- M 2)))
         (when (>= i 1)
           (let ((bi (vector-ref acc-qrefs i))
                 (ai (lin-vec-bit lin-vec i #t)))
             (lin-maj-erase! c (lin-qref bi) ai (lin-q carries-reg (- i 1))
                             carries-reg i)
             (lin-xor-into! c ai (car bi) (cdr bi))
             (gate-cx! c carries-reg (- i 1) (car bi) (cdr bi)))
           (loop-b (- i 1))))
       (let ((b0 (vector-ref acc-qrefs 0))
             (a0 (lin-vec-bit lin-vec 0 #t)))
         (lin-and-erase! c (lin-qref b0) a0 carries-reg 0)
         (lin-xor-into! c a0 (car b0) (cdr b0)))))))

(define (y15-const-ge-p-carry! c T-reg n c-const out-reg out-idx carries-reg)
  "out ^= (T + c-const >= 2^n), i.e. (T >= p) where p = 2^n - c-const.
   T is unchanged. `carries-reg` width >= n, |0> in/out via HMR.
   Toffoli cost: <= n CCX (0 backward CCX, 0 phase leakage)."
  ;; Carry into bit i+1 of T + c-const:
  ;;   i = 0: c0 = (bit 0 of c ? T[0] : 0)
  ;;   i > 0: c_i = MAJ(T[i], bit_i(c), c_{i-1})
  (let ((c-forms (make-vector n (lin-zero))))
    ;; Bit 0
    (if (y15-bit-set? c-const 0)
        (vector-set! c-forms 0 (lin-q T-reg 0))
        (vector-set! c-forms 0 (lin-zero)))
    ;; Bits 1 .. n-1
    (let loop-f ((i 1))
      (when (< i n)
        (let ((prev (vector-ref c-forms (- i 1)))
              (ti   (lin-q T-reg i))
              (bi   (cond ((y15-bit-set? c-const i) (lin-one))
                          (else (lin-zero)))))
          (cond
            ((and (null? (cdr prev)) (= (car prev) 0))
             ;; prev = 0 -> MAJ(ti, bi, 0) = ti & bi
             (if (= (car bi) 1)
                 (vector-set! c-forms i ti)
                 (vector-set! c-forms i (lin-zero))))
            (else
             (lin-maj! c ti bi prev carries-reg i)
             (vector-set! c-forms i (lin-q carries-reg i)))))
        (loop-f (+ i 1))))
    ;; XOR top carry out into out-reg[out-idx]
    (lin-xor-into! c (vector-ref c-forms (- n 1)) out-reg out-idx)
    ;; Uncompute carries backwards via HMR (0 Toffoli)
    (let loop-b ((i (- n 1)))
      (when (>= i 1)
        (let ((ci (vector-ref c-forms i)))
          (when (and (pair? (cdr ci))
                     (eq? (caar (cdr ci)) carries-reg)
                     (= (cdar (cdr ci)) i))
            (let ((prev (vector-ref c-forms (- i 1)))
                  (ti   (lin-q T-reg i))
                  (bi   (cond ((y15-bit-set? c-const i) (lin-one))
                              (else (lin-zero)))))
              (lin-maj-erase! c ti bi prev carries-reg i))))
        (loop-b (- i 1))))))

(define (y15-cadd-const-width! c T-reg width k ctrl-reg ctrl-idx carries-reg)
  "Controlled T[0..width-1] += (ctrl ? k : 0) mod 2^width.
   `carries-reg` width >= width - 1, |0> in/out via HMR."
  (let* ((kk (modulo k (expt 2 width)))
         (kv (make-vector width (lin-zero)))
         (tv (make-vector width #f)))
    (let loop ((i 0))
      (when (< i width)
        (vector-set! tv i (qref T-reg i))
        (when (y15-bit-set? kk i)
          (vector-set! kv i (lin-q ctrl-reg ctrl-idx)))
        (loop (+ i 1))))
    (y15-add-signed-lin-into-qrefs! c kv tv carries-reg)))

(define (y15-lin-carry-out! c a-lin-vec b-lin-vec b-signed? n carries-reg)
  "Compute carry-out at bit n of (a[0..n-1] + b[0..n-1]) into
   carries-reg[0..n-1] (carries-reg[n-1] holds carry-out; returns
   vector of carry Lin forms). Caller uncomputes via
   `y15-lin-carry-out-erase!` (0 Toffoli)."
  (let ((c-forms (make-vector n (lin-zero))))
    (let ((a0 (vector-ref a-lin-vec 0))
          (b0 (lin-vec-bit b-lin-vec 0 b-signed?)))
      (cond
        ((or (and (null? (cdr a0)) (= (car a0) 0))
             (and (null? (cdr b0)) (= (car b0) 0)))
         (vector-set! c-forms 0 (lin-zero)))
        ((and (null? (cdr a0)) (= (car a0) 1))
         (vector-set! c-forms 0 b0))
        ((and (null? (cdr b0)) (= (car b0) 1))
         (vector-set! c-forms 0 a0))
        (else
         (lin-and! c a0 b0 carries-reg 0)
         (vector-set! c-forms 0 (lin-q carries-reg 0)))))
    (let loop ((i 1))
      (when (< i n)
        (let ((ai (vector-ref a-lin-vec i))
              (bi (lin-vec-bit b-lin-vec i b-signed?))
              (ci (vector-ref c-forms (- i 1))))
          (cond
            ((and (null? (cdr ai)) (= (car ai) 0)
                  (null? (cdr ci)) (= (car ci) 0))
             (vector-set! c-forms i (lin-zero)))
            ((and (null? (cdr bi)) (= (car bi) 0)
                  (null? (cdr ci)) (= (car ci) 0))
             (vector-set! c-forms i (lin-zero)))
            (else
             (lin-maj! c ai bi ci carries-reg i)
             (vector-set! c-forms i (lin-q carries-reg i)))))
        (loop (+ i 1))))
    c-forms))

(define (y15-lin-carry-out-erase! c a-lin-vec b-lin-vec b-signed? n carries-reg c-forms)
  "Erase carries produced by `y15-lin-carry-out!` in reverse order
   with 0 Toffoli via HMR + 1-op gate-cz-if!."
  (let loop ((i (- n 1)))
    (when (>= i 1)
      (let ((cf (vector-ref c-forms i)))
        (when (and (pair? (cdr cf))
                   (eq? (caar (cdr cf)) carries-reg)
                   (= (cdar (cdr cf)) i))
          (lin-maj-erase! c
                          (vector-ref a-lin-vec i)
                          (lin-vec-bit b-lin-vec i b-signed?)
                          (vector-ref c-forms (- i 1))
                          carries-reg i)))
      (loop (- i 1))))
  (let ((cf0 (vector-ref c-forms 0)))
    (when (and (pair? (cdr cf0))
               (eq? (caar (cdr cf0)) carries-reg)
               (= (cdar (cdr cf0)) 0))
      (lin-and-erase! c
                      (vector-ref a-lin-vec 0)
                      (lin-vec-bit b-lin-vec 0 b-signed?)
                      carries-reg 0))))

;;; ── 4-Operand Carry-Save Adder (CSA) + Ripple (0 Backward CCX) ───
;;;
;;; Computes U_lo[0..n-1] (as Lin forms) and top 4 bits U_pos_hi[0..3]
;;; of:
;;;   U_pos = A + B + C + D
;;; where A, B, C, D are n..n+2-bit Lin vectors.
;;; Allocates car1(n), car2(n), r(n) and erases all of them via HMR +
;;; 1-op gate-cz-if! with 0 backward Toffoli.

(define (y15-csa4-build! c arena n A-vec B-vec C-vec D-vec
                         car1-reg car2-reg r-reg)
  "Build 2-layer CSA + ripple for A + B + C + D on bits [0..n).
   Returns (list U-lo-vec c1-top c2-top r-top sum1-vec sum2-vec)."
  (let ((sum1 (make-vector n (lin-zero)))
        (sum2 (make-vector n (lin-zero)))
        (u-lo (make-vector n (lin-zero))))
    ;; Layer 1: (A[i], B[i], C[i]) -> sum1[i], car1[i] (carry into i+1)
    (let loop ((i 0))
      (when (< i n)
        (let ((ai (vector-ref A-vec i))
              (bi (vector-ref B-vec i))
              (ci (vector-ref C-vec i)))
          (vector-set! sum1 i (lin-xor (lin-xor ai bi) ci))
          (lin-maj! c ai bi ci car1-reg i))
        (loop (+ i 1))))
    ;; Layer 2: (sum1[i], car1[i-1], D[i]) -> sum2[i], car2[i] (carry into i+1)
    (let loop ((i 0))
      (when (< i n)
        (let ((s1 (vector-ref sum1 i))
              (c1 (cond ((= i 0) (lin-zero))
                        (else (lin-q car1-reg (- i 1)))))
              (di (vector-ref D-vec i)))
          (vector-set! sum2 i (lin-xor (lin-xor s1 c1) di))
          (lin-maj! c s1 c1 di car2-reg i))
        (loop (+ i 1))))
    ;; Ripple: sum2[i] + car2[i-1] -> u_lo[i], r[i] (carry into i+1)
    ;; Note car2[-1] = 0, so r[0] = 0; start at i = 1.
    (vector-set! u-lo 0 (vector-ref sum2 0))
    (let loop ((i 1))
      (when (< i n)
        (let ((s2 (vector-ref sum2 i))
              (c2 (lin-q car2-reg (- i 1)))
              (ri (cond ((= i 1) (lin-zero))
                        (else (lin-q r-reg (- i 1))))))
          (vector-set! u-lo i (lin-xor (lin-xor s2 c2) ri))
          (lin-maj! c s2 c2 ri r-reg i))
        (loop (+ i 1))))
    (list u-lo
          (lin-q car1-reg (- n 1))
          (lin-q car2-reg (- n 1))
          (lin-q r-reg    (- n 1))
          sum1
          sum2)))

(define (y15-csa4-erase! c n A-vec B-vec C-vec D-vec
                         car1-reg car2-reg r-reg sum1 sum2)
  "Erase r, car2, car1 in reverse order via HMR + 1-op cz_if (0 CCX)."
  ;; Erase r[n-1 .. 1]
  (let loop ((i (- n 1)))
    (when (>= i 1)
      (let ((s2 (vector-ref sum2 i))
            (c2 (lin-q car2-reg (- i 1)))
            (ri (cond ((= i 1) (lin-zero))
                      (else (lin-q r-reg (- i 1))))))
        (lin-maj-erase! c s2 c2 ri r-reg i))
      (loop (- i 1))))
  ;; Erase car2[n-1 .. 0]
  (let loop ((i (- n 1)))
    (when (>= i 0)
      (let ((s1 (vector-ref sum1 i))
            (c1 (cond ((= i 0) (lin-zero))
                      (else (lin-q car1-reg (- i 1)))))
            (di (vector-ref D-vec i)))
        (lin-maj-erase! c s1 c1 di car2-reg i))
      (loop (- i 1))))
  ;; Erase car1[n-1 .. 0]
  (let loop ((i (- n 1)))
    (when (>= i 0)
      (lin-maj-erase! c (vector-ref A-vec i)
                        (vector-ref B-vec i)
                        (vector-ref C-vec i)
                        car1-reg i)
      (loop (- i 1)))))

;;; ── Helper: Complement S in-place by sign qubit ──────────────────

(define (y15-cx-broadcast! c ctrl-reg ctrl-idx tgt-reg n)
  (let loop ((i 0))
    (when (< i n)
      (gate-cx! c ctrl-reg ctrl-idx tgt-reg i)
      (loop (+ i 1)))))

;;; ── 100%-Exact Forward One-Fold Tick: y15-onefold-tick-fwd! ──────

(define (y15-onefold-tick-fwd! c T-reg S-reg
                               s0-reg s0-idx
                               s1-reg s1-idx
                               s2-reg s2-idx
                               n p)
  "Exact Batched 3-Add One-Fold Modular Payload Tick (forward):
     T <- (T + (-1)^s0*S + 2*(-1)^s1*S + 4*(-1)^s2*S) * 2^(-3) mod p
   for any Solinas prime p = 2^n - c (c odd, 15*c < 2^n, n >= 8).
   T, S have width n, holding values in [0, p).
   S and (s0, s1, s2) are restored unchanged; 0 ancilla garbage, 0 phase."
  (let* ((c-const  (- (expt 2 n) p))
         (c-naf    (y15-naf c-const))
         (w-c      (y15-bit-length c-const))
         (w-delta  (+ (y15-bit-length (+ (* 15 c-const) 7)) 2))
         (p-inv-8  (modulo p 8)) ; odd x => x^(-1) == x (mod 8)
         (ls0      (lin-q s0-reg s0-idx))
         (ls1      (lin-q s1-reg s1-idx))
         (ls2      (lin-q s2-reg s2-idx))
         (nm-vec   (vector ls0 ls1 ls2))
         (nm-bar   (vector (lin-not ls0) (lin-not ls1) (lin-not ls2)))
         ;; Gensymmed ancilla names
         (E-reg    (gensym (quote y15-E)))
         (m-reg    (gensym (quote y15-m)))
         (M-reg    (gensym (quote y15-M)))
         (neg-reg  (gensym (quote y15-neg)))
         (ovf-reg  (gensym (quote y15-ovf)))
         (car-reg  (gensym (quote y15-car)))
         (ar-reg   (gensym (quote y15-arena))))

    ;; ── Stage 1: 3 Unreduced Adds (zero folds between them!) ──
    ;; X = T + S'0 + 2*S'1 + 4*S'2 = L + E * 2^n
    (alloc! c E-reg 3)
    (alloc! c car-reg (+ n 4))
    (let ((s-qrefs (make-vector n #f)))
      (let loop ((i 0))
        (when (< i n)
          (vector-set! s-qrefs i (qref S-reg i))
          (loop (+ i 1))))
      ;; Add 0: (T[0..n-1], E[0]) += S'0
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (let ((acc0 (make-vector (+ n 1) #f)))
        (let loop ((i 0))
          (when (< i n) (vector-set! acc0 i (qref T-reg i)) (loop (+ i 1))))
        (vector-set! acc0 n (qref E-reg 0))
        (y15-add-qrefs-fast! c s-qrefs acc0 car-reg))
      ;; Add 1: (T[1..n-1], E[0], E[1]) += S'1
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      (let ((acc1 (make-vector (+ n 1) #f)))
        (let loop ((i 0))
          (when (< i (- n 1))
            (vector-set! acc1 i (qref T-reg (+ i 1)))
            (loop (+ i 1))))
        (vector-set! acc1 (- n 1) (qref E-reg 0))
        (vector-set! acc1 n       (qref E-reg 1))
        (y15-add-qrefs-fast! c s-qrefs acc1 car-reg))
      ;; Add 2: (T[2..n-1], E[0], E[1], E[2]) += S'2
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
      (let ((acc2 (make-vector (+ n 1) #f)))
        (let loop ((i 0))
          (when (< i (- n 2))
            (vector-set! acc2 i (qref T-reg (+ i 2)))
            (loop (+ i 1))))
        (vector-set! acc2 (- n 2) (qref E-reg 0))
        (vector-set! acc2 (- n 1) (qref E-reg 1))
        (vector-set! acc2 n       (qref E-reg 2))
        (y15-add-qrefs-fast! c s-qrefs acc2 car-reg))
      ;; Restore S
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n))

    ;; ── Stage 2: Extract 3-bit low quotient m & compute sparse Delta ──
    (alloc! c m-reg 3)
    (alloc! c M-reg 3)
    (alloc! c neg-reg 1)
    (let ((ar-cap (+ (* 12 (length c-naf)) 64)))
      (alloc! c ar-reg ar-cap)
      (let* ((arena   (y15-make-arena ar-reg ar-cap))
             (E-vec   (vector (lin-q E-reg 0) (lin-q E-reg 1) (lin-q E-reg 2)))
             (L3-vec  (vector (lin-q T-reg 0) (lin-q T-reg 1) (lin-q T-reg 2)))
             ;; m = (E - N_m - (L[0..2] + N_m) * p_inv_8) mod 8
             (L-plus-nm (y15-lin-add c arena L3-vec nm-vec 3 #f #f))
             (scaled    (y15-lin-mul-mod8 c arena L-plus-nm p-inv-8))
             (E-sub-nm3 (y15-lin-sub c arena E-vec nm-vec 3 #f #f))
             (m-lin     (y15-lin-sub c arena E-sub-nm3 scaled 3 #f #f)))
        ;; Materialize m into m-reg[0..2] and copy to M-reg[0..2]
        (let loop ((i 0))
          (when (< i 3)
            (lin-xor-into! c (vector-ref m-lin i) m-reg i)
            (gate-cx! c m-reg i M-reg i)
            (loop (+ i 1))))
        ;; Erase temporary m-computation wires before overwriting T!
        (y15-arena-uncompute! c arena)
        (vector-set! arena 2 0)
        ;; Now compute 5-bit signed k = E - N_m - m-reg (read-only during fold!)
        ;; and sparse Delta = N_m + k * c.
        (let* ((m-vec   (vector (lin-q m-reg 0) (lin-q m-reg 1) (lin-q m-reg 2)))
               (E-m-nm  (y15-lin-sub c arena E-vec nm-vec 5 #f #f))
               (k-vec   (y15-lin-sub c arena E-m-nm m-vec 5 #t #f))
               (delta   (y15-lin-sparse-mul-c c arena nm-vec #f k-vec c-naf w-delta))
               ;; Stage 3: Single Solinas fold into (T[0..n-1], M[0..2], neg)
               (acc-f   (make-vector (+ n 4) #f)))
          (let loop ((i 0))
            (when (< i n) (vector-set! acc-f i (qref T-reg i)) (loop (+ i 1))))
          (vector-set! acc-f n       (qref M-reg 0))
          (vector-set! acc-f (+ n 1) (qref M-reg 1))
          (vector-set! acc-f (+ n 2) (qref M-reg 2))
          (vector-set! acc-f (+ n 3) (qref neg-reg 0))
          (y15-add-signed-lin-into-qrefs! c delta acc-f car-reg)
          ;; Uncompute Delta and k (0 Toffoli)
          (y15-arena-uncompute! c arena)))
      (free! c ar-reg))

    ;; ── Stage 3b: Shift Right by 3 (T[0..2] == 000!) & Free M ──
    ;; Move T[3..n-1] -> T[0..n-4], leaving T[n-3..n-1] == 000.
    (let loop ((i 0))
      (when (< i (- n 3))
        (y15-move-to-zero! c (qref T-reg (+ i 3)) (qref T-reg i))
        (loop (+ i 1))))
    ;; Move M[0..2] -> T[n-3..n-1], leaving M[0..2] == 000!
    (let loop ((j 0))
      (when (< j 3)
        (y15-move-to-zero! c (qref M-reg j) (qref T-reg (+ (- n 3) j)))
        (loop (+ j 1))))
    (free! c M-reg)

    ;; ── Stage 3c: Exact Canonical Reduction of (T, neg) to [0, p) ──
    ;; T_raw in (-c, p + c):
    ;;   When neg=1, T = 2^n + T_raw in (p, 2^n), so (T >= p) is ALWAYS 1.
    ;;   When neg=0, ovf = (T >= p).
    ;;   Hence ovf = (T >= p) XOR neg (0 extra ancillas, 0 extra CCX!).
    ;;   if ovf: T[0..w_c) += c mod 2^w_c, and flip T[w_c..n-1] (0 CCX above w_c!)
    ;;   if neg: T[0..w_c] -= c mod 2^(w_c+1) (0 CCX above w_c!)
    (alloc! c ovf-reg 1)
    (y15-const-ge-p-carry! c T-reg n c-const ovf-reg 0 car-reg)
    (gate-cx! c neg-reg 0 ovf-reg 0)
    ;; Apply ovf (+c on low w_c bits, CX flip on high bits [w_c..n-1])
    (y15-cadd-const-width! c T-reg w-c c-const ovf-reg 0 car-reg)
    (let loop ((j w-c))
      (when (< j n)
        (gate-cx! c ovf-reg 0 T-reg j)
        (loop (+ j 1))))
    ;; Apply neg (-c on low w_c+1 bits; borrow never propagates past w_c!)
    (let ((neg-c-mod (modulo (- c-const) (expt 2 (+ w-c 1)))))
      (y15-cadd-const-width! c T-reg (+ w-c 1) neg-c-mod neg-reg 0 car-reg))
    (free! c car-reg)

    ;; ── Stage 4: Exact Uncomputation of (E[0..2], m-reg[0..2], neg, ovf) ──
    ;; Uses U_pos = (8*T' + N_m_bar) + S~0 + 2*S~1 + 4*S~2 via 2-layer CSA
    ;; + ripple + sparse q_adj + sparse c_top, all erased via HMR (0 bwd CCX).
    (let* ((car1-reg (gensym (quote y15-c1)))
           (car2-reg (gensym (quote y15-c2)))
           (r-reg    (gensym (quote y15-r)))
           (qcar-reg (gensym (quote y15-qc)))
           (tcar-reg (gensym (quote y15-tc)))
           (ar4-reg  (gensym (quote y15-ar4)))
           (ar4-cap  (+ (* 16 (length c-naf)) 72)))
      (alloc! c car1-reg n)
      (alloc! c car2-reg n)
      (alloc! c r-reg    n)
      (alloc! c qcar-reg n)
      (alloc! c tcar-reg n)
      (alloc! c ar4-reg  ar4-cap)
      (let* ((arena (y15-make-arena ar4-reg ar4-cap))
             ;; Build operand Lin vectors A, B, C, D of length n
             (A-vec (make-vector n (lin-zero)))
             (B-vec (make-vector n (lin-zero)))
             (C-vec (make-vector n (lin-zero)))
             (D-vec (make-vector n (lin-zero)))
             (ns0   (lin-not ls0))
             (ns1   (lin-not ls1))
             (ns2   (lin-not ls2)))
        (vector-set! A-vec 0 ns0)
        (vector-set! A-vec 1 ns1)
        (vector-set! A-vec 2 ns2)
        (let loop ((i 3))
          (when (< i n)
            (vector-set! A-vec i (lin-q T-reg (- i 3)))
            (loop (+ i 1))))
        (let loop ((i 0))
          (when (< i n)
            (vector-set! B-vec i (lin-xor (lin-q S-reg i) ns0))
            (when (>= i 1)
              (vector-set! C-vec i (lin-xor (lin-q S-reg (- i 1)) ns1)))
            (when (>= i 2)
              (vector-set! D-vec i (lin-xor (lin-q S-reg (- i 2)) ns2)))
            (loop (+ i 1))))
        ;; 2-layer CSA + ripple
        (let* ((csa   (y15-csa4-build! c arena n A-vec B-vec C-vec D-vec
                                       car1-reg car2-reg r-reg))
               (u-lo  (list-ref csa 0))
               (c1top (list-ref csa 1))
               (c2top (list-ref csa 2))
               (rtop  (list-ref csa 3))
               (sum1  (list-ref csa 4))
               (sum2  (list-ref csa 5))
               ;; Top 4 bits of U_pos: H_8 + C[n] + (D[n] + 2*D[n+1]) + c1top + c2top + rtop
               (H8-vec (vector (lin-q T-reg (- n 3))
                               (lin-q T-reg (- n 2))
                               (lin-q T-reg (- n 1))))
               (Cn-bit (lin-xor (lin-q S-reg (- n 1)) ns1))
               (Dn-vec (vector (lin-xor (lin-q S-reg (- n 2)) ns2)
                               (lin-xor (lin-q S-reg (- n 1)) ns2)))
               ;; Sum c1top + c2top + rtop into 2-bit vec
               (ct-s   (lin-xor (lin-xor c1top c2top) rtop))
               (ct-c   (y15-r-maj! c arena c1top c2top rtop))
               (ct-vec (vector ct-s ct-c))
               (h-p1   (y15-lin-add c arena H8-vec Dn-vec 4 #f #f))
               (h-p2   (y15-lin-add c arena h-p1 ct-vec 4 #f #f))
               (u-phi  (y15-lin-add c arena h-p2 (vector Cn-bit) 4 #f #f))
               ;; Signed 5-bit U_hi = U_pos_hi - N_m_bar in [-7, +14]
               (u-hi   (y15-lin-sub c arena u-phi nm-bar 5 #f #f))
               (u-neg  (vector-ref u-hi 4))
               ;; mult = U_hi + (1 - u_neg) in [-7, +15] (5 signed bits)
               (mult   (y15-lin-add c arena u-hi (vector (lin-not u-neg)) 5 #t #f))
               (mc-vec (y15-lin-sparse-mul-c c arena (vector (lin-zero)) #f
                                             mult c-naf w-delta))
               (mark-q (length (vector-ref arena 3)))
               ;; Carry-out of U_lo + mult * c at bit n
               (qc-f   (y15-lin-carry-out! c u-lo mc-vec #t n qcar-reg))
               (cq     (vector-ref qc-f (- n 1)))
               ;; q_inc = (!u_neg) & cq, q_dec = u_neg & (!cq)
               (q-inc  (y15-r-and! c arena (lin-not u-neg) cq))
               (q-dec  (y15-r-and! c arena u-neg (lin-not cq)))
               (q-tmp  (y15-lin-add c arena u-hi (vector q-inc) 5 #t #f))
               (q-vec  (y15-lin-sub c arena q-tmp (vector q-dec) 5 #t #f))
               ;; Compute c_top = floor((L_8 + q*c - N_m) / 2^n) in {-1, 0, +1}
               (neg-nm (y15-lin-sub c arena (vector (lin-zero)) nm-vec 4 #f #f))
               (d-top  (y15-lin-sparse-mul-c c arena neg-nm #t q-vec c-naf w-delta))
               (mark-t (length (vector-ref arena 3)))
               (L8-vec (make-vector n (lin-zero))))
          (let loop ((i 3))
            (when (< i n)
              (vector-set! L8-vec i (lin-q T-reg (- i 3)))
              (loop (+ i 1))))
          (let* ((tc-f     (y15-lin-carry-out! c L8-vec d-top #t n tcar-reg))
                 (ct-out   (vector-ref tc-f (- n 1)))
                 (s-top    (vector-ref d-top (- w-delta 1)))
                 (ct-pos   (y15-r-and! c arena (lin-not s-top) ct-out))
                 (ct-neg   (y15-r-and! c arena s-top (lin-not ct-out)))
                 ;; H_8 == 7 and H_8 == 0
                 (h8-01    (y15-r-and! c arena (vector-ref H8-vec 0) (vector-ref H8-vec 1)))
                 (h8-is7   (y15-r-and! c arena h8-01 (vector-ref H8-vec 2)))
                 (nh8-01   (y15-r-and! c arena (lin-not (vector-ref H8-vec 0))
                                               (lin-not (vector-ref H8-vec 1))))
                 (h8-is0   (y15-r-and! c arena nh8-01 (lin-not (vector-ref H8-vec 2))))
                 ;; m_expected = (H_8 + ct_pos - ct_neg) mod 8
                 (m-t1     (y15-lin-add c arena H8-vec (vector ct-pos) 3 #f #f))
                 (m-exp    (y15-lin-sub c arena m-t1   (vector ct-neg) 3 #f #f))
                 ;; E_expected = (N_m - q + m_exp) mod 8
                 (e-t1     (y15-lin-sub c arena nm-vec q-vec 3 #f #t))
                 (e-exp    (y15-lin-add c arena e-t1   m-exp 3 #f #f)))
            ;; Clear neg, ovf, m-reg[0..2], E[0..2]!
            (lin-and! c h8-is7 ct-pos neg-reg 0)
            (lin-and! c h8-is0 ct-neg ovf-reg 0)
            (let loop ((i 0))
              (when (< i 3)
                (lin-xor-into! c (vector-ref m-exp i) m-reg i)
                (lin-xor-into! c (vector-ref e-exp i) E-reg i)
                (loop (+ i 1))))
            ;; Uncompute ALL Stage 4 carries & arena wires in exact LIFO
            ;; order (0 backward CCX, exact phase = 0x0!).
            (y15-arena-pop-to! c arena mark-t)
            (y15-lin-carry-out-erase! c L8-vec d-top #t n tcar-reg tc-f)
            (y15-arena-pop-to! c arena mark-q)
            (y15-lin-carry-out-erase! c u-lo mc-vec #t n qcar-reg qc-f)
            (y15-arena-pop-to! c arena 0)
            (y15-csa4-erase! c n A-vec B-vec C-vec D-vec
                             car1-reg car2-reg r-reg sum1 sum2))))
      (free! c ar4-reg)
      (free! c tcar-reg)
      (free! c qcar-reg)
      (free! c r-reg)
      (free! c car2-reg)
      (free! c car1-reg))
    (free! c ovf-reg)
    (free! c neg-reg)
    (free! c m-reg)
    (free! c E-reg)))

;;; ── 100%-Exact Reverse One-Fold Tick: y15-onefold-tick-rev! ──────

(define (y15-onefold-tick-rev! c T-reg S-reg
                               s0-reg s0-idx
                               s1-reg s1-idx
                               s2-reg s2-idx
                               n p)
  "Exact Inverse Batched 3-Add One-Fold Modular Payload Tick (reverse):
     T <- (8*T' - (-1)^s0*S - 2*(-1)^s1*S - 4*(-1)^s2*S) mod p
   Exact inverse of `y15-onefold-tick-fwd!`: fwd o rev == identity.
   S and (s0, s1, s2) unchanged; 0 ancilla garbage, 0 phase."
  (let* ((c-const  (- (expt 2 n) p))
         (c-naf    (y15-naf c-const))
         (w-u      (let ((wu (y15-bit-length (* 15 c-const))))
                     (cond ((> wu n) n) (else wu))))
         (w-delta  (+ (y15-bit-length (+ (* 15 c-const) 7)) 2))
         (p-inv-8  (modulo p 8))
         (ls0      (lin-q s0-reg s0-idx))
         (ls1      (lin-q s1-reg s1-idx))
         (ls2      (lin-q s2-reg s2-idx))
         (E-reg    (gensym (quote y15r-E)))
         (hi-reg   (gensym (quote y15r-hi)))
         (ovf-reg  (gensym (quote y15r-ovf)))
         (car-reg  (gensym (quote y15r-car)))
         (ar-reg   (gensym (quote y15r-ar))))

    ;; ── Step 1: Flip the 3 sign letters (s_i -> 1 - s_i) ──
    (gate-x! c s0-reg s0-idx)
    (gate-x! c s1-reg s1-idx)
    (gate-x! c s2-reg s2-idx)

    ;; ── Step 2: Shift T' up by 3 into (T[0..n-1], E[0..3]) ──
    (alloc! c E-reg 4)
    (alloc! c car-reg (+ n 4))
    (let loop ((j 0))
      (when (< j 3)
        (y15-move-to-zero! c (qref T-reg (+ (- n 3) j)) (qref E-reg j))
        (loop (+ j 1))))
    (let loop ((i (- n 4)))
      (when (>= i 0)
        (y15-move-to-zero! c (qref T-reg i) (qref T-reg (+ i 3)))
        (loop (- i 1))))

    ;; ── Step 3: 3 Unreduced Adds (X_rev = 8*T' + S~0 + 2*S~1 + 4*S~2) ──
    (let ((s-qrefs (make-vector n #f)))
      (let loop ((i 0))
        (when (< i n)
          (vector-set! s-qrefs i (qref S-reg i))
          (loop (+ i 1))))
      ;; Add 0 into (T[0..n-1], E[0..3]) (length n+4)
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (let ((acc0 (make-vector (+ n 4) #f)))
        (let loop ((i 0))
          (when (< i n) (vector-set! acc0 i (qref T-reg i)) (loop (+ i 1))))
        (let loop ((j 0))
          (when (< j 4) (vector-set! acc0 (+ n j) (qref E-reg j)) (loop (+ j 1))))
        (y15-add-qrefs-fast! c s-qrefs acc0 car-reg))
      ;; Add 1 into (T[1..n-1], E[0..3]) (length n+3)
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      (let ((acc1 (make-vector (+ n 3) #f)))
        (let loop ((i 0))
          (when (< i (- n 1))
            (vector-set! acc1 i (qref T-reg (+ i 1)))
            (loop (+ i 1))))
        (let loop ((j 0))
          (when (< j 4) (vector-set! acc1 (+ (- n 1) j) (qref E-reg j)) (loop (+ j 1))))
        (y15-add-qrefs-fast! c s-qrefs acc1 car-reg))
      ;; Add 2 into (T[2..n-1], E[0..3]) (length n+2)
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
      (let ((acc2 (make-vector (+ n 2) #f)))
        (let loop ((i 0))
          (when (< i (- n 2))
            (vector-set! acc2 i (qref T-reg (+ i 2)))
            (loop (+ i 1))))
        (let loop ((j 0))
          (when (< j 4) (vector-set! acc2 (+ (- n 2) j) (qref E-reg j)) (loop (+ j 1))))
        (y15-add-qrefs-fast! c s-qrefs acc2 car-reg))
      ;; Restore S
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n))

    ;; ── Step 4: Single Sparse Solinas Fold ──
    ;; T_rev_raw = L_rev + N_m_bar + (E_rev - N_m_bar) * c in (-7c, 2^n + 14c)
    ;; Note: sign qubits currently hold s_bar, so (ls0, ls1, ls2) IS N_m_bar!
    (alloc! c hi-reg 2) ; hi[1] = neg_rev, hi[0] = (neg_rev | T_rev_raw >= 2^n)
    (let ((ar-cap (+ (* 12 (length c-naf)) 64)))
      (alloc! c ar-reg ar-cap)
      (let* ((arena   (y15-make-arena ar-reg ar-cap))
             (E-vec   (vector (lin-q E-reg 0) (lin-q E-reg 1)
                              (lin-q E-reg 2) (lin-q E-reg 3)))
             (nmb-vec (vector ls0 ls1 ls2))
             (k-rev   (y15-lin-sub c arena E-vec nmb-vec 5 #f #f))
             (delta   (y15-lin-sparse-mul-c c arena nmb-vec #f k-rev c-naf w-delta))
             (acc-f   (make-vector (+ n 2) #f)))
        (let loop ((i 0))
          (when (< i n) (vector-set! acc-f i (qref T-reg i)) (loop (+ i 1))))
        (vector-set! acc-f n       (qref hi-reg 0))
        (vector-set! acc-f (+ n 1) (qref hi-reg 1))
        (y15-add-signed-lin-into-qrefs! c delta acc-f car-reg)
        (y15-arena-uncompute! c arena))
      (free! c ar-reg))

    ;; ── Step 5: Exact Canonical Reduction to [0, p) ──
    ;; hi[1] == neg_rev; hi[0] == 1 iff (neg_rev=1 or T_rev_raw >= 2^n).
    ;; Clear neg_rev out of hi[0] first so hi[0] = [T_rev_raw >= 2^n]!
    (gate-cx! c hi-reg 1 hi-reg 0)
    ;; Now hi[1] = neg_rev, hi[0] = ge_2n (mutually exclusive!).
    ;; ovf_rev = hi[0] | ((!hi[1]) & (!hi[0]) & (T >= p))
    (alloc! c ovf-reg 1)
    (let ((gep-reg (gensym (quote y15r-gep)))
          (nneg-nhi (gensym (quote y15r-nn))))
      (alloc! c gep-reg 1)
      (alloc! c nneg-nhi 1)
      (y15-const-ge-p-carry! c T-reg n c-const gep-reg 0 car-reg)
      ;; nneg-nhi = (!hi[1]) & (!hi[0])
      (gate-x!   c hi-reg 0)
      (gate-x!   c hi-reg 1)
      (gate-ccx! c hi-reg 0 hi-reg 1 nneg-nhi 0)
      (gate-x!   c hi-reg 1)
      (gate-x!   c hi-reg 0)
      ;; ovf = hi[0] XOR (nneg-nhi & gep) (disjoint!)
      (gate-cx!  c hi-reg 0 ovf-reg 0)
      (gate-ccx! c nneg-nhi 0 gep-reg 0 ovf-reg 0)
      ;; Uncompute nneg-nhi via HMR + cz_if (0 CCX!)
      (let ((bid (y15-alloc-bit!)))
        (gate-hmr!   c nneg-nhi 0 bid)
        (gate-x!     c hi-reg 0)
        (gate-x!     c hi-reg 1)
        (gate-cz-if! c hi-reg 0 hi-reg 1 bid)
        (gate-x!     c hi-reg 1)
        (gate-x!     c hi-reg 0))
      ;; Uncompute gep: T has not changed yet, so re-run carry-only OR
      ;; wait: gep is (T >= p). Re-running carry-only takes n CCX;
      ;; actually, let's check if gep can be uncomputed for 0 CCX:
      ;; When hi[1]=1 (neg_rev): T in (2^n - 7c, 2^n), NOT guaranteed >= p!
      ;; So re-running y15-const-ge-p-carry! uncomputes gep cleanly.
      (y15-const-ge-p-carry! c T-reg n c-const gep-reg 0 car-reg)
      (free! c nneg-nhi)
      (free! c gep-reg))
    ;; Apply +c if ovf_rev=1, -c if neg_rev=1 (mutually exclusive!)
    (y15-cadd-const-width! c T-reg n c-const ovf-reg 0 car-reg)
    (let ((neg-c-n (modulo (- c-const) (expt 2 n))))
      (y15-cadd-const-width! c T-reg n neg-c-n hi-reg 1 car-reg))
    ;; Uncompute hi[0] = ovf_rev & (T_final >= c) using only w-u bits!
    ;; Proof: when ovf_rev=1, T_final < 15*c < 2^w_u, so T_final >= c
    ;; iff (T_final[0..w_u-1] + (2^w_u - c) >= 2^w_u).
    (let* ((gec-reg (gensym (quote y15r-gec)))
           (comp-c  (- (expt 2 w-u) c-const)))
      (alloc! c gec-reg 1)
      (y15-const-ge-p-carry! c T-reg w-u comp-c gec-reg 0 car-reg)
      (gate-ccx! c ovf-reg 0 gec-reg 0 hi-reg 0)
      (y15-const-ge-p-carry! c T-reg w-u comp-c gec-reg 0 car-reg)
      (free! c gec-reg))
    (free! c car-reg)

    ;; ── Step 6: Restore the 3 sign letters to original (s0, s1, s2) ──
    (gate-x! c s0-reg s0-idx)
    (gate-x! c s1-reg s1-idx)
    (gate-x! c s2-reg s2-idx)

    ;; ── Step 7: Exact Uncomputation of (E_rev[0..3], hi[1]=neg_rev, ovf_rev) ──
    ;; From canonical T, S, (s0, s1, s2):
    ;;   X_fwd = T + S'0 + 2*S'1 + 4*S'2 = L_fwd + E_fwd * 2^n
    ;;   m_fwd = (E_fwd - N_m - (L_fwd[0..2] + N_m) * p_inv_8) mod 8
    ;;   neg_fwd / ovf_fwd from single carry chain on L_fwd + Delta_fwd + (m_fwd==7 ? 8c : 0)
    ;;   q_rev = m_fwd - E_fwd + N_m - 8*(ovf_fwd - neg_fwd)
    ;;   c_rev = floor((T - q_rev*c - N_m_bar) / 2^n) in {-1, 0, +1}
    ;;   E_rev = (q_rev + N_m_bar + c_rev) mod 16
    ;;   neg_rev = [c_rev == +1], ovf_rev = [c_rev == -1].
    (let* ((car1-reg (gensym (quote y15r-c1)))
           (car2-reg (gensym (quote y15r-c2)))
           (r-reg    (gensym (quote y15r-r)))
           (zcar-reg (gensym (quote y15r-zc)))
           (tcar-reg (gensym (quote y15r-tc)))
           (ar4-reg  (gensym (quote y15r-ar4)))
           (ar4-cap  (+ (* 16 (length c-naf)) 96)))
      (alloc! c car1-reg n)
      (alloc! c car2-reg n)
      (alloc! c r-reg    n)
      (alloc! c zcar-reg n)
      (alloc! c tcar-reg n)
      (alloc! c ar4-reg  ar4-cap)
      (let* ((arena  (y15-make-arena ar4-reg ar4-cap))
             (nm-vec (vector ls0 ls1 ls2))
             (nm-bar (vector (lin-not ls0) (lin-not ls1) (lin-not ls2)))
             (A-vec  (make-vector n (lin-zero)))
             (B-vec  (make-vector n (lin-zero)))
             (C-vec  (make-vector n (lin-zero)))
             (D-vec  (make-vector n (lin-zero))))
        (let loop ((i 0))
          (when (< i n)
            (vector-set! A-vec i (lin-q T-reg i))
            (vector-set! B-vec i (lin-xor (lin-q S-reg i) ls0))
            (when (>= i 1)
              (vector-set! C-vec i (lin-xor (lin-q S-reg (- i 1)) ls1)))
            (when (>= i 2)
              (vector-set! D-vec i (lin-xor (lin-q S-reg (- i 2)) ls2)))
            (loop (+ i 1))))
        (let* ((csa   (y15-csa4-build! c arena n A-vec B-vec C-vec D-vec
                                       car1-reg car2-reg r-reg))
               (L-fwd (list-ref csa 0))
               (c1top (list-ref csa 1))
               (c2top (list-ref csa 2))
               (rtop  (list-ref csa 3))
               (sum1  (list-ref csa 4))
               (sum2  (list-ref csa 5))
               ;; E_fwd (3 bits) = C[n] + (D[n] + 2*D[n+1]) + c1top + c2top + rtop
               (Cn-bit (lin-xor (lin-q S-reg (- n 1)) ls1))
               (Dn-vec (vector (lin-xor (lin-q S-reg (- n 2)) ls2)
                               (lin-xor (lin-q S-reg (- n 1)) ls2)))
               (ct-s   (lin-xor (lin-xor c1top c2top) rtop))
               (ct-c   (y15-r-maj! c arena c1top c2top rtop))
               (e-p1   (y15-lin-add c arena Dn-vec (vector ct-s ct-c) 3 #f #f))
               (E-fwd  (y15-lin-add c arena e-p1 (vector Cn-bit) 3 #f #f))
               ;; m_fwd = (E_fwd - N_m - (L_fwd[0..2] + N_m) * p_inv_8) mod 8
               (L3     (vector (vector-ref L-fwd 0) (vector-ref L-fwd 1) (vector-ref L-fwd 2)))
               (Lp-nm  (y15-lin-add c arena L3 nm-vec 3 #f #f))
               (sc     (y15-lin-mul-mod8 c arena Lp-nm p-inv-8))
               (Em-nm3 (y15-lin-sub c arena E-fwd nm-vec 3 #f #f))
               (m-fwd  (y15-lin-sub c arena Em-nm3 sc 3 #f #f))
               ;; m_is0 = (m_fwd == 0), m_is7 = (m_fwd == 7)
               (nm01   (y15-r-and! c arena (lin-not (vector-ref m-fwd 0))
                                           (lin-not (vector-ref m-fwd 1))))
               (m-is0  (y15-r-and! c arena nm01 (lin-not (vector-ref m-fwd 2))))
               (m01    (y15-r-and! c arena (vector-ref m-fwd 0)
                                           (vector-ref m-fwd 1)))
               (m-is7  (y15-r-and! c arena m01 (vector-ref m-fwd 2)))
               ;; k_z = (E_fwd - N_m - m_fwd) + (8 if m_is7 else 0) in [-14, +15]
               (Em-nm5 (y15-lin-sub c arena E-fwd nm-vec 5 #f #f))
               (kf5    (y15-lin-sub c arena Em-nm5 m-fwd 5 #t #f))
               (kz5    (y15-lin-add c arena kf5 (vector (lin-zero) (lin-zero)
                                                        (lin-zero) m-is7) 5 #t #f))
               (dz-vec (y15-lin-sparse-mul-c c arena nm-vec #f kz5 c-naf w-delta))
               (mark-z (length (vector-ref arena 3)))
               (zc-f   (y15-lin-carry-out! c L-fwd dz-vec #t n zcar-reg))
               (cz-out (vector-ref zc-f (- n 1)))
               (sz-top (vector-ref dz-vec (- w-delta 1)))
               ;; neg_fwd = m_is0 & sz_top & (!cz_out)
               ;; ovf_fwd = m_is7 & (!sz_top) & cz_out
               (nf-a   (y15-r-and! c arena m-is0 sz-top))
               (neg-fw (y15-r-and! c arena nf-a (lin-not cz-out)))
               (of-a   (y15-r-and! c arena m-is7 (lin-not sz-top)))
               (ovf-fw (y15-r-and! c arena of-a cz-out))
               ;; q_rev = m_fwd - E_fwd + N_m - 8*ovf_fw + 8*neg_fw (5 signed bits)
               (q-t1   (y15-lin-sub c arena m-fwd E-fwd 5 #f #f))
               (q-t2   (y15-lin-add c arena q-t1 nm-vec 5 #t #f))
               (q-t3   (y15-lin-add c arena q-t2 (vector (lin-zero) (lin-zero)
                                                         (lin-zero) neg-fw) 5 #t #f))
               (q-rev  (y15-lin-sub c arena q-t3 (vector (lin-zero) (lin-zero)
                                                         (lin-zero) ovf-fw) 5 #t #f))
               ;; c_rev = floor((T - q_rev*c - N_m_bar) / 2^n) in {-1, 0, +1}
               ;; Note: -(q_rev*c + N_m_bar) = (-N_m_bar) + (-q_rev)*c
               (neg-q  (y15-lin-sub c arena (vector (lin-zero)) q-rev 5 #f #t))
               (neg-nb (y15-lin-sub c arena (vector (lin-zero)) nm-bar 4 #f #f))
               (dr-vec (y15-lin-sparse-mul-c c arena neg-nb #t neg-q c-naf w-delta))
               (mark-t (length (vector-ref arena 3)))
               (tc-f   (y15-lin-carry-out! c A-vec dr-vec #t n tcar-reg))
               (cr-out (vector-ref tc-f (- n 1)))
               (sr-top (vector-ref dr-vec (- w-delta 1)))
               ;; cr_pos = (!sr_top) & cr_out  (== neg_rev!)
               ;; cr_neg = sr_top & (!cr_out)  (== ovf_rev!)
               (cr-pos (y15-r-and! c arena (lin-not sr-top) cr-out))
               (cr-neg (y15-r-and! c arena sr-top (lin-not cr-out)))
               ;; E_rev_expected = (q_rev + N_m_bar + cr_pos - cr_neg) mod 16
               (er-t1  (y15-lin-add c arena q-rev nm-bar 4 #t #f))
               (er-t2  (y15-lin-add c arena er-t1 (vector cr-pos) 4 #f #f))
               (er-exp (y15-lin-sub c arena er-t2 (vector cr-neg) 4 #f #f)))
          ;; Clear hi[1] (neg_rev), ovf_rev, E_rev[0..3]!
          (lin-xor-into! c cr-pos hi-reg 1)
          (lin-xor-into! c cr-neg ovf-reg 0)
          (let loop ((i 0))
            (when (< i 4)
              (lin-xor-into! c (vector-ref er-exp i) E-reg i)
              (loop (+ i 1))))
          ;; Uncompute ALL Stage 7 carries & arena wires in exact LIFO
          ;; order (0 backward CCX, exact phase = 0x0!).
          (y15-arena-pop-to! c arena mark-t)
          (y15-lin-carry-out-erase! c A-vec dr-vec #t n tcar-reg tc-f)
          (y15-arena-pop-to! c arena mark-z)
          (y15-lin-carry-out-erase! c L-fwd dz-vec #t n zcar-reg zc-f)
          (y15-arena-pop-to! c arena 0)
          (y15-csa4-erase! c n A-vec B-vec C-vec D-vec
                           car1-reg car2-reg r-reg sum1 sum2)))
      (free! c ar4-reg)
      (free! c tcar-reg)
      (free! c zcar-reg)
      (free! c r-reg)
      (free! c car2-reg)
      (free! c car1-reg))
    (free! c ovf-reg)
    (free! c hi-reg)
    (free! c E-reg)))

;;; ── Upstream Nov 2026 Windowed y15 One-Fold (y15_onefold.rs Port) ──
;;;
;;; Direct port of upstream `y15_onefold.rs` (`fold_fwd` + `esh_out` +
;;; held top carries + 20-bit top-window compare + cyclic rotation by 3)
;;; for 256-bit secp256k1 (p = 2^256 - (2^32 + 977), c - 1 = 2^32 + 976,
;;; MW = 56 fold window, cmp_win = 20).
;;;
;;; Key upstream insight:
;;;   1. 3 unreduced adds on n-bit T (3n = 768 CCX), keeping top carries
;;;      g0, h1, h2 live and computing E = (e0, e1, e2) in 3 top FAs.
;;;   2. ONE single 56-bit Solinas fold on bits [0..MW):
;;;        W = low(X) + E + (E - N_m - m) * (c - 1)
;;;      with m = (L + E) mod 8 and sparse NAF of (c - 1) = 2^4 - 2^6 + 2^10 + 2^32!
;;;      Cost: ~85 CCX!
;;;   3. Erase E = (e0, e1, e2) via `esh_out` (0 CCX via HMR + cz_if),
;;;      then erase the 3 held carries (h2, h1, g0) via HMR + 20-bit
;;;      top-window compare on the untouched top bits [n-20..n) (~60 CCX
;;;      static, ~30 CCX expected on random shots!).
;;;   4. Cyclic right rotation of T by 3 wires (0 CCX!).
;;;
;;; Total at n = 256: ~915 static CCX (~885 expected CCX), matching
;;; upstream `y15_onefold.rs`'s 907 CCX!

(define (y15-add-carry-out-fast! c a-qrefs acc-qrefs cout-reg cout-idx carries-reg)
  "acc[0..m-1] += a[0..m-1] mod 2^m, cout ^= carry_out.
   Fast HMR adder: m CCX, 0 backward CCX."
  (let* ((m (vector-length a-qrefs))
         (ext (make-vector (+ m 1) #f)))
    (let loop ((i 0))
      (when (< i m)
        (vector-set! ext i (vector-ref acc-qrefs i))
        (loop (+ i 1))))
    (vector-set! ext m (qref cout-reg cout-idx))
    (y15-add-qrefs-fast! c a-qrefs ext carries-reg)))

(define (y15-top-window-phase-cmp! c sum-qrefs b-qrefs w carries-reg cond-bit)
  "Apply phase (-1)^(sum[0..w-1] < b[0..w-1]) conditioned on `cond-bit`.
   Since sum < b iff (sum + ~b + 1 < 2^w) iff borrow out of sum - b = 1,
   computes borrow chain on w bits, applies gate-z-if! on top borrow,
   and uncomputes carries via HMR + 1-op cz_if (0 backward CCX!)."
  (gate-push-cond! c cond-bit)
  (let ((c-forms (make-vector w (lin-zero))))
    ;; Borrow out of (sum - b): b_out_0 = (!sum[0]) & b[0]
    (let ((s0 (lin-not (lin-qref (vector-ref sum-qrefs 0))))
          (b0 (lin-qref (vector-ref b-qrefs 0))))
      (lin-and! c s0 b0 carries-reg 0)
      (vector-set! c-forms 0 (lin-q carries-reg 0)))
    (let loop ((i 1))
      (when (< i w)
        (let ((si (lin-not (lin-qref (vector-ref sum-qrefs i))))
              (bi (lin-qref (vector-ref b-qrefs i)))
              (ci (vector-ref c-forms (- i 1))))
          (lin-maj! c si bi ci carries-reg i)
          (vector-set! c-forms i (lin-q carries-reg i)))
        (loop (+ i 1))))
    ;; Phase kick on top borrow
    (gate-z! c carries-reg (- w 1))
    ;; Uncompute borrows via HMR + cz_if (0 CCX)
    (let loop ((i (- w 1)))
      (when (>= i 1)
        (let ((si (lin-not (lin-qref (vector-ref sum-qrefs i))))
              (bi (lin-qref (vector-ref b-qrefs i)))
              (ci (vector-ref c-forms (- i 1))))
          (lin-maj-erase! c si bi ci carries-reg i))
        (loop (- i 1))))
    (let ((s0 (lin-not (lin-qref (vector-ref sum-qrefs 0))))
          (b0 (lin-qref (vector-ref b-qrefs 0))))
      (lin-and-erase! c s0 b0 carries-reg 0)))
  (gate-pop-cond! c))

(define (y15-onefold-windowed-fwd! c T-reg S-reg
                                   s0-reg s0-idx
                                   s1-reg s1-idx
                                   s2-reg s2-idx
                                   n p fold-win cmp-win)
  "Upstream Nov 2026 `y15_onefold.rs` windowed forward one-fold tick
   for secp256k1 (p == -1 mod 8, e.g. n=256, fold-win=56, cmp-win=20).
   Matches upstream's ~907 Toffoli & low-qubit footprint."
  (let* ((c-const  (- (expt 2 n) p))
         (cm1-naf  (y15-naf (- c-const 1))) ; secp256k1: ((1.4)(-1.6)(1.10)(1.32))
         (w-add    (+ (y15-bit-length (* 14 (- c-const 1))) 2))
         (ls0      (lin-q s0-reg s0-idx))
         (ls1      (lin-q s1-reg s1-idx))
         (ls2      (lin-q s2-reg s2-idx))
         (nm-vec   (vector ls0 ls1 ls2))
         (g0-reg   (gensym (quote y15w-g0)))
         (h1-reg   (gensym (quote y15w-h1)))
         (h2-reg   (gensym (quote y15w-h2)))
         (top-reg  (gensym (quote y15w-top))) ; (x_n, x_{n+1}, e0, q1, e1, e2)
         (car-reg  (gensym (quote y15w-car)))
         (ar-reg   (gensym (quote y15w-ar))))

    (alloc! c g0-reg 1)
    (alloc! c h1-reg 1)
    (alloc! c h2-reg 1)
    (alloc! c top-reg 6)
    (alloc! c car-reg n)

    ;; ── Stage 1: 3 Unreduced Adds holding (g0, h1, h2) ──
    ;; Add 0: T[0..n) += S'0[0..n), carry out -> g0
    (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
    (let ((sv (make-vector n #f))
          (tv (make-vector n #f)))
      (let loop ((i 0))
        (when (< i n)
          (vector-set! sv i (qref S-reg i))
          (vector-set! tv i (qref T-reg i))
          (loop (+ i 1))))
      (y15-add-carry-out-fast! c sv tv g0-reg 0 car-reg))

    ;; Add 1: T[1..n) += S'1[0..n-1), carry out -> h1
    (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
    (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
    (let ((sv1 (make-vector (- n 1) #f))
          (tv1 (make-vector (- n 1) #f)))
      (let loop ((i 0))
        (when (< i (- n 1))
          (vector-set! sv1 i (qref S-reg i))
          (vector-set! tv1 i (qref T-reg (+ i 1)))
          (loop (+ i 1))))
      (y15-add-carry-out-fast! c sv1 tv1 h1-reg 0 car-reg))
    ;; Top FA of Add 1: x_n = g0 ^ S'1[n-1] ^ h1, x_{n+1} = MAJ(g0, S'1[n-1], h1)
    (let ((lg0 (lin-q g0-reg 0))
          (lh1 (lin-q h1-reg 0))
          (sb1 (lin-q S-reg (- n 1)))) ; S currently holds S'1!
      (lin-xor-into! c (lin-xor (lin-xor lg0 sb1) lh1) top-reg 0)
      (lin-maj! c lg0 sb1 lh1 top-reg 1))

    ;; Add 2: T[2..n) += S'2[0..n-2), carry out -> h2
    (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
    (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
    (let ((sv2 (make-vector (- n 2) #f))
          (tv2 (make-vector (- n 2) #f)))
      (let loop ((i 0))
        (when (< i (- n 2))
          (vector-set! sv2 i (qref S-reg i))
          (vector-set! tv2 i (qref T-reg (+ i 2)))
          (loop (+ i 1))))
      (y15-add-carry-out-fast! c sv2 tv2 h2-reg 0 car-reg))
    ;; Top 2 FAs of Add 2 -> e0 (top[2]), q1 (top[3]), e1 (top[4]), e2 (top[5])
    (let ((lxn  (lin-q top-reg 0))
          (lxn1 (lin-q top-reg 1))
          (lh2  (lin-q h2-reg 0))
          (sb2a (lin-q S-reg (- n 2))) ; S currently holds S'2!
          (sb2b (lin-q S-reg (- n 1))))
      (lin-xor-into! c (lin-xor (lin-xor lxn sb2a) lh2) top-reg 2)
      (lin-maj! c lxn sb2a lh2 top-reg 3)
      (let ((lq1 (lin-q top-reg 3)))
        (lin-xor-into! c (lin-xor (lin-xor lxn1 sb2b) lq1) top-reg 4)
        (lin-maj! c lxn1 sb2b lq1 top-reg 5)))
    ;; Restore S
    (y15-cx-broadcast! c s2-reg s2-idx S-reg n)

    ;; ── Stage 2: Single Windowed Solinas Fold on T[0..fold-win) ──
    ;; Free the n-bit Stage-1 carry register BEFORE allocating the small
    ;; fold-win carry & arena registers so peak qubits stays at ~3n + 12!
    (free! c car-reg)
    ;; W = low(X) + E + (E - N_m - m) * (c - 1) on bits [0, fold-win),
    ;; where m = (L + E) mod 8 (since p == -1 mod 8 for secp256k1, 16 | c-1).
    (let ((ar-cap (+ (* 7 (length cm1-naf)) 24))
          (fcar-reg (gensym (quote y15w-fcar))))
      (alloc! c ar-reg ar-cap)
      (alloc! c fcar-reg fold-win)
      (let* ((arena  (y15-make-arena ar-reg ar-cap))
             (E-vec  (vector (lin-q top-reg 2) (lin-q top-reg 4) (lin-q top-reg 5)))
             (L3-vec (vector (lin-q T-reg 0) (lin-q T-reg 1) (lin-q T-reg 2)))
             ;; Low section: v = L[0..2] + E[0..2] -> m = v[0..2] and c3 = carry out
             (c1     (y15-r-and! c arena (vector-ref L3-vec 0) (vector-ref E-vec 0)))
             (m0     (lin-xor (vector-ref L3-vec 0) (vector-ref E-vec 0)))
             (m1     (lin-xor (lin-xor (vector-ref L3-vec 1) (vector-ref E-vec 1)) c1))
             (c2     (y15-r-maj! c arena (vector-ref L3-vec 1) (vector-ref E-vec 1) c1))
             (m2     (lin-xor (lin-xor (vector-ref L3-vec 2) (vector-ref E-vec 2)) c2))
             (c3     (y15-r-maj! c arena (vector-ref L3-vec 2) (vector-ref E-vec 2) c2))
             (c4     (y15-r-and! c arena (lin-q T-reg 3) c3))
             (m-vec  (vector m0 m1 m2))
             ;; k = E - N_m - m (5 signed bits in [-14, +7])
             (D-vec  (y15-lin-sub c arena E-vec nm-vec 5 #f #f))
             (k-vec  (y15-lin-sub c arena D-vec m-vec 5 #t #f))
             ;; addend = (c - 1) * k via sparse NAF (bits [4..fold-win) only!)
             (add-v  (y15-lin-sparse-mul-c c arena (vector (lin-zero)) #f
                                           k-vec cm1-naf w-add))
             ;; Upper fold ladder on T[4..fold-win) with carry-in c4
             (ul     (- fold-win 4))
             (u-acc  (make-vector ul #f))
             (u-add  (make-vector ul (lin-zero))))
        (let loop ((i 0))
          (when (< i ul)
            (vector-set! u-acc i (qref T-reg (+ i 4)))
            (vector-set! u-add i (lin-vec-bit add-v (+ i 4) #t))
            (loop (+ i 1))))
        ;; Fold carry-in c4 into u-add[0] via ripple with carry-in c4:
        ;; Forward carries on bits 4..fold-win-2
        (lin-maj! c (lin-q T-reg 4) (vector-ref u-add 0) c4 fcar-reg 0)
        (let loop-f ((i 1))
          (when (< i (- ul 1))
            (lin-maj! c (lin-qref (vector-ref u-acc i))
                        (vector-ref u-add i)
                        (lin-q fcar-reg (- i 1))
                        fcar-reg i)
            (loop-f (+ i 1))))
        ;; Top bit of window
        (let ((btop (vector-ref u-acc (- ul 1))))
          (lin-xor-into! c (vector-ref u-add (- ul 1)) (car btop) (cdr btop))
          (gate-cx! c fcar-reg (- ul 2) (car btop) (cdr btop)))
        ;; Backward HMR erase & sum write on bits fold-win-2 .. 4
        (let loop-b ((i (- ul 2)))
          (when (>= i 1)
            (let ((bi (vector-ref u-acc i))
                  (ai (vector-ref u-add i)))
              (lin-maj-erase! c (lin-qref bi) ai (lin-q fcar-reg (- i 1)) fcar-reg i)
              (lin-xor-into! c ai (car bi) (cdr bi))
              (gate-cx! c fcar-reg (- i 1) (car bi) (cdr bi)))
            (loop-b (- i 1))))
        (lin-maj-erase! c (lin-q T-reg 4) (vector-ref u-add 0) c4 fcar-reg 0)
        (lin-xor-into! c (vector-ref u-add 0) T-reg 4)
        (lin-xor-into! c c4 T-reg 4)
        ;; Erase all fold core wires (while T[0..3] still holds low(X)!)
        (y15-arena-uncompute! c arena)
        ;; Now write low section T[0..3] += E[0..2] (fast 4-bit add, 3 CCX)
        (let ((e-qs (vector (qref top-reg 2) (qref top-reg 4) (qref top-reg 5)))
              (t-qs (vector (qref T-reg 0) (qref T-reg 1) (qref T-reg 2) (qref T-reg 3))))
          (y15-add-qrefs-fast! c e-qs t-qs fcar-reg)))
      (free! c fcar-reg)
      (free! c ar-reg))

    ;; ── Stage 3: Erase Top Wires E (`esh_out`, 0 CCX!) & Held Carries ──
    ;; Re-complement S by s2 for exact top-FA erase
    (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
    (let ((lxn  (lin-q top-reg 0))
          (lxn1 (lin-q top-reg 1))
          (lh2  (lin-q h2-reg 0))
          (lq1  (lin-q top-reg 3))
          (sb2a (lin-q S-reg (- n 2)))
          (sb2b (lin-q S-reg (- n 1))))
      (lin-maj-erase! c lxn1 sb2b lq1 top-reg 5) ; e2 -> |0> (0 CCX)
      (lin-xor-into!  c (lin-xor (lin-xor lxn1 sb2b) lq1) top-reg 4) ; e1 -> |0>
      (lin-maj-erase! c lxn sb2a lh2 top-reg 3)  ; q1 -> |0> (0 CCX)
      (lin-xor-into!  c (lin-xor (lin-xor lxn sb2a) lh2) top-reg 2)) ; e0 -> |0>
    ;; Toggle S from s2 to s1 to erase x_{n+1}, x_n
    (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
    (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
    (let ((lg0 (lin-q g0-reg 0))
          (lh1 (lin-q h1-reg 0))
          (sb1 (lin-q S-reg (- n 1))))
      (lin-maj-erase! c lg0 sb1 lh1 top-reg 1) ; x_{n+1} -> |0> (0 CCX)
      (lin-xor-into!  c (lin-xor (lin-xor lg0 sb1) lh1) top-reg 0)) ; x_n -> |0>
    (y15-cx-broadcast! c s1-reg s1-idx S-reg n)

    ;; Erase held carries (h2, h1, g0) via HMR + cmp-win top-window compare
    ;; (upstream y15 measured phase compare: 1/2 shot expected cost!)
    (let ((m2 (y15-alloc-bit!))
          (m1 (y15-alloc-bit!))
          (m0 (y15-alloc-bit!))
          (ccar-reg (gensym (quote y15w-ccar)))
          (t-win (make-vector cmp-win #f))
          (s-win (make-vector cmp-win #f)))
      (alloc! c ccar-reg cmp-win)
      (let loop ((i 0))
        (when (< i cmp-win)
          (vector-set! t-win i (qref T-reg (+ (- n cmp-win) i)))
          (vector-set! s-win i (qref S-reg (+ (- n cmp-win) i)))
          (loop (+ i 1))))
      ;; h2: compare T[n-cmp..n) vs S'2[n-2-cmp..n-2)
      (gate-hmr! c h2-reg 0 m2)
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
      (let ((s2-win (make-vector cmp-win #f)))
        (let loop ((i 0))
          (when (< i cmp-win)
            (vector-set! s2-win i (qref S-reg (+ (- n 2 cmp-win) i)))
            (loop (+ i 1))))
        (y15-top-window-phase-cmp! c t-win s2-win cmp-win ccar-reg m2))
      (y15-cx-broadcast! c s2-reg s2-idx S-reg n)
      ;; h1: compare T[n-cmp..n) vs S'1[n-1-cmp..n-1)
      (gate-hmr! c h1-reg 0 m1)
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      (let ((s1-win (make-vector cmp-win #f)))
        (let loop ((i 0))
          (when (< i cmp-win)
            (vector-set! s1-win i (qref S-reg (+ (- n 1 cmp-win) i)))
            (loop (+ i 1))))
        (y15-top-window-phase-cmp! c t-win s1-win cmp-win ccar-reg m1))
      (y15-cx-broadcast! c s1-reg s1-idx S-reg n)
      ;; g0: compare T[n-cmp..n) vs S'0[n-cmp..n)
      (gate-hmr! c g0-reg 0 m0)
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (y15-top-window-phase-cmp! c t-win s-win cmp-win ccar-reg m0)
      (y15-cx-broadcast! c s0-reg s0-idx S-reg n)
      (free! c ccar-reg))

    ;; ── Stage 4: Cyclic Right Rotation by 3 on T[0..n) (0 CCX!) ──
    ;; Rotate right by 1, three times via SWAP cascade.
    (let loop-r ((k 0))
      (when (< k 3)
        (let loop-i ((i 0))
          (when (< i (- n 1))
            (y15-swap-qrefs! c (qref T-reg i) (qref T-reg (+ i 1)))
            (loop-i (+ i 1))))
        (loop-r (+ k 1))))

    (free! c top-reg)
    (free! c h2-reg)
    (free! c h1-reg)
    (free! c g0-reg)))

;;; ── Baseline Reference: 3 Separate Exact Signed Modular Add-Halves ──
;;;
;;; Direct apples-to-apples baseline computing the identical map:
;;;   for i in (0, 1, 2):
;;;     T <- (T + (-1)^s_i * S) * 2^(-1) mod p
;;; using existing `mod-arith.lsp` primitives (`mod-add!`,
;;; `mod-halve-inplace!`, and conditional negate `S -> (-1)^s_i * S mod p`).

(define (y15-naive-signed-step! c T-ext S-ext s-reg s-idx n+1 p
                                cin-reg cin-idx tmp-reg flag-reg flag-idx)
  "One exact signed modular add-halve step on (n+1)-wide T-ext, S-ext:
     T <- (T + (-1)^s * S) * 2^(-1) mod p
   Uses `mod-arith.lsp`'s `mod-add!` + `mod-halve-inplace!`.
   Conditional negation of S (when s=1 and S != 0):
     1. Compute nz = (S != 0) via NOR-chain (n-1 CCX, 0 bwd via HMR).
     2. en = s & nz.
     3. Controlled by en: S <- p - S = (~S + 1) - c (or p - S via sub).
     4. mod-add!(S, T)
     5. Un-negate S (exact inverse, same en since S==0 iff (p-S)==0!).
     6. mod-halve-inplace!(T)."
  (let* ((n       (- n+1 1))
         (c-const (- (expt 2 n) p))
         (nz-reg  (gensym (quote y15n-nz)))
         (en-reg  (gensym (quote y15n-en)))
         (nor-reg (gensym (quote y15n-nor))))
    (alloc! c nz-reg 1)
    (alloc! c en-reg 1)
    (alloc! c nor-reg n)
    ;; Compute is-zero = AND_{i=0..n-1} (!S[i]) into nor-reg[n-1], nz = !is-zero
    (gate-x! c S-ext 0)
    (gate-cx! c S-ext 0 nor-reg 0)
    (gate-x! c S-ext 0)
    (let loop ((i 1))
      (when (< i n)
        (gate-x!   c S-ext i)
        (gate-ccx! c nor-reg (- i 1) S-ext i nor-reg i)
        (gate-x!   c S-ext i)
        (loop (+ i 1))))
    (gate-x!  c nz-reg 0)
    (gate-cx! c nor-reg (- n 1) nz-reg 0)
    ;; en = s & nz
    (gate-ccx! c s-reg s-idx nz-reg 0 en-reg 0)
    ;; Uncompute nor-reg via HMR + 1-op cz_if (0 CCX!)
    (let loop ((i (- n 1)))
      (when (>= i 1)
        (let ((bid (y15-alloc-bit!)))
          (gate-hmr!   c nor-reg i bid)
          (gate-x!     c S-ext i)
          (gate-cz-if! c nor-reg (- i 1) S-ext i bid)
          (gate-x!     c S-ext i))
        (loop (- i 1))))
    (gate-x!  c S-ext 0)
    (gate-cx! c S-ext 0 nor-reg 0)
    (gate-x!  c S-ext 0)
    (free! c nor-reg)

    ;; Controlled negate S -> p - S = (2^n - 1 - S) + (1 - c) mod 2^n
    ;; Wait: when en=1, S in [1, p-1], so (2^n - 1 - S) + (1 - c) = 2^n - c - S = p - S!
    ;; Self-inverse! Check: p - (p - S) = S!
    (let ((p-plus-1-mod (modulo (+ p 1) (expt 2 n)))
          (car-n (gensym (quote y15n-car))))
      (alloc! c car-n n)
      ;; Forward negate: S <- en ? (~S + (1 - c) mod 2^n) : S
      (y15-cx-broadcast! c en-reg 0 S-ext n)
      (y15-cadd-const-width! c S-ext n (modulo (- 1 c-const) (expt 2 n))
                             en-reg 0 car-n)
      ;; Modular add: T <- (T + S_signed) mod p
      (mod-add! c S-ext T-ext n+1 p cin-reg cin-idx tmp-reg flag-reg flag-idx)
      ;; Un-negate S (exact inverse: subtract (1-c), then XOR en!)
      (y15-cadd-const-width! c S-ext n (modulo (- c-const 1) (expt 2 n))
                             en-reg 0 car-n)
      (y15-cx-broadcast! c en-reg 0 S-ext n)
      (free! c car-n))

    ;; Uncompute en and nz (S is restored!)
    (alloc! c nor-reg n)
    (gate-x! c S-ext 0)
    (gate-cx! c S-ext 0 nor-reg 0)
    (gate-x! c S-ext 0)
    (let loop ((i 1))
      (when (< i n)
        (gate-x!   c S-ext i)
        (gate-ccx! c nor-reg (- i 1) S-ext i nor-reg i)
        (gate-x!   c S-ext i)
        (loop (+ i 1))))
    ;; en = s & nz -> erase en via HMR + cz_if (0 CCX!)
    (let ((bid (y15-alloc-bit!)))
      (gate-hmr!   c en-reg 0 bid)
      (gate-cz-if! c s-reg s-idx nz-reg 0 bid))
    (gate-cx! c nor-reg (- n 1) nz-reg 0)
    (gate-x!  c nz-reg 0)
    (let loop ((i (- n 1)))
      (when (>= i 1)
        (let ((bid (y15-alloc-bit!)))
          (gate-hmr!   c nor-reg i bid)
          (gate-x!     c S-ext i)
          (gate-cz-if! c nor-reg (- i 1) S-ext i bid)
          (gate-x!     c S-ext i))
        (loop (- i 1))))
    (gate-x!  c S-ext 0)
    (gate-cx! c S-ext 0 nor-reg 0)
    (gate-x!  c S-ext 0)
    (free! c nor-reg)
    (free! c en-reg)
    (free! c nz-reg)

    ;; Modular halving: T <- T * 2^(-1) mod p
    (mod-halve-inplace! c T-ext n+1 p cin-reg cin-idx tmp-reg flag-reg flag-idx)))

(define (y15-naive-3step-ref! c T-ext S-ext
                              s0-reg s0-idx
                              s1-reg s1-idx
                              s2-reg s2-idx
                              n+1 p
                              cin-reg cin-idx tmp-reg flag-reg flag-idx)
  "Baseline reference: 3 separate exact signed modular add-halve steps
   computing the identical map as `y15-onefold-tick-fwd!`:
     T <- (T + (-1)^s0*S + 2*(-1)^s1*S + 4*(-1)^s2*S) * 2^(-3) mod p.
   Notice step 0 adds (-1)^s0*S then halves; step 1 adds (-1)^s1*S
   (which is 2*(-1)^s1*S before step 0's halving!) then halves; step 2
   adds (-1)^s2*S (4*(-1)^s2*S before 2 halvings!) then halves!"
  (y15-naive-signed-step! c T-ext S-ext s0-reg s0-idx n+1 p
                          cin-reg cin-idx tmp-reg flag-reg flag-idx)
  (y15-naive-signed-step! c T-ext S-ext s1-reg s1-idx n+1 p
                          cin-reg cin-idx tmp-reg flag-reg flag-idx)
  (y15-naive-signed-step! c T-ext S-ext s2-reg s2-idx n+1 p
                          cin-reg cin-idx tmp-reg flag-reg flag-idx))
