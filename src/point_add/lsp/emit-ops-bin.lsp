;;; emit-ops-bin.lsp — Flatten a lumbda Phase B point-add circuit into
;;; upstream QECCOPS1 binary format (ecdsafail-challenge/ops.bin).
;;;
;;; Format (authoritative — see ecdsa/cuda/ops_loader.c lines 1..50 &
;;; ecdsafail-challenge/src/bin/build_circuit.rs):
;;;
;;;   magic    : 8 bytes "QECCOPS1"
;;;   n_ops    : u64 LE
;;;   ops      : n_ops × 56 bytes (all LE):
;;;     u32 kind  (0..=17, validated by ops_loader.narrow)
;;;     u32 pad   (zeroes)
;;;     u64 q_control2     NO_QUBIT = u64::MAX
;;;     u64 q_control1
;;;     u64 q_target
;;;     u64 c_target       NO_BIT   = u64::MAX
;;;     u64 c_condition
;;;     u64 r_target       NO_REG   = u64::MAX
;;;
;;; Kind enum (ecdsafail-challenge/src/circuit.rs lines 17..59):
;;;   0  Neg            global phase flip
;;;   1  Register       ensure a register exists
;;;   2  AppendToRegister
;;;   3  BitInvert
;;;   4  BitStore0
;;;   5  BitStore1
;;;   6  X              NOT
;;;   7  Z              phase flip on |1>
;;;   8  CX             CNOT
;;;   9  CZ
;;;  10  Swap
;;;  11  R              reset (HMR with discarded measurement)
;;;  12  Hmr            X-basis measure + demolition
;;;  13  CCX            Toffoli
;;;  14  CCZ
;;;  15  PushCondition
;;;  16  PopCondition
;;;  17  DebugPrint
;;;
;;; Phase B lumbda emits a subset: alloc, free, x, cx, ccx (gates.lsp
;;; lines 148..175). Walker maps each lumbda op into upstream op stream
;;; & a fresh per-tape qubit layout: every (declare-register name w)
;;; & every (alloc name w) reserves a contiguous run of qubit IDs.
;;; Mirror & input bindings stay classical-side; they do NOT cross our
;;; binary boundary.
;;;
;;; Per-kind slot semantics — source of truth at
;;; `src/circuit.rs::Op::validate` lines 151..195.
;;; REQUIRED slots must be set; BANNED slots must hold NO_* sentinel.
;;; `c_condition` is ALLOWED on every gate-style op (Neg/X/Z/R/Hmr,
;;; CX/CZ/Swap, CCX/CCZ, BitInvert/BitStore0/BitStore1) — set it to feed a
;;; condition-stack guard, leave NO_BIT otherwise. The op-spec record
;;; layer carries all six fields; the constructors below name the
;;; required ones positionally for ergonomics. Anything not named uses
;;; NO_*.
;;;
;;;   Kind             | REQUIRED slots
;;;   -----------------|-----------------------------------
;;;   Neg              | (none — c_condition allowed)
;;;   Register         | r_target
;;;   AppendToRegister | r_target + exactly one of q_target or c_target
;;;   BitInvert        | c_target
;;;   BitStore0        | c_target
;;;   BitStore1        | c_target
;;;   X                | q_target
;;;   Z                | q_target
;;;   CX               | q_target + q_control1
;;;   CZ               | q_target + q_control1
;;;   Swap             | q_target + q_control1
;;;   R                | q_target
;;;   Hmr              | q_target + c_target
;;;   CCX              | q_target + q_control1 + q_control2
;;;   CCZ              | q_target + q_control1 + q_control2
;;;   PushCondition    | c_condition
;;;   PopCondition     | (none — every slot BANNED)
;;;   DebugPrint       | (none — validate short-circuits)
;;;
;;; Tier safety: pure Python tier. Builds output via string-append on
;;; latin-1 strings then write-binary-file (Python tier primitive at
;;; lumbda/lumbda.py:2848). Never invoke from C / asm tier without VM
;;; envelope — string-append on a 56-byte-per-op tape feeds r15 bump
;;; on asm-tier builds.

(load "lumbda/gates.lsp")

;;; ── sentinel u64::MAX = 18446744073709551615 ──────────────────

(define *no-slot* 18446744073709551615)

;;; ── kind enum constants ──────────────────────────────────────

(define *kind-neg*         0)
(define *kind-register*    1)
(define *kind-append*      2)
(define *kind-bit-invert*  3)
(define *kind-bit-store0*  4)
(define *kind-bit-store1*  5)
(define *kind-x*           6)
(define *kind-z*           7)
(define *kind-cx*          8)
(define *kind-cz*          9)
(define *kind-swap*       10)
(define *kind-r*          11)
(define *kind-hmr*        12)
(define *kind-ccx*        13)
(define *kind-ccz*        14)
(define *kind-push-cond*  15)
(define *kind-pop-cond*   16)
(define *kind-debug*      17)

;;; ── little-endian field encoders ─────────────────────────────
;;;
;;; Output: a latin-1 string of exactly N bytes. Each byte lives in
;;; 0..255. integer->char + string-append yields a single string our
;;; write-binary-file primitive ships to disk byte-for-byte.

(define (byte->char b)
  "Map an integer in 0..255 to a single latin-1 character."
  (integer->char (modulo b 256)))

(define (u32-le n)
  "Serialize a non-negative integer n as a 4-byte little-endian string."
  (string-append
    (make-string 1 (byte->char (modulo n 256)))
    (make-string 1 (byte->char (modulo (quotient n 256) 256)))
    (make-string 1 (byte->char (modulo (quotient n 65536) 256)))
    (make-string 1 (byte->char (modulo (quotient n 16777216) 256)))))

(define (u64-le n)
  "Serialize a non-negative integer n as an 8-byte little-endian string.
   Sentinel u64::MAX (= *no-slot*) survives through quotient/modulo since
   our exact-integer arithmetic carries arbitrary precision on Python tier."
  (let loop ((i 0) (v n) (acc ""))
    (cond
      ((= i 8) acc)
      (else
       (loop (+ i 1)
             (quotient v 256)
             (string-append acc (make-string 1 (byte->char (modulo v 256)))))))))

;;; ── op-spec — constructor for one 56-byte op record ──────────
;;;
;;; A vector of length 7: (kind q2 q1 qt ct cc rt). Sentinel values
;;; default to *no-slot* — caller passes a value or 'none.

(define (slot-or-no x)
  (cond
    ((eq? x 'none) *no-slot*)
    (else x)))

(define (op-spec kind q2 q1 qt ct cc rt)
  "Build one op-spec record. Use 'none for unused slots."
  (vector kind
          (slot-or-no q2)
          (slot-or-no q1)
          (slot-or-no qt)
          (slot-or-no ct)
          (slot-or-no cc)
          (slot-or-no rt)))

(define (op-spec-kind o) (vector-ref o 0))
(define (op-spec-q2   o) (vector-ref o 1))
(define (op-spec-q1   o) (vector-ref o 2))
(define (op-spec-qt   o) (vector-ref o 3))
(define (op-spec-ct   o) (vector-ref o 4))
(define (op-spec-cc   o) (vector-ref o 5))
(define (op-spec-rt   o) (vector-ref o 6))

;;; ── typed constructors (one per upstream OperationType) ─────
;;;
;;; These wrap (op-spec ...) with positional slots that match the
;;; REQUIRED list above. Caller passes the qubit / bit / register IDs
;;; that the kind actually uses; everything else defaults to NO_*. An
;;; optional last argument names the c_condition slot for gates that
;;; ALLOW conditional execution. Lumbda's Phase B does not currently
;;; emit conditional gates; the c_condition argument stays optional so
;;; future phases that introduce a PushCondition guard can build the
;;; conditional gate with one positional extra.
;;;
;;; A `mk-XXX` constructor returns the same vector-of-7 shape
;;; (op-spec ...) returns — kind enum tag, q_control2, q_control1,
;;; q_target, c_target, c_condition, r_target. Tests roundtrip them
;;; through op-spec->bytes & emit-ops-bin exactly like hand-rolled
;;; (op-spec ...) calls.

(define (mk-neg . cc)
  "Global phase flip. c_condition optional."
  (op-spec *kind-neg* 'none 'none 'none 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-register reg-id)
  "Declare a fresh register. r_target REQUIRED."
  (op-spec *kind-register* 'none 'none 'none 'none 'none reg-id))

(define (mk-append-qubit reg-id qid)
  "AppendToRegister with a qubit member. r_target + q_target REQUIRED."
  (op-spec *kind-append* 'none 'none qid 'none 'none reg-id))

(define (mk-append-bit reg-id bid)
  "AppendToRegister with a classical-bit member. r_target + c_target REQUIRED."
  (op-spec *kind-append* 'none 'none 'none bid 'none reg-id))

(define (mk-bit-invert bid . cc)
  "Invert a classical bit. c_target REQUIRED."
  (op-spec *kind-bit-invert* 'none 'none 'none bid
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-bit-store0 bid . cc)
  "Write 0 to a classical bit. c_target REQUIRED."
  (op-spec *kind-bit-store0* 'none 'none 'none bid
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-bit-store1 bid . cc)
  "Write 1 to a classical bit. c_target REQUIRED."
  (op-spec *kind-bit-store1* 'none 'none 'none bid
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-x qid . cc)
  "NOT gate on qid. q_target REQUIRED."
  (op-spec *kind-x* 'none 'none qid 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-z qid . cc)
  "Z (phase flip on |1>) on qid. q_target REQUIRED."
  (op-spec *kind-z* 'none 'none qid 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-cx q-ctl q-tgt . cc)
  "CNOT: q-ctl controls flip of q-tgt. q_control1 + q_target REQUIRED."
  (op-spec *kind-cx* 'none q-ctl q-tgt 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-cz q-ctl q-tgt . cc)
  "CZ: phase flip when both qubits |1>. q_control1 + q_target REQUIRED."
  (op-spec *kind-cz* 'none q-ctl q-tgt 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-swap q-a q-b . cc)
  "SWAP. Upstream stores both endpoints in q_control1 + q_target slots.
   q_control1 + q_target REQUIRED."
  (op-spec *kind-swap* 'none q-a q-b 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-r qid . cc)
  "Reset (HMR with discarded measurement). q_target REQUIRED."
  (op-spec *kind-r* 'none 'none qid 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-hmr qid bid . cc)
  "X-basis demolition measurement; result lands in bid.
   q_target + c_target REQUIRED."
  (op-spec *kind-hmr* 'none 'none qid bid
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-ccx q-c1 q-c2 q-tgt . cc)
  "Toffoli. q_control1 + q_control2 + q_target REQUIRED.
   Upstream stores q_control2 first in byte stream; we match that."
  (op-spec *kind-ccx* q-c2 q-c1 q-tgt 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-ccz q-c1 q-c2 q-tgt . cc)
  "CCZ: phase flip when all three |1>.
   q_control1 + q_control2 + q_target REQUIRED."
  (op-spec *kind-ccz* q-c2 q-c1 q-tgt 'none
           (cond ((null? cc) 'none) (else (car cc)))
           'none))

(define (mk-push-condition bid)
  "PushCondition. c_condition REQUIRED."
  (op-spec *kind-push-cond* 'none 'none 'none 'none bid 'none))

(define (mk-pop-condition)
  "PopCondition. Every slot BANNED."
  (op-spec *kind-pop-cond* 'none 'none 'none 'none 'none 'none))

(define (mk-debug-print)
  "DebugPrint. validate() short-circuits — any slot tolerated."
  (op-spec *kind-debug* 'none 'none 'none 'none 'none 'none))

(define (op-spec->bytes o)
  "Serialize one op-spec into a 56-byte latin-1 string."
  (string-append
    (u32-le (op-spec-kind o))
    (u32-le 0)                       ; pad
    (u64-le (op-spec-q2 o))
    (u64-le (op-spec-q1 o))
    (u64-le (op-spec-qt o))
    (u64-le (op-spec-ct o))
    (u64-le (op-spec-cc o))
    (u64-le (op-spec-rt o))))

;;; ── emit-ops-bin — top-level writer ──────────────────────────

(define (emit-ops-bin ops out-path)
  "Serialize a list of op-spec records into upstream QECCOPS1 binary
   form & write to out-path. Returns op count.

   Delegates body assembly to lumbda's op-specs->bytes primitive — the
   per-op (string-append (u32-le kind) (u32-le 0) (u64-le q2) ...)
   serialization in Scheme paid 2-3 ms per op (struct.pack underneath
   plus interpreter overhead), so the toy 32K-op emit ran ~66 sec; the
   host primitive packs the same bytes in milliseconds via struct.pack +
   b''.join."
  (let* ((n      (length ops))
         (header (string-append "QECCOPS1" (u64-le n)))
         (body   (op-specs->bytes ops)))
    (write-binary-file out-path (string-append header body))
    n))

;;; ── walker — circuit struct -> list of op-spec records ──────
;;;
;;; The walker keeps two pieces of state per circuit:
;;;   1. layout : alist of (name . (base . width)) — qubit-ID base per
;;;      register name, assigned at first sight (declare-register or alloc).
;;;   2. next-q : monotonically growing qubit-ID counter.
;;;
;;; alloc emits a Register (1) op for our new range + an AppendToRegister
;;; (2) op per qubit so the upstream simulator knows our register
;;; boundary. free emits nothing — upstream has no concept of "free a
;;; register"; the qubit IDs remain reserved (matches upstream Bennett
;;; pattern where ancillae stay allocated and only get zero-cleaned).
;;;
;;; declare-register fires the same Register / AppendToRegister sequence
;;; up front. We treat target & ancilla registers symmetrically — every
;;; lumbda register becomes one upstream RegisterId.

;;; Layout switched from alist to hash-table at the streaming-emit
;;; rewrite. With ~30 register names live at peak and 3 qid-of lookups
;;; per Toffoli, the linear-search alist cost 252 sec walking 32K ops at
;;; p=11 — a ~7.8 ms-per-op tax that scaled out of bounds at p=251.
;;; hash-table-ref drops that to O(1) per lookup. Layout is mutated in
;;; place across walk iterations; state = (next-q . layout-hash) with
;;; the same hash shared the whole walk.

(define (layout-lookup layout name)
  "Return (base . width) for name, or #f."
  (cond
    ((hash-table-exists? layout name) (hash-table-ref layout name))
    (else #f)))

(define (layout-base layout name)
  (let ((entry (layout-lookup layout name)))
    (cond
      (entry (car entry))
      (else (error "emit-ops-bin: unknown register" name)))))

(define (qid-of layout name idx)
  "Resolve (name idx) to an absolute qubit ID."
  (+ (layout-base layout name) idx))

(define (assign-range! state name width reg-id)
  "Record name -> (base . width) in state. state = (next-q . layout-hash).
   Mutates layout in place, returns updated state."
  (let ((next-q (car state))
        (layout (cdr state)))
    (hash-table-set! layout name (cons next-q width))
    (cons (+ next-q width) layout)))

(define (state-next-q s) (car s))
(define (state-layout s) (cdr s))

(define (state-init) (cons 0 (make-hash-table)))

;;; emit ops for one Register/AppendToRegister boilerplate.
;;; reg-id is an opaque integer (we use the same counter as next-q for
;;; simplicity — RegisterIds & QubitIds live in disjoint namespaces
;;; upstream, but using the cumulative qubit-base as the reg-id keeps
;;; reg-ids unique inside this circuit).

(define (emit-register-boilerplate name base width reg-id)
  "Build a list (Register, Append x width) for one register."
  (let loop ((i 0) (acc (list (op-spec *kind-register*
                                       'none 'none 'none 'none 'none
                                       reg-id))))
    (cond
      ((= i width) (reverse acc))
      (else
       (loop (+ i 1)
             (cons (op-spec *kind-append*
                            'none 'none (+ base i)
                            'none 'none reg-id)
                   acc))))))

;;; walker-map: dispatch one lumbda op into a (state . op-spec-list) pair.

(define (walk-op state op)
  "Translate one lumbda op into (new-state . upstream-op-spec-list).
   Lumbda op shapes recognized:
     (alloc name width)
     (free  name)
     (x    (reg idx))
     (z    (reg idx))                          ; future codegen — no Phase B
     (cx   (reg idx) (reg idx))
     (cz   (reg idx) (reg idx))                ; future codegen — no Phase B
     (swap (reg idx) (reg idx))                ; future codegen; today gate-swap!
                                               ; in mod-arith.lsp decomposes to 3 CX
     (ccx  (reg idx) (reg idx) (reg idx))
     (ccz  (reg idx) (reg idx) (reg idx))      ; future codegen — no Phase B
   Anything else triggers an explicit error naming the tag — extend
   walk-op above or decompose at the gate-constructor layer in
   gates.lsp / mod-arith.lsp."
  (let ((tag (car op)))
    (cond
      ;; alloc — reserve qubit IDs, emit Register + Append boilerplate.
      ((eq? tag 'alloc)
       (let* ((name (car (cdr op)))
              (width (car (cdr (cdr op))))
              (base (state-next-q state))
              (reg-id base)
              (new-state (assign-range! state name width reg-id)))
         (cons new-state
               (emit-register-boilerplate name base width reg-id))))
      ;; free — no upstream gate; layout entry stays so any subsequent
      ;; re-alloc of the same name (lumbda re-uses scratch names) gets a
      ;; FRESH range, which would shadow the old one in the alist. To stay
      ;; faithful we drop the old entry on free.
      ((eq? tag 'free)
       (let ((name (car (cdr op))))
         (hash-table-delete! (state-layout state) name)
         (cons state '())))
      ;; x — single-qubit NOT.
      ((eq? tag 'x)
       (let* ((tgt (car (cdr op)))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-x* 'none 'none qt 'none 'none 'none)))))
      ;; cx — CNOT.
      ((eq? tag 'cx)
       (let* ((c1 (car (cdr op)))
              (tgt (car (cdr (cdr op))))
              (q1 (qid-of (state-layout state) (car c1) (car (cdr c1))))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-cx* 'none q1 qt 'none 'none 'none)))))
      ;; ccx — Toffoli.
      ((eq? tag 'ccx)
       (let* ((c1 (car (cdr op)))
              (c2 (car (cdr (cdr op))))
              (tgt (car (cdr (cdr (cdr op)))))
              (q1 (qid-of (state-layout state) (car c1) (car (cdr c1))))
              (q2 (qid-of (state-layout state) (car c2) (car (cdr c2))))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-ccx* q2 q1 qt 'none 'none 'none)))))
      ;; z — single-qubit phase flip on |1>. No lumbda gate constructor
      ;; emits this tag in Phase B, but if a future primitive does, we
      ;; walk it directly into kind 7.
      ((eq? tag 'z)
       (let* ((tgt (car (cdr op)))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-z* 'none 'none qt 'none 'none 'none)))))
      ;; cz — controlled phase.
      ((eq? tag 'cz)
       (let* ((c1 (car (cdr op)))
              (tgt (car (cdr (cdr op))))
              (q1 (qid-of (state-layout state) (car c1) (car (cdr c1))))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-cz* 'none q1 qt 'none 'none 'none)))))
      ;; swap — pair exchange. Today's mod-arith.lsp gate-swap! decomposes
      ;; into three CX so this tag never reaches us via Phase B, but if a
      ;; future codegen drops a primitive (swap (reg idx) (reg idx)) we walk it.
      ((eq? tag 'swap)
       (let* ((a (car (cdr op)))
              (b (car (cdr (cdr op))))
              (q1 (qid-of (state-layout state) (car a) (car (cdr a))))
              (qt (qid-of (state-layout state) (car b) (car (cdr b)))))
         (cons state
               (list (op-spec *kind-swap* 'none q1 qt 'none 'none 'none)))))
      ;; ccz — doubly controlled phase.
      ((eq? tag 'ccz)
       (let* ((c1 (car (cdr op)))
              (c2 (car (cdr (cdr op))))
              (tgt (car (cdr (cdr (cdr op)))))
              (q1 (qid-of (state-layout state) (car c1) (car (cdr c1))))
              (q2 (qid-of (state-layout state) (car c2) (car (cdr c2))))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-ccz* q2 q1 qt 'none 'none 'none)))))
      ;; r — single-qubit reset to |0⟩ (RNG-driven measure + conditional flip).
      ((eq? tag 'r)
       (let* ((tgt (car (cdr op)))
              (qt (qid-of (state-layout state) (car tgt) (car (cdr tgt)))))
         (cons state
               (list (op-spec *kind-r* 'none 'none qt 'none 'none 'none)))))
      (else
       ;; Phase B does NOT emit: neg, r, hmr, bit-invert, bit-store0,
       ;; bit-store1, push-condition, pop-condition, debug-print, or any
       ;; tag-unrecognized form. Naming the tag in our error lets a future
       ;; codegen step add a clause above without guessing what fired.
       (error "emit-ops-bin: walk-op has no clause for tag — extend walk-op or use a decomposing constructor"
              tag)))))

;;; point-add->ops — public walker entry.
;;;
;;; Accepts either a raw circuit vector (as built by make-circuit /
;;; gate-x! etc., before emit-circuit) OR a finalized circuit S-exp.
;;; In either case we extract the registers list & the ops list, then
;;; emit register boilerplate up front + walk the ops.

(define (point-add->ops circuit-form)
  "Flatten a Phase B lumbda circuit into a list of op-spec records ready
   for emit-ops-bin. Handles both the raw circuit-vector form & the
   tagged (circuit ...) S-expression form.

   Delegates the inner walk to lumbda's walk-circuit-ops primitive
   (registered in lumbda.py / c/builtins.c). The Scheme walk-op +
   accumulator pattern paid ~5-9 ms per op in Python tier interpreter
   overhead; the host primitive runs the same dispatch table directly in
   the host language at native loop speed."
  (walk-circuit-ops (extract-registers circuit-form)
                    (extract-ops circuit-form)))

;;; extract-registers / extract-ops — handle both circuit-vector &
;;; (circuit ...) S-expression shapes.

(define (extract-registers form)
  (cond
    ;; vector form — slot 0 = registers (newest first). Reverse to declared order.
    ((vector? form) (reverse (vector-ref form 0)))
    ;; tagged S-exp form — find (registers ...) section.
    ((and (pair? form) (eq? (car form) 'circuit))
     (let loop ((rest (cdr form)))
       (cond
         ((null? rest) '())
         ((and (pair? (car rest)) (eq? (car (car rest)) 'registers))
          (cdr (car rest)))
         (else (loop (cdr rest))))))
    (else (error "emit-ops-bin: unknown circuit form" form))))

(define (extract-ops form)
  (cond
    ((vector? form) (reverse (vector-ref form 3)))
    ((and (pair? form) (eq? (car form) 'circuit))
     (let loop ((rest (cdr form)))
       (cond
         ((null? rest) '())
         ((and (pair? (car rest)) (eq? (car (car rest)) 'ops))
          (cdr (car rest)))
         (else (loop (cdr rest))))))
    (else (error "emit-ops-bin: unknown circuit form" form))))

;;; ── streaming emit — O(1) walker memory ──────────────────────
;;;
;;; Why this exists: accumulator path (point-add->ops → emit-ops-bin)
;;; builds two O(n_ops) intermediates — a Scheme list of 7-element
;;; vectors, then a 56·n_ops-byte string body. At n+1=257 secp256k1
;;; (~15M ops) the list alone overruns 4 GB host RAM. Streaming path
;;; walks the circuit & writes each 56-byte op record directly into an
;;; open file handle, then patches the n_ops header via seek(8) once
;;; the walk completes. RSS during emit stays in the megabytes.
;;;
;;; Design choice — Path A: per-op streaming sink via host primitive.
;;; emit-circuit-to-ops-bin-stream (lumbda.py) does the walk + per-op
;;; pack + buffered file.write in pure Python, then seeks back to
;;; patch n_ops. Picked over Path B (two-pass count) because:
;;;   1. Single walk — count & write share one loop, half the wall time
;;;   2. Python tier supports file.seek on regular files trivially;
;;;      our pipeline never writes ops.bin to a pipe
;;;   3. Existing _walk_circuit_ops dispatch table reuses verbatim —
;;;      byte output is bit-identical to the accumulator path by
;;;      construction.
;;;
;;; Tier compatibility:
;;;   * Python tier: emit-circuit-to-ops-bin-stream primitive (fast).
;;;   * C tier:      needs a primitive port; today the accumulator
;;;                  path still works under VM envelope at small n.
;;;   * asm tier:    accumulator path is r15-unbounded by design;
;;;                  see emit-ops-bin-NOTES.md flag (2). When/if we
;;;                  promote sweep-secp256k1 to asm, port the streaming
;;;                  primitive to asm's I/O surface first.

(define (emit-ops-bin-stream out-path circuit-form)
  "Streaming variant of emit-ops-bin. Walks the circuit & writes ops
   directly to out-path one op at a time — no intermediate Scheme list
   or body-string accumulation. Returns op count written.

   Accepts both raw circuit-vector form & finalized (circuit ...)
   S-expression form."
  (emit-circuit-to-ops-bin-stream
    out-path
    (extract-registers circuit-form)
    (extract-ops circuit-form)))

;;; ── point-add->ops-stream — Scheme-level streaming walker ────
;;;
;;; Calls (emit-one-op-fn op-spec) once per upstream op produced,
;;; never building a full list. Provided for tier-portable callers
;;; that need control over each op (e.g., custom emit format, stats
;;; collection without materialization). Production path
;;; (sweep-secp256k1.lsp) uses emit-ops-bin-stream above for raw
;;; throughput — this entry exists for Scheme-level streaming
;;; pipelines & for cross-tier validation when the host streaming
;;; primitive is unavailable.

(define (point-add->ops-stream circuit-form emit-one-op-fn)
  "Walk circuit-form, invoking (emit-one-op-fn op-spec) for each
   upstream op as it is produced. Returns the count of ops emitted.

   No accumulator: each op-spec is constructed, handed to
   emit-one-op-fn, then becomes garbage before the next op is built.

   Use this when you need per-op processing in Scheme (e.g. stats,
   filtering, custom binary format). For the canonical QECCOPS1
   binary path, prefer emit-ops-bin-stream — it short-circuits to
   the host primitive at 100x+ throughput."
  (let* ((state (state-init))
         (count 0)
         (emit (lambda (op-spec)
                 (emit-one-op-fn op-spec)
                 (set! count (+ count 1)))))
    ;; Boilerplate for declared registers first.
    (let loop ((rest (extract-registers circuit-form)))
      (cond
        ((null? rest) #t)
        (else
         (let* ((rec (car rest))
                (name (car rec))
                (width (car (cdr rec)))
                (base (state-next-q state))
                (reg-id base))
           (set! state (assign-range! state name width reg-id))
           (emit (op-spec *kind-register*
                          'none 'none 'none 'none 'none reg-id))
           (let inner ((i 0))
             (cond
               ((= i width) #t)
               (else
                (emit (op-spec *kind-append*
                               'none 'none (+ base i)
                               'none 'none reg-id))
                (inner (+ i 1)))))
           (loop (cdr rest))))))
    ;; Then ops.
    (let loop ((rest (extract-ops circuit-form)))
      (cond
        ((null? rest) count)
        (else
         (let* ((op (car rest))
                (pair (walk-op state op))
                (new-state (car pair))
                (op-list (cdr pair)))
           (set! state new-state)
           (let inner ((xs op-list))
             (cond
               ((null? xs) #t)
               (else (emit (car xs)) (inner (cdr xs)))))
           (loop (cdr rest))))))))
