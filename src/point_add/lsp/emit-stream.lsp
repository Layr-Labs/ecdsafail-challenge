;;; emit-stream.lsp — Streaming-construction emit pipeline.
;;;
;;; Phase B step 12: drives Phase B primitives (cuccaro!, mod-add!,
;;; mod-mul-solinas!, mod-inv-by-refined!, real-point-add!) with an
;;; emit-fn sink installed on a make-circuit so the gigantic lumbda
;;; (cx ...)/(ccx ...) cons graph that ate 16+ GB at n+1=257 never
;;; materialises. Each gate flows construction → walk-op → op-spec
;;; → 56-byte record → output buffer, then becomes garbage before
;;; the next gate constructor fires.
;;;
;;; Calling shape (mirrors variants-real.lsp's accumulator entry):
;;;
;;;   (emit-real-point-add-stream! variant-id Px Py Qx Qy p n+1 out-path)
;;;
;;; Returns the upstream n_ops count written. Output file format =
;;; QECCOPS1 binary (same as accumulator path).
;;;
;;; Memory profile (estimate at n+1=257, ~15M gates):
;;;   accumulator path: 15M lumbda cons-graph ops ≈ 16+ GB    → OOM
;;;   streaming sink:   per-op walk + bytes-append in chunks  → ~1-2 GB
;;;
;;; Byte-identity gate: tests/unit/test-emit-stream.lsp compares the
;;; streaming output sha256 against the accumulator output sha256 at
;;; n+1 ∈ {5, 9, 18, 32} BEFORE any production-width emit. A mismatch
;;; at any width is a hard stop — refactor has a bug.

(load "lumbda/gates.lsp")
(load "lumbda/emit-ops-bin.lsp")
(load "lumbda/apply-phase.lsp")
(load "lumbda/dialog-fiat-shamir.lsp")
(load "lumbda/mod-arith.lsp")
(load "lumbda/mod-solinas.lsp")
(load "lumbda/mod-inv.lsp")
(load "lumbda/mod-inv-by.lsp")
(load "lumbda/point-add-real.lsp")
(load "lumbda/secp256k1-ref.lsp")
(load "lumbda/lever-variants.lsp")

;;; ── out-bin resolution ───────────────────────────────────────────
;;;
;;; Cells write their .bin to a per-host queue dir that may not match
;;; the legacy /tmp/ecdsa-queue. ECDSA_OUT_BIN env wins; cells call
;;; (default-out-bin) instead of hardcoding a path. Pool sets
;;; ECDSA_OUT_BIN per-cell to $QUEUE_DIR/<tag>.bin. Cells without env
;;; (manual runs from a worktree) get the legacy fallback so they
;;; still emit somewhere predictable.
(define (default-out-bin)
  "Resolve output .bin path from ECDSA_OUT_BIN env, fallback to legacy."
  (or (get-environment-variable "ECDSA_OUT_BIN")
      "/tmp/ecdsa-queue/out.bin"))

;;; ── batch flush threshold ────────────────────────────────────
;;;
;;; Per-batch the sink accumulates op-spec vectors (each ≈ 7 ints).
;;; When batch hits *stream-batch-ops* we hand it to op-specs->bytes
;;; (host primitive — struct.pack + b''.join) → latin-1 chunk →
;;; write-string into a StringOutputPort. Batch is reset; old
;;; op-specs become garbage. Python tier's GC reclaims between
;;; flushes so live RSS stays bounded.
;;;
;;; gates.lsp's gate-x!/gate-cx!/gate-ccx!/alloc!/free! detect the
;;; sink and call it with positional args (tag, refs…) — they DO
;;; NOT build the (cx (reg idx) (reg idx)) lumbda S-exp form when
;;; a sink is installed. That saves 4-7 cons cells per gate at
;;; 15M-gate scale, which is exactly where the OOM lived.

(define *stream-batch-ops* 65536)

;;; ── ancilla pool toggle ──────────────────────────────────────
;;;
;;; *stream-use-pool* — when non-#f, the streaming sink (and the
;;; accumulator walker in emit-ops-bin.lsp when emit-ops-bin honors
;;; it) recycles freed qubit IDs by maintaining a per-width free-list
;;; alongside next-q-box. alloc consults the free-list first; only
;;; extends next-q when no slot of the matching width is available.
;;; free pushes the released (base, width) range onto the free-list.
;;;
;;; This delivers register reuse at the QECCOPS1 emit layer WITHOUT
;;; modifying any Phase B primitive (cuccaro!, mod-add!, mod-mul!,
;;; mod-inv-by-refined!, real-point-add!). Gate counts (Σ Toffoli,
;;; Σ Clifford, n_ops) stay byte-identical; peak qubits drops by
;;; the ratio (cumulative-alloc / max-concurrent-alloc) that the
;;; primitive's well-scoped alloc!/free! discipline produces.
;;;
;;; Default #f so existing sweep-001/002 binaries reproduce
;;; byte-for-byte. emit-real-point-add-stream! flips it on per
;;; call by binding a let around its body — caller-visible flag
;;; for explicit opt-in. Sweep-004 emits pool-enabled artifacts;
;;; older sweeps keep pool-disabled artifacts.
;;;
;;; Soundness: free! in Phase B primitives ALWAYS happens after the
;;; ancilla has been uncomputed back to |0> (sim.lsp enforces this
;;; — see ANCILLA GARBAGE assertion at sim.lsp:192). So recycling a
;;; freed slot is semantically safe: the recycled qubit is |0> when
;;; the next alloc claims it, matching the alloc's |0>-in invariant.

(define *stream-use-pool* #f)

;; *stream-wire-pool* — when #t (under *static-circuit-mode*), internal
;; ancilla registers allocate individual wires from a single flat LIFO
;; wire-pool stored as a vector of physical qubit IDs in `layout`.
;; Eliminates 100% of per-width / contiguous range fragmentation so
;; peak_qubits (hi) == peak_active_qubits identically. Default #f.
(define *stream-wire-pool* #f)

;;; ── allocator-trace sidecar (sweep-032, Dav1d Ticket D) ──────
;;;
;;; When *emit-allocator-trace-path* is a string, every alloc!/free!
;;; the streaming sink processes writes one tab-separated row to that
;;; sidecar file. Reporter (scripts/ecdsa-allocator-report.py) consumes
;;; the TSV & decomposes peak_qubits into width buckets / longest-lived
;;; registers / never-recycled one-shots / borrowed buckets. Surfaces
;;; the structure behind the single "peak qubits = N" number we have
;;; carried since sweep-004.
;;;
;;; Sidecar TSV columns (one header row written at sink construction):
;;;   op_seq    monotonic post-flush op counter at time of event
;;;   event     "alloc" | "free"
;;;   name      register name as passed to alloc!/free!
;;;   width     width in qubits
;;;   base      starting qubit id (alloc) | -1 (free; resolve via name)
;;;   reg_id    monotonic register-id when pool ON; = base when OFF
;;;   recycled  1 if pool served the alloc from free-list else 0
;;;   next_q    next-q-box value AFTER this event
;;;   pool_w    count of free-list slots of THIS width AFTER event
;;;   alloc_seq op_seq of matching alloc (free events only; -1 else)
;;;
;;; Default #f → zero overhead (one extra branch per alloc/free, off the
;;; per-gate hot path). Flag is honored at make-stream-sink time so a
;;; single emit-real-point-add-stream! call captures the entire allocation
;;; history through one sidecar file.

(define *emit-allocator-trace-path* #f)

;;; ── sweep-065 aggressive fold flag ───────────────────────────
;;;
;;; *allocator-aggressive-fold* — when #t (AND *stream-use-pool* also
;;; #t), the per-width LIFO pool is augmented by a coalescing
;;; range-pool. Adjacent freed slots merge into larger contiguous
;;; ranges. Acquire walks both the exact-width LIFO bucket FIRST
;;; (cheap O(1), preserves cache-friendly LIFO ordering) and falls
;;; back to scanning the range-pool for any range ≥ requested width.
;;; A larger range is carved: low W qubits hand out, leftover tail
;;; (width = range.width - W) returns to the range-pool.
;;;
;;; Why: sweep-065 trace of champion (laneB-deeper i120-m36) shows
;;; peak qubits = 4,749 but max-concurrent-live-widths = 3,464 — a
;;; 1,285-qubit gap is pure fragmentation headroom. The width-512
;;; sb-tmp-ext + width-513 sb-xfull registers each extend next-q
;;; even when six freed width-257 slots sit adjacent in the pool
;;; (1544/1801/2058/2315 contig + 3210/3467 contig). Coalescing
;;; resolves the request from the freed range, never extending
;;; next-q. Predicted shave: 1,025 qubits (the gap between peak and
;;; max-live-concurrent, minus header reservations).
;;;
;;; Default #f → zero change in qubit IDs vs sweep-001..sweep-064.
;;; Production .bin files reproduce byte-for-byte with flag OFF.
;;; Caller (emit-real-point-add-stream!) does NOT auto-flip the
;;; flag — sweep cells opt in via (set! *allocator-aggressive-fold*
;;; #t) so we can ladder the lever explicitly per emit.

(define *allocator-aggressive-fold* #f)

;;; ── agC vector B slot-shrink flag ────────────────────────────
;;;
;;; *allocator-slot-shrink-on-narrow* — when #t (AND *stream-use-pool*
;;; also #t), the per-width LIFO bucket gains a "shrink-on-narrow"
;;; fallback. When the exact-width bucket misses for an alloc of
;;; width A, we scan ALL pool buckets for the smallest bucket whose
;;; key width W satisfies A ≤ W/2 (i.e. the request fits in half or
;;; less of the candidate slot). We pop one slot, hand the alloc the
;;; low A qubits, & return the high (W - A) qubits to the pool's
;;; (W - A)-bucket via pool-release!.
;;;
;;; Why: agC qubit-attack trace (/tmp/agC-rawpa-trace.tsv) shows a
;;; width-1 g0 alloc landing on a width-257 freed slot, leaving 256
;;; qubits dormant for ~6.22M ops because no width-257 ask arrives
;;; before width-256 g2 finally claims the tail. With LIFO-only mode
;;; that 256-wide tail never goes back into circulation. Shrink-on-
;;; narrow puts the tail back in the (W - A)-bucket so later narrow
;;; asks reuse it.
;;;
;;; Interaction with *allocator-aggressive-fold*: range-pool already
;;; carves tails via best-fit, so when both flags are #t the LIFO
;;; bucket is the FIRST path. If exact-width LIFO misses, the shrink
;;; path runs BEFORE the range-pool scan — meaning a single narrow
;;; ask can shrink a wide bucket entry instead of falling to fold.
;;; The tail re-enters the LIFO pool (not range-pool) to keep the
;;; carve-vs-fold layers cleanly separated.
;;;
;;; Default #f → zero behavior change. Existing champions reproduce
;;; byte-identically with the flag off.

(define *allocator-slot-shrink-on-narrow* #f)

;;; ── *red-tmp-borrowed* — agC Vector C ────────────────────────────
;;;
;;; red-tmp (width n+1 = 257) is the persistent modular-reduction
;;; scratch threaded through real-point-add!'s scratch suite. Trace
;;; replay (qubit-attack-plan.md Vector C) shows red-tmp lives op
;;; 1294..emit-end while its concurrent siblings (lam, dialog-log,
;;; q1-tmp, q1-u, q1-app-mask) all live too — peak 2830 qubits.
;;;
;;; Under *dgcd-raw-pa-architecture* the lam register is allocated
;;; for backward-compat but never touched (dgcd-raw-pa.lsp:1428
;;; documents "lam-reg UNUSED in raw-pa path — the dialog-log
;;; subsumes the slope λ"). lam therefore stays |0> the entire emit
;;; and its 257-wide slot is dead weight.
;;;
;;; When this flag is #t, we skip the dedicated red-tmp allocation
;;; and thread 'lam as the red-tmp-reg argument into real-point-add!.
;;; Net effect: one fewer 257-wide register opened. Same gate
;;; sequence — red-tmp's lifetime semantics (forever-|0>-when-not-in-
;;; mod-reduce!) are identical to lam's lifetime under raw-pa
;;; (forever-|0>). Projected -257 qubits, zero Toffoli delta.
;;;
;;; SAFETY: only valid when *dgcd-raw-pa-architecture* is #t.
;;; With the architecture flag off, the legacy 12-step path uses
;;; lam to hold the slope λ — borrowing would clobber it. Cell
;;; must set both flags; emit-stream.lsp does not enforce the
;;; coupling (no flag-pair guards in current substrate; doctrine
;;; reducer should add one if this lands).
;;;
;;; Default #f → byte-identical to pre-port master.

(define *red-tmp-borrowed* #f)

;;; ── *emit-stream-skip-lam-under-rawpa* — eliminate idle lam ──────
;;;
;;; Under *dgcd-raw-pa-architecture* #t, the lam register is allocated
;;; for legacy compat but never touched — dgcd-raw-pa! subsumes the
;;; slope λ inside its dialog-log (dgcd-raw-pa.lsp:1498 documents
;;; "lam-reg UNUSED in raw-pa path"). real-point-add! receives 'lam
;;; as a positional arg & does not reference it on the raw-pa branch
;;; (point-add-real.lsp:284-291 — only red-tmp-reg threads into
;;; dgcd-raw-pa!).
;;;
;;; When this flag is #t AND *dgcd-raw-pa-architecture* is #t AND
;;; *red-tmp-borrowed* is #f, we skip (alloc! c 'lam n+1) entirely.
;;; real-point-add! still receives 'lam as a register name — it just
;;; never dispatches on it, so the unallocated name is harmless on
;;; the raw-pa branch. Saves 257 qubits.
;;;
;;; SAFETY GUARD: when *red-tmp-borrowed* is #t, lam's slot IS in
;;; use as red-tmp's storage (vecC aliasing). Eliminating lam alloc
;;; would un-back red-tmp. The conjunction (red-tmp-borrowed AND
;;; skip-lam) is rejected — lam alloc proceeds regardless of this
;;; flag when red-tmp-borrowed is on.
;;;
;;; Default #f → byte-identical to pre-port master.

(define *emit-stream-skip-lam-under-rawpa* #f)

;;; *flag-borrow-tmp-top* — when #t, the outer mod-add/mod-sub/mod-double
;;; flag ancilla is borrowed from tmp[n] (the very top bit of tmp, qubit
;;; index n+1-1 = n at width n+1) instead of allocating a dedicated 'flag
;;; register. Vorticity analysis on champion abl-tmpadd-redtmp showed
;;; flag = qubit 772 lives in isolation (1-qubit register, never CCX_tgt)
;;; while tmp[n] sits at qubit 771 with only 390 touches — tmp's TOP
;;; bit is structurally idle because cuccaro-add-fast-borrowed! consumes
;;; only n-1 carries (tmp[0..n-2]).
;;;
;;; Aliasing flag onto tmp[n]:
;;;   - tmp[n] is |0> on entry to every mod-add/sub/double (tmp's contract)
;;;   - flag is |0> on entry to step 3 and |0> on exit from step 8
;;;   - csub-const at step 5 uses tmp[0..n-1] as scratch — tmp[n] untouched
;;;   - cmp-lt-into-fast at step 8 uses tmp[0..n-1] as carries — tmp[n] untouched
;;;   So the sharing is safe under standard mod-add!. Pseudo-Mersenne body
;;;   reuses acc[n] as its overflow ancilla so the share is moot there.
;;;
;;; Saves 1 qubit per circuit (1802 → 1801 on champion shape) at zero
;;; Toffoli cost — the flag's emit gates redirect to tmp[n] verbatim.
;;;
;;; Default #f → byte-identical to pre-port master. Opt-in per cell.

(define *flag-borrow-tmp-top* #f)

;;; *cmp-scratch-borrow-tmp-top* — when #t, dgcd-raw-pa!'s 1-qubit
;;; cmp-scratch ancilla is aliased onto tmp[n] (= flag-reg under
;;; *flag-borrow-tmp-top*) instead of allocating a fresh single qubit.
;;; Vorticity audit (2026-06-13) on champion abl-tmpadd-redtmp showed
;;; the post-fb-borrow champion still allocs cmp-scratch (gensym
;;; 'rawpa-cmp) at dgcd-raw-pa.lsp:1897 → q1800 in the 1801-qubit
;;; champion bin, never CCX_tgt at a per-Toffoli rate (only used as
;;; flag-target by dgcd-cmp-gt-into! inside dgcd-raw-tobitvector-steps!).
;;;
;;; Lifetime audit (dgcd-raw-pa.lsp:1888-2027):
;;;
;;;   cmp-scratch's LIVE-RANGE (alloc line 1897 → free lines 1922 /
;;;   1950 / 1975 / 1993 / 2027) spans the entire 5-phase body.
;;;
;;;   But cmp-scratch is GATE-USED only by:
;;;     - dgcd-raw-tobitvector-steps! (forward + reverse) inside
;;;       Phase 1 (quotient) and Phase 4 (ipmul), as the flag arg of
;;;       dgcd-cmp-gt-into! (the per-step branch_bits comparator).
;;;     - The cmp-gt-into! pair is self-inverse — cmp-scratch returns
;;;       to |0> after each step inside tobitvector-steps.
;;;
;;;   The OTHER phases (2, 3, 5) hold cmp-scratch but do NOT touch
;;;   its qubit — they fire round84 + mod-sub-const + mod-neg-inplace
;;;   + mod-add-const, none of which take cmp-scratch as an arg.
;;;   During those phases the qubit at tmp[n] IS touched (it's
;;;   flag-reg[flag-idx] when *flag-borrow-tmp-top* is on) — but
;;;   each mod-add/sub/double fence restores tmp[n] to |0> on exit
;;;   (the flag-borrow doctrine's central invariant). So cmp-scratch
;;;   sees a |0> qubit on entry to the next tobitvector-steps call.
;;;
;;;   Inside tobitvector-steps, the controlled-sub-selected /
;;;   controlled-add-selected calls (the subtract phase) do NOT use
;;;   flag-reg (their signature takes cin-reg + u-masked-name only).
;;;   So during the comparator phase cmp-scratch is the sole user of
;;;   tmp[n]; during the subtract phase neither cmp-scratch nor
;;;   flag-reg gates fire on tmp[n].
;;;
;;; Conclusion: cmp-scratch and flag-reg are GATE-DISJOINT at every
;;; instant. Aliasing them onto a shared qubit (tmp[n]) is safe
;;; IFF *flag-borrow-tmp-top* is also #t (so the alias target is
;;; the same physical qubit). When *flag-borrow-tmp-top* is #f,
;;; this flag is silently ignored — cmp-scratch alloc proceeds as
;;; baseline. Hard-require flag-borrow-tmp-top to avoid landing
;;; on an unrelated dense lane.
;;;
;;; Saves 1 qubit per circuit (1801 → 1800 on champion shape) at
;;; zero Toffoli cost. The cmp-gt-into! emit gates redirect to
;;; tmp[n] verbatim via the cmp-scratch symbol → tmp-reg rename.
;;;
;;; Default #f → byte-identical to pre-port master. Opt-in per cell.

(define *cmp-scratch-borrow-tmp-top* #f)

;;; *r84-pad-skip* — when #t, the r84-pad 1-qubit ancilla in
;;; dgcd-raw-pa.lsp's Phase 5 squaring-sub-from-acc-* branches is
;;; declared as a symbol but NOT alloc'd. Source-code audit (2026-06-12
;;; vorticity sweep) found pad-reg is threaded as a parameter through
;;; ~30 squaring-* helpers but never referenced via gate-x!/cx!/ccx!
;;; in any leaf body. squaring.lsp:99-102 comment describes pad-reg's
;;; intended use as "row-padded = row[0..width-1] then pad-reg[0]"
;;; via "pad-fused logical layout" — but the actual cuccaro-add-fast!
;;; call at line 103 just passes (+ width 1) bits of row-reg, treating
;;; row-reg[width] as the pad bit. round84-shift-loop-once! docstring
;;; at line 729 says "removed unused pad-name alloc" confirming this
;;; class of vestige.
;;;
;;; Skipping the alloc saves 1 qubit at zero Toffoli cost (the
;;; allocated qubit is never touched by any emitted gate).
;;;
;;; Default #f → byte-identical to pre-port master. Opt-in per cell.

(define *r84-pad-skip* #f)

;;; ── *allocator-base-hint-enabled* — caller-suggested placement ───
;;;
;;; When #t (AND *stream-use-pool* AND *allocator-aggressive-fold*
;;; also #t), the allocator honors an optional caller-supplied
;;; hint-base argument on alloc!. Callers thread hint-base via the
;;; sink's alloc tag (slot `c`); when the hint slot is integer-valued
;;; AND the requested base..base+width window sits entirely inside a
;;; range-pool free range, the allocator carves exactly that window.
;;; When the hint is #f, integer-not-fit, or the flag is off, the
;;; allocator falls back to the default best-fit-then-extend chain.
;;;
;;; Why: vorticity audit #3 (2026-06-14) confirmed q1543..q1799
;;; (256 qubits, rawpa-q1-app-mask-step0) is GENUINELY DEAD but
;;; unreachable via flag flips — the aggressive-fold cycle picks the
;;; lowest free range (base=1543) even when a free range at q1287
;;; would absorb the alloc. Four prior flag-port attempts
;;; (r84-ctrl-copy-borrow, share-trio, share-mask-name×2) all NO-OP
;;; for the same reason: name-keyed alias flags cannot reach this
;;; lane. Direct base-hint at the callsite IS the override.
;;;
;;; Default #f → byte-identical to pre-port master. When OFF, ALL
;;; hint args from alloc! are IGNORED. The flag is gated AT
;;; sink-construction time (use-base-hint captured in closure
;;; locals) so a mid-emit set! cannot race in-flight allocs.
;;;
;;; Reducer: tests/sweep-doctrine/test-allocator-base-hint.lsp.

(define *allocator-base-hint-enabled* #f)

;;; *r84-ctrl-copy-borrow-dialog-log* — when #t, the n-qubit `r84-ctrl-copy`
;;; register inside squaring-sub-from-acc-walk-controls-lowq! is borrowed
;;; from a CALLER-ALLOCATED slot rather than alloc'd internally. Vorticity
;;; audit (2026-06-13) on the 1800q cmp-scratch-borrow champion found
;;; q1542..q1798 (the 257-qubit ctrl-copy region) sat at 29 touches/qubit —
;;; effectively dead headroom — while Phase 1's dialog-log slot
;;; (q1029..q1286, width 258) had just been freed at end of Phase 1
;;; (dgcd-raw-pa.lsp:1631) before Phase 2's xtail call.
;;;
;;; Lifetime audit (dgcd-raw-pa.lsp:1877-2027):
;;;
;;;   Phase 1: dgcd-raw-quotient! allocs dialog-log internally + frees it
;;;            internally before returning to dgcd-raw-pa!.
;;;   Phase 2: round84-emit-fused-square-xtail! → walk-controls-lowq!
;;;            (line 1772) allocs r84-ctrl-copy (width n=256) AFTER Phase 1's
;;;            return. Sequential phases, non-overlapping lifetimes.
;;;
;;; Under *allocator-aggressive-fold*, the range-pool best-fit serves the
;;; ctrl-copy ask from Phase 1's just-freed 258-wide slot — the 2-qubit
;;; tail returns to the range-pool. Net peak qubits drop by n = 256 because
;;; ctrl-copy stops extending next-q past Phase 1's high-water mark.
;;;
;;; Implementation:
;;;   - walk-controls-lowq! checks the flag. When ON, skips the alloc + free
;;;     of ctrl-copy-name. Caller (dgcd-raw-pa!) is responsible for the
;;;     lifecycle — alloc immediately before Phase 2, free immediately after.
;;;   - dgcd-raw-pa! Phase 2 prologue: when flag ON, alloc 'rawpa-ctrl-copy
;;;     (width n = n+1 - 1) into the pool. After Phase 2 free!. ctrl-copy
;;;     enters |0> (fresh alloc from pool), exits |0> via walk-controls'
;;;     self-inverse CX clear (line 2763-2766 squaring.lsp).
;;;
;;; Default #f → byte-identical to pre-port master. Opt-in per cell.

(define *r84-ctrl-copy-borrow-dialog-log* #f)

;;; ── per-width free-list helpers ──────────────────────────────
;;;
;;; pool is a hash-table keyed by width → list of freed base IDs.
;;; pool-acquire pops the freshest base for the requested width or
;;; #f if none. pool-release pushes the freed base into the bucket.
;;; Bucket order is LIFO for cache-friendliness (most-recently-freed
;;; gets the next alloc → smaller working-set of distinct qubit IDs).
;;; The peak qubits an upstream emit reports equals next-q at the
;;; tail of the run — only matters that next-q does NOT grow when
;;; pool serves the request.

(define (pool-acquire pool width)
  "Pop one freed base of exactly `width`. Return #f if no bucket
   or empty bucket. Mutates pool in place when a base pops."
  (cond
    ((not (hash-table-exists? pool width)) #f)
    (else
     (let ((bucket (hash-table-ref pool width)))
       (cond
         ((null? bucket) #f)
         (else
          (let ((base (car bucket)))
            (hash-table-set! pool width (cdr bucket))
            base)))))))

(define (pool-release! pool base width)
  "Push base onto width's bucket. Creates bucket if absent."
  (let ((bucket (cond
                  ((hash-table-exists? pool width)
                   (hash-table-ref pool width))
                  (else '()))))
    (hash-table-set! pool width (cons base bucket))))

(define (pool-acquire-specific! pool base width)
  "Remove and return `base` from `pool`'s `width` bucket if present; else #f.
   Used by stream-reacquire-vec! when *stream-use-pool* is #t and
   *allocator-aggressive-fold* is #f."
  (cond
    ((not (hash-table-exists? pool width)) #f)
    (else
     (let loop ((rest (hash-table-ref pool width)) (acc '()))
       (cond
         ((null? rest) #f)
         ((= (car rest) base)
          (hash-table-set! pool width (append (reverse acc) (cdr rest)))
          base)
         (else
          (loop (cdr rest) (cons (car rest) acc))))))))

;;; ── agC vector B slot-shrink helper ──────────────────────────
;;;
;;; pool-acquire-shrink — scan pool buckets for the smallest key
;;; width W with at least one non-empty bucket AND W ≥ 2·want. Pop
;;; one slot, return the low `want` qubits to caller, push the high
;;; (W - want) qubits back to pool via pool-release!. Returns the
;;; carved base, or #f when no candidate bucket exists.
;;;
;;; Best-fit minimises tail fragmentation — picking the smallest
;;; W ≥ 2·want keeps wider slots intact for future wide asks.

(define (pool-acquire-shrink pool want)
  "Best-fit slot-shrink: find smallest pool bucket of width W ≥ 2·want
   with at least one slot, pop it, push (W - want)-wide tail back."
  (let* ((threshold (* want 2))
         (keys (hash-table-keys pool)))
    (let loop ((rest keys) (best-w #f))
      (cond
        ((null? rest)
         (cond
           ((not best-w) #f)
           (else
            (let* ((bucket (hash-table-ref pool best-w))
                   (base   (car bucket)))
              (hash-table-set! pool best-w (cdr bucket))
              (pool-release! pool (+ base want) (- best-w want))
              base))))
        (else
         (let ((k (car rest)))
           (cond
             ((< k threshold) (loop (cdr rest) best-w))
             ((null? (hash-table-ref pool k)) (loop (cdr rest) best-w))
             ((not best-w) (loop (cdr rest) k))
             ((< k best-w) (loop (cdr rest) k))
             (else (loop (cdr rest) best-w)))))))))

;;; ── sweep-065 range-pool helpers (aggressive fold) ───────────
;;;
;;; range-pool — list of (base . width) pairs sorted ASCENDING by
;;; base. Invariant: no two ranges overlap or touch (adjacency is
;;; eagerly merged on release). Empty pool = '().
;;;
;;; Operations:
;;;   range-pool-insert  — insert (base . width); merge with left
;;;                        and/or right neighbor when adjacent.
;;;   range-pool-acquire — scan list, find smallest range with
;;;                        width >= requested. Carve low W qubits;
;;;                        return carved base + updated pool list.
;;;
;;; Complexity: O(N) per operation where N = current distinct
;;; ranges in pool. In practice N stays tiny (< 30 in champion
;;; trace) because adjacency-merge keeps ranges large. The naive
;;; per-width LIFO is O(1) per op but cannot capture cross-width
;;; reuse, which is the whole point here.

(define (range-pool-insert ranges base width)
  "Insert (base . width) into ascending-base-sorted ranges, merging
   adjacent neighbors. Returns new list. Pure functional — no
   in-place mutation; caller assigns result back to its slot.

   Adjacency rule: two ranges (b1 . w1) and (b2 . w2) merge iff
   b1 + w1 == b2 (i.e. they share an exact boundary). Sweep-065
   relies on this: width-257 freed at base 1544 next to width-257
   freed at base 1801 collapses to one width-514 range at 1544."
  (let loop ((rest ranges) (acc '()) (cur-base base) (cur-width width))
    (cond
      ;; Reached end — append current range to accumulator, reverse.
      ((null? rest)
       (reverse (cons (cons cur-base cur-width) acc)))
      (else
       (let* ((r        (car rest))
              (r-base   (car r))
              (r-width  (cdr r))
              (r-end    (+ r-base r-width))
              (cur-end  (+ cur-base cur-width)))
         (cond
           ;; r is entirely below cur and NOT adjacent → keep r, advance.
           ((< r-end cur-base)
            (loop (cdr rest) (cons r acc) cur-base cur-width))
           ;; r ends exactly at cur-base → merge r into cur (left-merge).
           ((= r-end cur-base)
            (loop (cdr rest) acc r-base (+ r-width cur-width)))
           ;; cur ends exactly at r-base → merge r into cur (right-merge).
           ((= cur-end r-base)
            (loop (cdr rest) acc cur-base (+ cur-width r-width)))
           ;; r is entirely above cur and NOT adjacent → splice cur
           ;; before r, append remaining tail.
           ((> r-base cur-end)
            (append (reverse acc)
                    (cons (cons cur-base cur-width) rest)))
           ;; Overlap — invariant violation. Caller bug.
           (else
            (error "range-pool-insert: overlapping range"
                   (list 'inserting (cons cur-base cur-width)
                         'collides-with r)))))))))

(define (range-pool-find-best ranges width)
  "First pass: scan ranges for smallest range whose width >= requested.
   Returns (base . width) of best match or #f if none. Best-fit minimises
   tail fragmentation — a width-512 request takes from a width-514 range
   (tail 2) over a width-1024 range (tail 512)."
  (let loop ((rest ranges) (best #f))
    (cond
      ((null? rest) best)
      (else
       (let* ((r       (car rest))
              (r-width (cdr r)))
         (cond
           ((< r-width width)
            (loop (cdr rest) best))
           ((not best)
            (loop (cdr rest) r))
           ((< r-width (cdr best))
            (loop (cdr rest) r))
           (else
            (loop (cdr rest) best))))))))

(define (range-pool-remove ranges target)
  "Second pass: copy ranges, removing the single (eq?) match for target.
   Returns new list with target's entry replaced by leftover tail range
   when tail-width > 0, or fully removed when tail-width == 0."
  (let loop ((rest ranges) (acc '()))
    (cond
      ((null? rest) (reverse acc))
      ((eq? (car rest) target)
       (append (reverse acc) (cdr rest)))
      (else
       (loop (cdr rest) (cons (car rest) acc))))))

(define (range-pool-acquire ranges width)
  "Acquire a width-W slot from ranges via best-fit. Returns
   (list new-ranges acquired-base) on success, or #f when no range
   has capacity. Carves low W qubits off the matched range; the
   tail (width - W) re-inserts in-place to preserve ascending-base
   sort.

   We DO call range-pool-insert on the tail so adjacency invariants
   hold — though by construction the tail can never be adjacent to
   another existing range (the matched range was already maximally
   merged). Inserting via the helper keeps invariants symmetric
   with release-path code; the helper short-circuits when no merge
   candidate appears."
  (let ((best (range-pool-find-best ranges width)))
    (cond
      ((not best) #f)
      (else
       (let* ((b-base   (car best))
              (b-width  (cdr best))
              (tail     (- b-width width))
              (without  (range-pool-remove ranges best)))
         (cond
           ((= tail 0)
            (list without b-base))
           (else
            (list (range-pool-insert without (+ b-base width) tail)
                  b-base))))))))

;;; ── range-pool-acquire-at-base ─ caller-hinted carve ─────────
;;;
;;; Scan ranges for the one that fully contains hint-base..hint-base+width.
;;; Carve exactly that window; the head (hint-base - r-base) qubits and
;;; the tail (r-end - hint-base - width) qubits re-insert. Returns
;;; (list new-ranges hint-base) on success, or #f when no range fully
;;; contains the requested window. Pure functional — input ranges
;;; unchanged on miss.
;;;
;;; Used by *allocator-base-hint-enabled* fast-path. By construction
;;; the head + tail re-inserts cannot collide with the original
;;; matched range (which we just removed); range-pool-insert handles
;;; any adjacency merges with OTHER existing ranges symmetrically.

(define (range-pool-acquire-at-base ranges hint-base width)
  "Carve exactly hint-base..hint-base+width from ranges. Return
   (list new-ranges hint-base) if some range fully contains the
   window; otherwise #f."
  (let ((want-end (+ hint-base width)))
    (let loop ((rest ranges))
      (cond
        ((null? rest) #f)
        (else
         (let* ((r       (car rest))
                (r-base  (car r))
                (r-width (cdr r))
                (r-end   (+ r-base r-width)))
           (cond
             ((and (<= r-base hint-base) (<= want-end r-end))
              (let* ((head-w   (- hint-base r-base))
                     (tail-w   (- r-end want-end))
                     (without  (range-pool-remove ranges r))
                     (with-head (cond
                                  ((> head-w 0)
                                   (range-pool-insert without r-base head-w))
                                  (else without)))
                     (final    (cond
                                  ((> tail-w 0)
                                   (range-pool-insert with-head
                                                      want-end tail-w))
                                  (else with-head))))
                (list final hint-base)))
             (else (loop (cdr rest))))))))))

;;; ── range-pool-acquire-at-base-with-headroom ─ extend by deficit ─
;;;
;;; Same as range-pool-acquire-at-base BUT also handles the case where
;;; the hint window partially overflows a pool range INTO unallocated
;;; headroom. Required because lumbda's mask-name alloc widths diverge
;;; between fwd-mask (= n) and app-mask (= n+1), so the pool range
;;; left behind by fwd-mask-step128's free is exactly 1-qubit short
;;; of containing app-mask-step0's hint window.
;;;
;;; Safety guard: the range's HIGH end (r-base + r-width) must equal
;;; next-q. This pins the range as the topmost-currently-pooled lane
;;; AND proves the qubits just past it (r-end..next-q+deficit) are
;;; unallocated headroom — never owned by any live register.
;;;
;;; Returns:
;;;   (list new-ranges hint-base new-next-q) on success, where
;;;     new-next-q = max(next-q, hint-base + width). Caller updates
;;;     next-q-box only when new-next-q > next-q.
;;;   #f when no range matches & no safe extension applies.
;;;
;;; The carved range disappears from pool (head if any re-inserts);
;;; the deficit qubits past r-end consume from headroom (next-q grows
;;; by exactly deficit).
;;;
;;; Disabled (returns #f) when the deficit > deficit-cap. deficit-cap
;;; bounds the headroom we'll consume per honored hint — without it
;;; a malformed hint could grow next-q unbounded.

(define (range-pool-acquire-at-base-with-headroom
          ranges hint-base width next-q deficit-cap)
  "Carve hint-base..hint-base+width from a range that the hint mostly
   fits, allowing up to deficit-cap qubits to spill into headroom past
   the range's end. Safety: spill is allowed only when the range's end
   equals next-q. Returns (list new-ranges hint-base new-next-q) or #f."
  (let ((want-end (+ hint-base width)))
    (let loop ((rest ranges))
      (cond
        ((null? rest) #f)
        (else
         (let* ((r       (car rest))
                (r-base  (car r))
                (r-width (cdr r))
                (r-end   (+ r-base r-width)))
           (cond
             ;; Pure fit — degenerates to the no-headroom variant.
             ((and (<= r-base hint-base) (<= want-end r-end))
              (let* ((head-w   (- hint-base r-base))
                     (tail-w   (- r-end want-end))
                     (without  (range-pool-remove ranges r))
                     (with-head (cond
                                  ((> head-w 0)
                                   (range-pool-insert without r-base head-w))
                                  (else without)))
                     (final    (cond
                                  ((> tail-w 0)
                                   (range-pool-insert with-head
                                                      want-end tail-w))
                                  (else with-head))))
                (list final hint-base next-q)))
             ;; Deficit fit — hint starts inside r, extends past r-end
             ;; into headroom by (want-end - r-end). Safe when r-end
             ;; equals next-q (no live qubits between r-end and next-q)
             ;; AND deficit fits the cap.
             ((and (<= r-base hint-base)
                   (< r-end want-end)
                   (= r-end next-q)
                   (<= (- want-end r-end) deficit-cap))
              (let* ((deficit  (- want-end r-end))
                     (head-w   (- hint-base r-base))
                     (without  (range-pool-remove ranges r))
                     (with-head (cond
                                  ((> head-w 0)
                                   (range-pool-insert without r-base head-w))
                                  (else without))))
                (list with-head hint-base (+ next-q deficit))))
             (else (loop (cdr rest))))))))))

;;; Headroom deficit cap. Hint windows that would consume more than
;;; this many qubits past the pool range's end get rejected. Default
;;; 8 chosen to cover the n+1 vs n off-by-one (deficit=1 in champion)
;;; with margin, while bounding accidental growth. Tunable per cell
;;; via (set! *allocator-base-hint-deficit-cap* N).

(define *allocator-base-hint-deficit-cap* 8)

;;; ── count-only dry-run, C-sink adapter, & per-phase telemetry ──
;;;
;;; *stream-count-only* — when #t, make-stream-sink tracks exact qubit
;;; allocation/pooling, peak active qubits, high-water next-q, total ops,
;;; and per-kind op counts (Toffoli/CCX/CCZ/HMR/R/CX/CZ/X/Z) plus
;;; per-phase telemetry WITHOUT allocating op-spec vectors, calling
;;; op-specs->bytes, or writing ops.bin to disk. Default #f.
;;;
;;; *stream-use-c-sink* — optional adapter for the native C emitter
;;; (circuit-stream-open! / circuit-stream-emit! / circuit-stream-close!
;;; in lumbda/c/builtins.c). When #t (and *stream-count-only* is #f),
;;; emit-real-point-add-stream! opens a native C stream in format
;;; *stream-c-sink-format* ('ops1 or 'ops2) and pushes ops straight to C
;;; with zero Scheme op-spec vector or batch allocation. Default #f.

(define *stream-count-only*    #f)
(define *stream-use-c-sink*    #f)
(define *stream-c-sink-format* 'ops1)

;;; Active sink telemetry hooks: #f when no streaming sink is active,
;;; else (list enter-fn leave-fn report-fn). *last-stream-stats* holds
;;; the final report alist from the most recently flushed/closed sink.
(define *active-stream-telemetry* #f)
(define *last-stream-stats*       #f)

(define (stream-reacquire-vec! c name . width-rest)
  "Clean Bennett terminal reuse: re-acquire a previously freed register
   (mirroring ecdsafail-challenge's b.reacquire_vec). Thin alias for
   gate-reacquire-vec!."
  (cond
    ((null? width-rest) (gate-reacquire-vec! c name))
    (else (gate-reacquire-vec! c name (car width-rest)))))

(define (stream-phase-enter! phase-name)
  "Begin a named telemetry phase on the active streaming sink.
   Safe no-op when no streaming sink is active (e.g. sim.lsp mode)."
  (when *active-stream-telemetry*
    ((car *active-stream-telemetry*) phase-name)))

(define (stream-phase-leave! . name-rest)
  "Close the innermost telemetry phase on the active streaming sink and
   return its resource-summary alist. Safe no-op (#f) when no sink is
   active."
  (cond
    (*active-stream-telemetry*
     ((car (cdr *active-stream-telemetry*))))
    (else #f)))

(define (stream-phase-report)
  "Return the resource & per-phase telemetry alist for the active
   streaming sink, or *last-stream-stats* if called after emit completes."
  (cond
    (*active-stream-telemetry*
     ((car (cdr (cdr *active-stream-telemetry*)))))
    (else *last-stream-stats*)))

(define (stream-print-phase-report . report-rest)
  "Pretty-print a stream-phase-report summary + per-phase table."
  (let ((rep (cond ((null? report-rest) (stream-phase-report))
                   (else (car report-rest)))))
    (cond
      ((not rep)
       (display "stream-phase-report: no report available") (newline))
      (else
       (display "=== Stream Telemetry ===") (newline)
       (display "  count_only:         ") (display (cdr (assq 'count-only rep))) (newline)
       (display "  total_ops:          ") (display (cdr (assq 'total-ops rep))) (newline)
       (display "  toffoli (ccx+ccz):  ") (display (cdr (assq 'toffoli rep)))
       (display " (ccx=") (display (cdr (assq 'ccx rep)))
       (display " ccz=") (display (cdr (assq 'ccz rep))) (display ")") (newline)
       (display "  hmr / r:            ") (display (cdr (assq 'hmr rep)))
       (display " / ") (display (cdr (assq 'r rep))) (newline)
       (display "  peak_qubits (hi):   ") (display (cdr (assq 'peak-qubits rep))) (newline)
       (display "  peak_active_qubits: ") (display (cdr (assq 'peak-active-qubits rep)))
       (display " @ phase=") (display (cdr (assq 'peak-phase rep)))
       (display " op=") (display (cdr (assq 'peak-ops-idx rep))) (newline)
       (display "  active_qubits_end:  ") (display (cdr (assq 'active-qubits rep))) (newline)
       (let ((phases (cdr (assq 'phases rep))))
         (when (pair? phases)
           (display "  --- Phases ---") (newline)
           (let loop ((ps phases))
             (when (pair? ps)
               (let ((r (car ps)))
                 (display "  ")
                 (display (cdr (assq 'phase r)))
                 (display ": ops=") (display (cdr (assq 'ops r)))
                 (display " tof=") (display (cdr (assq 'toffoli r)))
                 (display " hmr=") (display (cdr (assq 'hmr r)))
                 (display " active=") (display (cdr (assq 'entry-active-q r)))
                 (display "->") (display (cdr (assq 'exit-active-q r)))
                 (display " peak_act=") (display (cdr (assq 'peak-active-q r)))
                 (display " peak_hi=") (display (cdr (assq 'peak-next-q r)))
                 (newline))
               (loop (cdr ps))))))))))

;;; ── streaming-sink closure constructor ───────────────────────
;;;
;;; We can't reuse walk-circuit-ops directly because it builds &
;;; resets layout per call. Instead we walk each lumbda op into an
;;; op-spec via a small inline dispatch that mirrors walk-op but
;;; stays inside the closure for max throughput.

(define (make-stream-sink out-port-box)
  "Build the closure suite installed on circ-emit-fn for a streaming
   build. Returns a list:
     (sink flush-fn count-fn emit-register-fn close-trace-fn
      emit-register-bits-fn report-fn)

   Supports three output modes:
     1. count-only (*stream-count-only* #t): zero op-spec vector allocs,
        zero op-specs->bytes, zero disk I/O; exact qubit & op telemetry.
     2. C-sink (out-port-box holds (c-stream . id)): streams straight to
        lumbda's native circuit-stream-emit! with zero Scheme batching.
     3. Default binary port: batches op-specs into op-specs->bytes chunks
        and streams to out-port."
  (let* ((layout       (make-hash-table))
         (freed-layout (make-hash-table))
         (next-q-box   (list 0))
         (pool         (make-hash-table))
         (use-pool     *stream-use-pool*)
         (use-wire-pool (and *stream-wire-pool* *static-circuit-mode*))
         (free-wires   '())
         (wire-pool-alloc!
           (lambda (w)
             (let ((vec (make-vector w 0)))
               (let loop ((i 0))
                 (when (< i w)
                   (if (pair? free-wires)
                       (begin
                         (vector-set! vec i (car free-wires))
                         (set! free-wires (cdr free-wires)))
                       (let ((q (car next-q-box)))
                         (set-car! next-q-box (+ q 1))
                         (vector-set! vec i q)))
                   (loop (+ i 1))))
               vec)))
         (wire-pool-free!
           (lambda (vec)
             (let ((w (vector-length vec)))
               (let loop ((i (- w 1)))
                 (when (>= i 0)
                   (set! free-wires (cons (vector-ref vec i) free-wires))
                   (loop (- i 1)))))))
         (resolve-q
           (lambda (reg idx)
             (let ((e (hash-table-ref layout reg)))
               (if (vector? e) (vector-ref e idx) (+ (car e) idx)))))
         (count-only   *stream-count-only*)
         (c-stream-id  (let ((p (car out-port-box)))
                         (cond
                           ((and (not count-only)
                                 (pair? p)
                                 (eq? (car p) 'c-stream))
                            (cdr p))
                           (else #f))))
         ;; Sweep-065 aggressive-fold range-pool. Held in a 1-cell list
         ;; so closures can mutate it via set-car!. Only consulted when
         ;; use-pool AND use-fold are both #t. When the per-width LIFO
         ;; bucket misses, the range-pool gets a best-fit scan; if a
         ;; range carves the request, next-q does NOT grow. Width-aware
         ;; reuse across non-equal-width slots = the whole sweep-065
         ;; lever.
         (use-fold      *allocator-aggressive-fold*)
         ;; agC vector B — slot-shrink-on-narrow flag captured at
         ;; sink-construction time so subsequent set! in callers does
         ;; not race the in-flight emit.
         (use-shrink    *allocator-slot-shrink-on-narrow*)
         ;; vorticity-#3 follow-up — caller-hinted placement. Honored
         ;; only when use-pool AND use-fold are both on (the hint
         ;; targets a range-pool free range). When off, hint args are
         ;; silently ignored. Default-OFF preserves byte-identity.
         (use-base-hint *allocator-base-hint-enabled*)
         (ranges-box    (list '()))
         ;; Allocator-trace sidecar (sweep-032). When path is a string,
         ;; open a text port + write TSV header up front; sink rows go
         ;; into it on every alloc/free event. alloc-seq-tab maps name
         ;; → op_seq at the time of alloc so free rows can backfill the
         ;; alloc_seq column (cheaper than a postprocess pairing scan).
         (trace-path    *emit-allocator-trace-path*)
         (trace-port    (cond
                          ((string? trace-path)
                           (let ((p (open-output-file trace-path)))
                             (write-string
                               "op_seq\tevent\tname\twidth\tbase\treg_id\trecycled\tnext_q\tpool_w\talloc_seq\n"
                               p)
                             p))
                          (else #f)))
         (alloc-seq-tab (make-hash-table))
         ;; Per-kind op counters & per-phase telemetry state.
         (kind-counts   (make-vector 18 0))
         (active-q      0)
         (peak-active-q 0)
         (peak-phase    "init")
         (peak-ops-idx  0)
         (phase-stack   '())
         (phase-rows    '())
         (batch    '())
         (batch-n  0)
         (count    0)
         (s-alloc     'alloc)
         (s-free      'free)
         (s-reacquire 'reacquire)
         (s-x      'x)
         (s-z      'z)
         (s-cx     'cx)
         (s-cz     'cz)
         (s-ccx    'ccx)
         (s-ccz    'ccz)
         (s-x-if   'x-if)
         (s-z-if   'z-if)
         (s-cx-if  'cx-if)
         (s-cz-if  'cz-if)
         (s-ccx-if 'ccx-if)
         (s-ccz-if 'ccz-if)
         (s-r      'r)
         (s-bi     'bit-invert)
         (s-b0     'bit-store0)
         (s-b1     'bit-store1)
         (s-hmr    'hmr)
         (s-push   'push-cond)
         (s-pop    'pop-cond)
         (no-slot  *no-slot*)
         (note-alloc-qubits!
           (lambda (delta)
             (set! active-q (+ active-q delta))
             (let ((cur-next-q (car next-q-box)))
               (when (> active-q peak-active-q)
                 (set! peak-active-q active-q)
                 (set! peak-ops-idx count)
                 (set! peak-phase
                       (cond ((null? phase-stack) "root")
                             (else (vector-ref (car phase-stack) 0)))))
               (let loop ((fs phase-stack))
                 (when (pair? fs)
                   (let ((fr (car fs)))
                     (when (> active-q (vector-ref fr 7))
                       (vector-set! fr 7 active-q))
                     (when (> cur-next-q (vector-ref fr 8))
                       (vector-set! fr 8 cur-next-q)))
                   (loop (cdr fs)))))))
         (note-free-qubits!
           (lambda (delta)
             (set! active-q (cond ((>= active-q delta) (- active-q delta))
                                  (else 0)))))
         (phase-enter!
           (lambda (pname)
             (let ((fr (vector pname
                               count
                               (vector-ref kind-counts *kind-ccx*)
                               (vector-ref kind-counts *kind-ccz*)
                               (vector-ref kind-counts *kind-hmr*)
                               (vector-ref kind-counts *kind-r*)
                               active-q
                               active-q
                               (car next-q-box))))
               (set! phase-stack (cons fr phase-stack))
               (when c-stream-id
                 (circuit-stream-phase-enter! c-stream-id pname))
               pname)))
         (phase-leave!
           (lambda ()
             (cond
               ((null? phase-stack) #f)
               (else
                (let* ((fr        (car phase-stack))
                       (pname     (vector-ref fr 0))
                       (s-ops     (vector-ref fr 1))
                       (s-ccx     (vector-ref fr 2))
                       (s-ccz     (vector-ref fr 3))
                       (s-hmr-c   (vector-ref fr 4))
                       (s-r-c     (vector-ref fr 5))
                       (e-act     (vector-ref fr 6))
                       (p-act     (vector-ref fr 7))
                       (p-hi      (vector-ref fr 8))
                       (d-ccx     (- (vector-ref kind-counts *kind-ccx*) s-ccx))
                       (d-ccz     (- (vector-ref kind-counts *kind-ccz*) s-ccz))
                       (d-hmr     (- (vector-ref kind-counts *kind-hmr*) s-hmr-c))
                       (d-r       (- (vector-ref kind-counts *kind-r*)   s-r-c))
                       (row       (list (cons 'phase          pname)
                                        (cons 'start-ops      s-ops)
                                        (cons 'end-ops        count)
                                        (cons 'ops            (- count s-ops))
                                        (cons 'toffoli        (+ d-ccx d-ccz))
                                        (cons 'ccx            d-ccx)
                                        (cons 'ccz            d-ccz)
                                        (cons 'hmr            d-hmr)
                                        (cons 'r              d-r)
                                        (cons 'entry-active-q e-act)
                                        (cons 'exit-active-q  active-q)
                                        (cons 'peak-active-q  p-act)
                                        (cons 'peak-next-q    p-hi))))
                  (set! phase-stack (cdr phase-stack))
                  (set! phase-rows (cons row phase-rows))
                  (when c-stream-id
                    (circuit-stream-phase-leave! c-stream-id))
                  row)))))
         (build-report
           (lambda ()
             (let ((n-ccx (vector-ref kind-counts *kind-ccx*))
                   (n-ccz (vector-ref kind-counts *kind-ccz*)))
               (list (cons 'count-only         count-only)
                     (cons 'total-ops          count)
                     (cons 'toffoli            (+ n-ccx n-ccz))
                     (cons 'ccx                n-ccx)
                     (cons 'ccz                n-ccz)
                     (cons 'hmr                (vector-ref kind-counts *kind-hmr*))
                     (cons 'r                  (vector-ref kind-counts *kind-r*))
                     (cons 'cx                 (vector-ref kind-counts *kind-cx*))
                     (cons 'cz                 (vector-ref kind-counts *kind-cz*))
                     (cons 'x                  (vector-ref kind-counts *kind-x*))
                     (cons 'z                  (vector-ref kind-counts *kind-z*))
                     (cons 'active-qubits      active-q)
                     (cons 'peak-active-qubits peak-active-q)
                     (cons 'peak-qubits        (car next-q-box))
                     (cons 'peak-phase         peak-phase)
                     (cons 'peak-ops-idx       peak-ops-idx)
                     (cons 'phases             (reverse phase-rows))))))
         (emit-op-fields
           (lambda (kind q2 q1 qt ct cc rt)
             (set! count (+ count 1))
             (vector-set! kind-counts kind (+ (vector-ref kind-counts kind) 1))
             (cond
               (count-only #t)
               (c-stream-id
                (circuit-stream-emit! c-stream-id kind q2 q1 qt ct cc rt))
               (else
                (set! batch (cons (vector kind q2 q1 qt ct cc rt) batch))
                (set! batch-n (+ batch-n 1))))))
         (flush
           (lambda ()
             (cond
               ((and (not count-only) (not c-stream-id) (> batch-n 0))
                (let ((chunk (op-specs->bytes (reverse batch))))
                  (write-string chunk (car out-port-box))
                  (set! batch '())
                  (set! batch-n 0)))
               (else #t))
             (set! *last-stream-stats* (build-report))))
         (next-reg-box (list 0))
         ;; Sidecar trace writer: emits one TSV row per alloc / free.
         ;; Cheap when trace-port is #f (one branch, no string work).
         (trace-emit
           (lambda (event name width base reg-id recycled pool-w alloc-seq)
             (when trace-port
               (write-string (number->string count) trace-port)
               (write-string "\t" trace-port)
               (write-string event trace-port)
               (write-string "\t" trace-port)
               (display name trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string width) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string base) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string reg-id) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string recycled) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string (car next-q-box)) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string pool-w) trace-port)
               (write-string "\t" trace-port)
               (write-string (number->string alloc-seq) trace-port)
               (write-string "\n" trace-port))))
         (pool-bucket-size
           (lambda (width)
             (cond
               ((not (hash-table-exists? pool width)) 0)
               (else (length (hash-table-ref pool width))))))
         (emit-register
           (lambda (name width . hint-rest)
             ;; pool-acquire returns a recycled base if available, else #f.
             ;; When use-pool is #f, we always extend next-q (legacy path).
             ;; Reg-id semantics:
             ;;   pool OFF (legacy): reg-id = base (= next-q before bump).
             ;;     Preserves byte-identity with pre-pool baselines.
             ;;   pool ON: reg-id = monotonic counter, because base now
             ;;     gets recycled. Using base as reg-id would create
             ;;     collisions (two distinct registers sharing one id).
             ;;
             ;; Sweep-065 fold-acquire path: when use-fold is #t AND the
             ;; per-width LIFO bucket missed, scan the coalescing
             ;; range-pool via best-fit. Carve low W qubits; tail
             ;; re-inserts. recycled marker stays "1" in trace output
             ;; (recycled, just via a different mechanism). Width-aware
             ;; cross-bucket reuse is the lever; this is the only spot
             ;; that consults it.
             ;;
             ;; vorticity-#3 hint-base fast-path: when use-base-hint is
             ;; on AND the rest-arg carries an integer hint AND the
             ;; range-pool fully contains hint-base..hint-base+width,
             ;; carve exactly that window. Runs BEFORE all other
             ;; recycle layers — the caller's hint wins. When the hint
             ;; cannot resolve (flag off, no integer, not free), we
             ;; fall through silently to the default chain.
             (let* ((hint-base
                      (cond
                        ((and use-base-hint use-pool use-fold
                              (pair? hint-rest)
                              (integer? (car hint-rest)))
                         (car hint-rest))
                        (else #f)))
                    (hint-recycled
                      (cond
                        (hint-base
                         (let ((res (range-pool-acquire-at-base-with-headroom
                                      (car ranges-box) hint-base width
                                      (car next-q-box)
                                      *allocator-base-hint-deficit-cap*)))
                           (cond
                             ((not res) #f)
                             (else
                              (set-car! ranges-box (car res))
                              (set-car! next-q-box (car (cdr (cdr res))))
                              (car (cdr res))))))
                        (else #f)))
                    (lifo-recycled
                      (cond ((and use-pool (not hint-recycled))
                             (pool-acquire pool width))
                            (else #f)))
                    ;; agC vector B — slot-shrink fallback. When the
                    ;; exact-width LIFO bucket missed AND the flag is
                    ;; on, scan ALL pool buckets for a slot of width
                    ;; ≥ 2·alloc-width. Carve low W qubits; push tail
                    ;; back to its (W - alloc-width)-bucket so a
                    ;; later narrow ask reuses it. Runs BEFORE the
                    ;; range-pool fold-acquire so LIFO carry-over
                    ;; never spills into the range-pool layer.
                    (shrink-recycled
                      (cond
                        ((and use-pool use-shrink
                              (not hint-recycled) (not lifo-recycled))
                         (pool-acquire-shrink pool width))
                        (else #f)))
                    (fold-recycled
                      (cond
                        ((and use-pool use-fold
                              (not hint-recycled)
                              (not lifo-recycled)
                              (not shrink-recycled))
                         (let ((res (range-pool-acquire
                                      (car ranges-box) width)))
                           (cond
                             ((not res) #f)
                             (else
                              (set-car! ranges-box (car res))
                              (car (cdr res))))))
                        (else #f)))
                    (recycled (cond (hint-recycled hint-recycled)
                                    (lifo-recycled lifo-recycled)
                                    (shrink-recycled shrink-recycled)
                                    (else fold-recycled)))
                    (base (cond
                            (recycled recycled)
                            (else
                             (let ((b (car next-q-box)))
                               (set-car! next-q-box (+ b width))
                               b))))
                    (reg-id (cond
                              (use-pool
                               (let ((r (car next-reg-box)))
                                 (set-car! next-reg-box (+ r 1))
                                 r))
                              (else base))))
               (hash-table-set! layout name (cons base width))
               (note-alloc-qubits! width)
               (emit-op-fields *kind-register*
                               no-slot no-slot no-slot no-slot no-slot reg-id)
               ;; Static-circuit-mode: HEAD's eval_circuit hard-checks
               ;; register width = 256. Lumbda's convention is n+1=257
               ;; (the +1 is the Cuccaro adder carry-lane). Under static
               ;; mode we cap wire kind-append to 256 — the 257th qubit
               ;; exists as a bare unowned qubit (gates reference it via
               ;; q_target=256; HEAD's analyze_ops counts num_qubits via
               ;; max q_target so the bare qubit is discovered). layout
               ;; still records full width=n+1 so gate emit's base+offset
               ;; addressing keeps working for the carry-lane reference.
               (let ((wire-width (cond (*static-circuit-mode*
                                        (cond ((> width 256) 256)
                                              (else width)))
                                       (else width))))
                 (let loop ((i 0))
                   (cond
                     ((= i wire-width) #t)
                     (else
                      (emit-op-fields *kind-append*
                                      no-slot no-slot (+ base i)
                                      no-slot no-slot reg-id)
                      (loop (+ i 1))))))
               ;; Sidecar trace: post-append op_seq, post-event next-q.
               ;; alloc_seq = -1 (this IS the alloc row); reporter links
               ;; matching free via alloc-seq-tab key.
               (when trace-port
                 (hash-table-set! alloc-seq-tab name count)
                 (trace-emit "alloc" name width base reg-id
                             (cond (recycled 1) (else 0))
                             (pool-bucket-size width)
                             -1)))))
         (emit-register-bits
           ;; Static-mode helper: declare a CLASSICAL bit register and
           ;; append `width` bit-IDs from `bits-list`. HEAD's wire format
           ;; supports kind-append with c_target (bit) in addition to
           ;; q_target (qubit). Used for ox/oy registers under
           ;; *static-circuit-mode* so eval_circuit sees them as part of
           ;; the 4 expected input registers. Same 256-cap as
           ;; emit-register: HEAD's eval_circuit checks width = 256.
           (lambda (name bits-list width)
             (let ((reg-id (let ((r (car next-reg-box)))
                             (set-car! next-reg-box (+ r 1))
                             r)))
               (emit-op-fields *kind-register*
                               no-slot no-slot no-slot no-slot no-slot reg-id)
               (let loop ((bs bits-list) (i 0))
                 (cond
                   ((null? bs) #t)
                   ((>= i 256) #t)
                   (else
                    (emit-op-fields *kind-append*
                                    no-slot no-slot no-slot
                                    (car bs) no-slot reg-id)
                    (loop (cdr bs) (+ i 1)))))
               (hash-table-set! layout name (cons 0 width)))))
         (sink
           ;; Fixed-arity sink: 8 args (tag + 7 slots). Unused slots
           ;; carry #f. See gates.lsp for the per-gate-type calling
           ;; convention.
           ;;   'cx: (a b c d)          = (cr ci tr ti)
           ;;   'ccx: (a b c d e f)     = (c1r c1i c2r c2i tr ti)
           ;;   'x / 'z: (a b)          = (r i)
           ;;   'x-if / 'z-if: (a b c)  = (r i bit-id)
           ;;   'cx-if / 'cz-if: (a b c d e) = (cr ci tr ti bit-id)
           ;;   'ccx-if / 'ccz-if: (a b c d e f g) = (c1r c1i c2r c2i tr ti bit-id)
           ;;   'alloc: (a b c)         = (name width hint-base)
           ;;   'free: (a)              = (name)
           ;;   'reacquire: (a b)       = (name width-or-#f)
           (lambda (tag a b c d e f g)
             (cond
               ((eq? tag s-cx)
                (emit-op-fields *kind-cx*
                                no-slot
                                (resolve-q a b)
                                (resolve-q c d)
                                no-slot no-slot no-slot))
               ((eq? tag s-ccx)
                (emit-op-fields *kind-ccx*
                                (resolve-q c d)
                                (resolve-q a b)
                                (resolve-q e f)
                                no-slot no-slot no-slot))
               ((eq? tag s-x)
                (emit-op-fields *kind-x*
                                no-slot no-slot
                                (resolve-q a b)
                                no-slot no-slot no-slot))
               ((eq? tag s-z)
                (emit-op-fields *kind-z*
                                no-slot no-slot
                                (resolve-q a b)
                                no-slot no-slot no-slot))
               ((eq? tag s-cz)
                (emit-op-fields *kind-cz*
                                no-slot
                                (resolve-q a b)
                                (resolve-q c d)
                                no-slot no-slot no-slot))
               ((eq? tag s-ccz)
                (emit-op-fields *kind-ccz*
                                (resolve-q c d)
                                (resolve-q a b)
                                (resolve-q e f)
                                no-slot no-slot no-slot))
               ((eq? tag s-x-if)
                (emit-op-fields *kind-x*
                                no-slot no-slot
                                (resolve-q a b)
                                no-slot c no-slot))
               ((eq? tag s-z-if)
                (emit-op-fields *kind-z*
                                no-slot no-slot
                                (resolve-q a b)
                                no-slot c no-slot))
               ((eq? tag s-cx-if)
                (emit-op-fields *kind-cx*
                                no-slot
                                (resolve-q a b)
                                (resolve-q c d)
                                no-slot e no-slot))
               ((eq? tag s-cz-if)
                (let ((q1 (resolve-q a b))
                      (qt (resolve-q c d)))
                  (cond
                    ((= q1 qt)
                     (emit-op-fields *kind-z*
                                     no-slot no-slot qt
                                     no-slot e no-slot))
                    (else
                     (emit-op-fields *kind-cz*
                                     no-slot q1 qt
                                     no-slot e no-slot)))))
               ((eq? tag s-ccx-if)
                (emit-op-fields *kind-ccx*
                                (resolve-q c d)
                                (resolve-q a b)
                                (resolve-q e f)
                                no-slot g no-slot))
               ((eq? tag s-ccz-if)
                (emit-op-fields *kind-ccz*
                                (resolve-q c d)
                                (resolve-q a b)
                                (resolve-q e f)
                                no-slot g no-slot))
               ((eq? tag s-r)
                (emit-op-fields *kind-r*
                                no-slot no-slot
                                (resolve-q a b)
                                no-slot no-slot no-slot))
               ((eq? tag s-bi)
                (emit-op-fields *kind-bit-invert*
                                no-slot no-slot no-slot
                                a no-slot no-slot))
               ((eq? tag s-b0)
                (emit-op-fields *kind-bit-store0*
                                no-slot no-slot no-slot
                                a no-slot no-slot))
               ((eq? tag s-b1)
                (emit-op-fields *kind-bit-store1*
                                no-slot no-slot no-slot
                                a no-slot no-slot))
               ((eq? tag s-hmr)
                (emit-op-fields *kind-hmr*
                                no-slot no-slot
                                (resolve-q a b)
                                c no-slot no-slot))
               ((eq? tag s-push)
                (emit-op-fields *kind-push-cond*
                                no-slot no-slot no-slot
                                no-slot a no-slot))
               ((eq? tag s-pop)
                (emit-op-fields *kind-pop-cond*
                                no-slot no-slot no-slot
                                no-slot no-slot no-slot))
               ((eq? tag s-alloc)
                ;; Sink alloc tag carries hint-base in slot c (#f or int).
                ;; emit-register reads its rest-arg slot for the same;
                ;; static-mode branch threads it through directly.
                (cond
                  (use-wire-pool
                    (let ((vec (wire-pool-alloc! b)))
                      (hash-table-set! layout a vec)
                      (note-alloc-qubits! b)))
                  ;; Static-circuit-mode (Phase B port 5+8+9): ancilla
                  ;; allocs emit NO register declaration BUT must use the
                  ;; full 3-layer pool (lifo → shrink → fold) for qubit
                  ;; ID recycling. Without all 3, qubits reach 136K+ on
                  ;; our champion even though peak-concurrent is ~1800.
                  ;; Mirrors emit-register's full pool stack.
                  (*static-circuit-mode*
                    (let* ((hint-base
                             (cond
                               ((and use-base-hint use-pool use-fold
                                     (integer? c))
                                c)
                               (else #f)))
                           (hint-recycled
                             (cond
                               (hint-base
                                (let ((res (range-pool-acquire-at-base-with-headroom
                                             (car ranges-box) hint-base b
                                             (car next-q-box)
                                             *allocator-base-hint-deficit-cap*)))
                                  (cond
                                    ((not res) #f)
                                    (else
                                     (set-car! ranges-box (car res))
                                     (set-car! next-q-box (car (cdr (cdr res))))
                                     (car (cdr res))))))
                               (else #f)))
                           (lifo-recycled
                             (cond ((and use-pool (not hint-recycled))
                                    (pool-acquire pool b))
                                   (else #f)))
                           (shrink-recycled
                             (cond
                               ((and use-pool use-shrink
                                     (not hint-recycled) (not lifo-recycled))
                                (pool-acquire-shrink pool b))
                               (else #f)))
                           (fold-recycled
                             (cond
                               ((and use-pool use-fold
                                     (not hint-recycled)
                                     (not lifo-recycled)
                                     (not shrink-recycled))
                                (let ((res (range-pool-acquire
                                             (car ranges-box) b)))
                                  (cond
                                    ((not res) #f)
                                    (else
                                     (set-car! ranges-box (car res))
                                     (car (cdr res))))))
                               (else #f)))
                           (recycled (cond (hint-recycled hint-recycled)
                                           (lifo-recycled lifo-recycled)
                                           (shrink-recycled shrink-recycled)
                                           (else fold-recycled)))
                           (base (cond
                                   (recycled recycled)
                                   (else
                                    (let ((nb (car next-q-box)))
                                      (set-car! next-q-box (+ nb b))
                                      nb)))))
                      (hash-table-set! layout a (cons base b))
                      (note-alloc-qubits! b)))
                  (else (emit-register a b c))))
               ((eq? tag s-free)
                (cond
                  ((hash-table-exists? layout a)
                   (let ((entry (hash-table-ref layout a)))
                     (cond
                       ((vector? entry)
                        (hash-table-delete! layout a)
                        (let ((fwid (vector-length entry)))
                          (hash-table-set! freed-layout a (cons -1 fwid))
                          (wire-pool-free! entry)
                          (note-free-qubits! fwid)))
                       (else
                        (let ((fbase (car entry))
                              (fwid  (cdr entry)))
                          (hash-table-delete! layout a)
                          (hash-table-set! freed-layout a (cons fbase fwid))
                          (note-free-qubits! fwid)
                          (when use-pool
                            (cond
                              (use-fold
                               (set-car! ranges-box
                                         (range-pool-insert (car ranges-box)
                                                            fbase fwid)))
                              (else
                               (pool-release! pool fbase fwid))))
                          (when trace-port
                            (let ((aseq (cond
                                          ((hash-table-exists? alloc-seq-tab a)
                                           (hash-table-ref alloc-seq-tab a))
                                          (else -1))))
                              (when (hash-table-exists? alloc-seq-tab a)
                                (hash-table-delete! alloc-seq-tab a))
                              (trace-emit "free" a fwid fbase -1 0
                                          (pool-bucket-size fwid)
                                          aseq))))))))))
               ((eq? tag s-reacquire)
                (cond
                  (use-wire-pool
                   (let* ((prev  (if (hash-table-exists? freed-layout a)
                                     (hash-table-ref freed-layout a)
                                     #f))
                          (req-w (cond ((integer? b) b)
                                       (prev (cdr prev))
                                       (else (error "emit-stream reacquire: unknown register width" a))))
                          (vec   (wire-pool-alloc! req-w)))
                     (when prev (hash-table-delete! freed-layout a))
                     (hash-table-set! layout a vec)
                     (note-alloc-qubits! req-w)))
                  (else
                   (let* ((prev (cond ((hash-table-exists? freed-layout a)
                                       (hash-table-ref freed-layout a))
                                      (else #f)))
                          (req-w (cond ((integer? b) b)
                                       (prev (cdr prev))
                                       (else (error "emit-stream reacquire: unknown register width" a))))
                          (exact-base
                            (cond
                              ((and prev (= (cdr prev) req-w))
                               (let ((pbase (car prev)))
                                 (cond
                                   ((not use-pool) pbase)
                                   (use-fold
                                    (let ((res (range-pool-acquire-at-base
                                                 (car ranges-box) pbase req-w)))
                                      (cond
                                        ((not res) #f)
                                        (else
                                         (set-car! ranges-box (car res))
                                         (car (cdr res))))))
                                   (else
                                    (pool-acquire-specific! pool pbase req-w)))))
                              (else #f))))
                     (when prev (hash-table-delete! freed-layout a))
                     (cond
                       (exact-base
                        (hash-table-set! layout a (cons exact-base req-w))
                        (note-alloc-qubits! req-w)
                        (when trace-port
                          (hash-table-set! alloc-seq-tab a count)
                          (trace-emit "reacquire" a req-w exact-base -1 1
                                      (pool-bucket-size req-w) -1)))
                       (else
                        (cond
                          (*static-circuit-mode*
                           (let* ((lifo-recycled (cond (use-pool (pool-acquire pool req-w))
                                                       (else #f)))
                                  (shrink-recycled (cond ((and use-pool use-shrink
                                                               (not lifo-recycled))
                                                          (pool-acquire-shrink pool req-w))
                                                         (else #f)))
                                  (fold-recycled (cond ((and use-pool use-fold
                                                             (not lifo-recycled)
                                                             (not shrink-recycled))
                                                        (let ((res (range-pool-acquire
                                                                     (car ranges-box) req-w)))
                                                          (cond ((not res) #f)
                                                                (else (set-car! ranges-box (car res))
                                                                      (car (cdr res))))))
                                                       (else #f)))
                                  (recycled (cond (lifo-recycled lifo-recycled)
                                                  (shrink-recycled shrink-recycled)
                                                  (else fold-recycled)))
                                  (base (cond (recycled recycled)
                                              (else (let ((nb (car next-q-box)))
                                                      (set-car! next-q-box (+ nb req-w))
                                                      nb)))))
                             (hash-table-set! layout a (cons base req-w))
                             (note-alloc-qubits! req-w)))
                          (else (emit-register a req-w)))))))))
               (else
                (error "emit-stream sink: unknown tag" tag)))
             ;; Flush when batch fills.
             (when (>= batch-n *stream-batch-ops*)
               (flush)))))
    (set! *active-stream-telemetry* (list phase-enter! phase-leave! build-report))
    (list sink flush (lambda () count) emit-register
          (lambda ()
            ;; Trace-port closer + telemetry finalize. Idempotent.
            (set! *last-stream-stats* (build-report))
            (set! *active-stream-telemetry* #f)
            (when trace-port
              (close-port trace-port)))
          emit-register-bits
          build-report)))

(define (stream-sink-emit s)             (car s))
(define (stream-sink-flush s)            (car (cdr s)))
(define (stream-sink-count s)            (car (cdr (cdr s))))
(define (stream-sink-emit-register s)    (car (cdr (cdr (cdr s)))))
(define (stream-sink-close-trace s)      (car (cdr (cdr (cdr (cdr s))))))
(define (stream-sink-emit-register-bits s) (car (cdr (cdr (cdr (cdr (cdr s)))))))
(define (stream-sink-report s)           (car (cdr (cdr (cdr (cdr (cdr (cdr s))))))))

;;; ── pre-emit declared-register boilerplate ───────────────────
;;;
;;; declare-register! fills circ-registers; nothing flows through
;;; emit-op!. We walk circ-registers ONCE at sink install & emit
;;; Register + Append boilerplate via the sink directly. After this,
;;; every alloc!/free!/gate-*! flows through emit-op! → sink → walk.

(define (pre-emit-declared-registers! c emit-register-fn)
  "Walk c's declared registers, push Register + Append ops via the
   sink's emit-register helper. Mirrors point-add->ops-stream's
   boilerplate loop (emit-ops-bin.lsp line 619).

   declared-register vs alloc'd-ancilla semantics: from upstream's
   perspective they look identical (Register + N Appends). Lumbda
   distinguishes the two only so the simulator can read inputs into
   declared registers — irrelevant at QECCOPS1 emit time."
  (let loop ((rest (reverse (circ-registers c))))
    (cond
      ((null? rest) #t)
      (else
       (let ((rec (car rest)))
         (emit-register-fn (car rec) (car (cdr rec)))
         (loop (cdr rest)))))))

;;; ── top-level: emit one variant at (p, n+1) into out-path ────

(define (emit-real-point-add-stream! variant-id px py qx qy p n+1 out-path)
  "Build & emit a real-point-add variant at (p, n+1) directly to
   out-path via streaming sink. Returns total upstream n_ops written.

   variant-id picks the lever-spec — same registry shape as
   variants-real.lsp's *variants-real*. Curve = y² = x³ + 4 mod p
   (matches build-real-point-add-circuit-px).

   Pipeline:
     1. Resolve variant-id → lever-spec, apply substrate flags.
     2. Make a streaming circuit. Declare registers + inputs.
     3. Install emit-fn sink on circ-emit-fn.
     4. Pre-emit declared-register boilerplate through the sink.
     5. Call real-point-add! — every gate flows construction →
        sink → walk-op → op-spec → bytes-chunk → output port.
     6. Flush trailing batch.
     7. Get final string from port. Prepend QECCOPS1 header.
     8. Write to out-path via write-binary-file.
     9. Restore lever flags.

   ┌─────────────────────────────────────────────────────────────┐
   │ Why we DON'T use emit-circuit-to-ops-bin-stream primitive:  │
   │  It walks a fully-built lumbda ops list. The OOM lives in   │
   │  building that list. Our sink intercepts each op AT         │
   │  CONSTRUCTION time, before it can land in circ-ops.        │
   └─────────────────────────────────────────────────────────────┘"
  (let* ((spec  (variant-id->lever-spec variant-id))
         (saved (apply-lever! spec))
         (c     (make-circuit)))
    ;; Declare the two target registers (tx, ty) up front.
    (declare-register! c 'tx n+1)
    (declare-register! c 'ty n+1)
    ;; Static-circuit-mode (Phase B): skip per-input bake. Under static
    ;; mode the HEAD-style eval_circuit harness loads tx/ty as quantum
    ;; inputs at evaluation time; baking px/py into the gate stream
    ;; would produce a per-input circuit instead of one static .bin.
    (when (not *static-circuit-mode*)
      (bind-input! c 'tx px)
      (bind-input! c 'ty py))
    ;; Open output target according to emit mode:
    ;;   1. *stream-count-only* #t -> no file opened, port = #f
    ;;   2. *stream-use-c-sink* #t -> native C circuit-stream-open!
    ;;   3. default                -> binary output port with 16-byte header
    (let* ((count-only? *stream-count-only*)
           (use-c-sink? (and (not count-only?) *stream-use-c-sink*))
           (c-stream-id (cond
                          (use-c-sink?
                           (circuit-stream-open! out-path *stream-c-sink-format*))
                          (else #f)))
           (port        (cond
                          ((or count-only? use-c-sink?) #f)
                          (else (open-binary-output-file out-path))))
           (port-box    (cond
                          (use-c-sink? (list (cons 'c-stream c-stream-id)))
                          (else        (list port))))
           (suite    (make-stream-sink port-box))
           (sink     (stream-sink-emit          suite))
           (flush    (stream-sink-flush         suite))
           (count    (stream-sink-count         suite))
           (emit-reg (stream-sink-emit-register suite))
           (close-trace (stream-sink-close-trace suite))
           (emit-reg-bits (stream-sink-emit-register-bits suite)))
      ;; sweep-054 apply-phase substrate hook: reset state at sink open.
      ;; No-op cost when *apply-phase-architecture* is #f; never touches
      ;; the sink emit path. See lumbda/apply-phase.lsp.
      (apply-phase-on-sink-open)
      ;; Reset mcx3-polar measured-uncompute classical bit counter.
      (mcx3-polar-reset-bits!)
      ;; alg-11 wiring (2026-06-12): reset the band-fire counter so cells
      ;; can read it post-emit to confirm the dispatcher saw zero band
      ;; fires (the score gain is "real" iff counter stays 0 — every
      ;; band-fire is a canonical-Solinas fallback paying the canonical
      ;; Toffoli cost). No-op when *mod-add-alg-11-fallback* is #f.
      (mod-add-alg-11-reset-counter!)
      ;; Write QECCOPS1 magic UPFRONT + 8 reserved bytes for n_ops u64 LE
      ;; (default binary-port mode only; C-sink writes its own header;
      ;; count-only writes nothing).
      (when port
        (write-string "QECCOPS1" port)
        (write-string (make-string 8 (integer->char 0)) port))
      ;; Install sink BEFORE any further gate/alloc op.
      (set-circ-emit-fn! c sink)
      ;; Pre-emit declared-register boilerplate (tx, ty).
      (stream-phase-enter! "declared-registers")
      (pre-emit-declared-registers! c emit-reg)
      (stream-phase-leave!)
      ;; DIALOG_REROLL hook: X;X identity pairs on tx[0] before main circuit.
      ;; Port of HEAD mod.rs:1440-1456. Zero Toffoli + zero peak-qubit.
      ;; Perturbs serialized op-stream so SHAKE256-Fiat-Shamir test
      ;; inputs reseed. No-op when *dgcd-reroll* = 0.
      ;; 2026-06-12: cells were setting *dgcd-reroll* #t (boolean) by
      ;; mistake — `(> #t 0)` raises "not a number", strands emit at
      ;; 16-byte header reserve, lands as tier=below-min DLQ. Guard
      ;; on number? first so a #t/#f cell errors with a clear message
      ;; instead of a numeric-arithmetic failure deep inside emit.
      (when (and (number? *dgcd-reroll*) (> *dgcd-reroll* 0))
        (emit-dialog-reroll! c 'tx 0 *dgcd-reroll*))
      ;; The big run — every gate flows through sink.
      ;; agC Vector C: when *red-tmp-borrowed* is #t, alias red-tmp
      ;; onto the otherwise-idle lam register (valid only under
      ;; *dgcd-raw-pa-architecture*; see flag doc above). Saves one
      ;; 257-wide slot. Same gate emission downstream because
      ;; real-point-add! receives 'lam as red-tmp-reg arg.
      ;;
      ;; *emit-stream-skip-lam-under-rawpa*: when on AND raw-pa is on
      ;; AND red-tmp-borrowed is off, skip lam alloc entirely. lam
      ;; symbol still threads into real-point-add! but raw-pa branch
      ;; never references it. Saves another 257 qubits.
      (stream-phase-enter! "point-add")
      (let ((skip-lam?     (and *emit-stream-skip-lam-under-rawpa*
                                *dgcd-raw-pa-architecture*
                                (not *red-tmp-borrowed*)))
            (skip-red-tmp? (and *red-tmp-late-alloc-under-rawpa*
                                *dgcd-raw-pa-architecture*
                                (not *red-tmp-borrowed*)
                                (not *point-add-borrow-red-tmp-for-const*))))
        (when (not skip-lam?)
          (alloc!        c 'lam     n+1))
        (alloc!          c 'cin     1)
        (alloc!          c 'tmp     n+1)
        ;; flag ancilla: dedicated 1-qubit reg by default; borrowed from
        ;; tmp[n] (idle top bit of tmp's carries lane) when
        ;; *flag-borrow-tmp-top* on. Saves 1 qubit at zero Toffoli cost.
        (when (not *flag-borrow-tmp-top*)
          (alloc!        c 'flag    1))
        (when (and (not *red-tmp-borrowed*) (not skip-red-tmp?))
          (alloc!        c 'red-tmp n+1))
        ;; Static-circuit-mode (Phase B port 2): convert qx/qy classical
        ;; integers to bit-ID lists. real-point-add!'s static-mode branch
        ;; calls mod-sub-bits! / mod-add-bits! which expect bits-list as
        ;; the operand parameter. Under research mode we pass qx/qy
        ;; integers directly to mod-sub-const! / mod-add-const!.
        ;;
        ;; Q (target point) IS classical at emit time — so we bake each
        ;; bit of qx/qy via gate-bit-store0! / gate-bit-store1!. This is
        ;; legitimate under static-circuit-mode: the constraint is only
        ;; that PER-INPUT bake (find-classical-value on input registers)
        ;; is forbidden. Q is a fixed compile-time constant.
        (let* ((qx-bits (cond (*static-circuit-mode*
                               (alloc-classical-bits-from-int! c qx n+1))
                              (else qx)))
               (qy-bits (cond (*static-circuit-mode*
                               (alloc-classical-bits-from-int! c qy n+1))
                              (else qy))))
          ;; Static-circuit-mode (Phase B port 6): declare ox/oy as bit
          ;; registers so eval_circuit sees 4 input registers (tx, ty,
          ;; ox, oy) as it expects. The classical bit-IDs that
          ;; alloc-classical-bits-from-int! produced get appended via
          ;; kind-append with c_target (instead of q_target for qubits).
          (when *static-circuit-mode*
            (emit-reg-bits 'ox qx-bits n+1)
            (emit-reg-bits 'oy qy-bits n+1))
          (real-point-add! c 'tx 'ty qx-bits qy-bits n+1 p
                           'lam
                           'cin 0 'tmp
                           (if *flag-borrow-tmp-top* 'tmp 'flag)
                           (if *flag-borrow-tmp-top* (- n+1 1) 0)
                           (if *red-tmp-borrowed* 'lam 'red-tmp)))
        (when (and (not *red-tmp-borrowed*) (not skip-red-tmp?))
          (free!         c 'red-tmp))
        (when (not *flag-borrow-tmp-top*)
          (free!         c 'flag))
        (free!           c 'tmp)
        (free!           c 'cin)
        (when (not skip-lam?)
          (free!         c 'lam)))
      (stream-phase-leave!)
      ;; DIALOG_TAIL_NONCE hook: 48 X;X pairs with targets selected by
      ;; nonce bits. Port of HEAD mod.rs:1600-1618. Zero Toffoli/peak.
      ;; Pure op-stream-byte perturbation. No-op when *dgcd-tail-nonce* = 0.
      (when (> *dgcd-tail-nonce* 0)
        (emit-dialog-tail-nonce! c 'tx 0 'tx 1 *dgcd-tail-nonce*))
      ;; Flush last batch.
      (flush)
      ;; sweep-054 apply-phase: assert every scope was closed. Surfaces
      ;; missing end-apply-phase! defects at emit time. No-op when flag
      ;; is off OR when no scope was opened during the run.
      (apply-phase-on-sink-close)
      ;; Finalize output target (binary port header rewrite, C-sink close,
      ;; or count-only no-op).
      (let ((n-ops (count)))
        (cond
          (use-c-sink?
           (circuit-stream-close! c-stream-id))
          (port
           (port-set-position! port 8)
           (write-string (u64-le n-ops) port)
           (close-port port))
          (else #t))
        ;; Close sidecar trace file & snapshot final telemetry.
        (close-trace)
        (restore-lever! saved)
        n-ops))))

;;; ── variant-id → lever-spec resolver ─────────────────────────
;;;
;;; Maps the six published variant ids to the lever-spec records
;;; lever-variants.lsp consumes. Keeps emit-stream.lsp tier-portable —
;;; doesn't introspect variants-real.lsp internals.

(define (variant-id->lever-spec variant-id)
  (cond
    ((eq? variant-id 'v-fermat-schoolbook)
     (lever-spec 'mul 'litinski 'inv 'fermat))
    ((eq? variant-id 'v-fermat-solinas)
     (lever-spec 'mul 'solinas 'inv 'fermat))
    ((eq? variant-id 'v-by-text-schoolbook)
     (lever-spec 'mul 'litinski 'inv 'by-textbook))
    ((eq? variant-id 'v-by-text-solinas)
     (lever-spec 'mul 'solinas 'inv 'by-textbook))
    ((eq? variant-id 'v-by-ref-schoolbook)
     (lever-spec 'mul 'litinski 'inv 'by-refined))
    ((eq? variant-id 'v-by-ref-solinas)
     (lever-spec 'mul 'solinas 'inv 'by-refined))
    ((eq? variant-id 'v-by-dialog-gcd-solinas)
     (lever-spec 'mul 'solinas 'inv 'by-dialog-gcd))
    ((eq? variant-id 'v-by-dialog-gcd-host-solinas)
     (lever-spec 'mul 'solinas 'inv 'by-dialog-gcd-host))
    (else (error "emit-stream: unknown variant-id" variant-id))))
