# ecdsafail-challenge research log

## 2026-12-19 — baseline at promoted frontier

- Repository: `gpsanant/ecdsafail-challenge` (manifest source `Layr-Labs/ecdsafail-challenge`, branch `main`).
- Starting commit: `1d3bf2b` (`Validate submission 39ffed23-...`, solver `bket7`).
- Environment: Apple M5 arm64, macOS, pinned Rust 1.93.0, 10 cores. `yukon setup` completed (release binaries built).
- Command: `./benchmark.sh --note "baseline frontier 1d3bf2b"`.
- Result: PASS, all 9,024 shots correct, 0 classical mismatches, 0 phase-garbage batches, 0 ancilla-garbage batches.
- Metrics: peak qubits `Q = 1223`; average executed Toffoli `T = 715175.605` (rounded `715176`); total Toffoli `6,453,744,659`; avg Clifford `8,347,148.803`; emitted ops `10,197,450`.
- `score.json`: `{"score":874660248,"metrics":{"toffoli":715176,"qubits":1223}}`.
- `ops.bin`: 38,571,666 bytes compressed, SHA-256 `20c472f6dcda7b025d2bc1a9f50fa832c8222d1d52927652733d1d6e34494583` (matches frontier public note).
- Wall time: 724.44 s (build stage includes shave, pack, post-opt, sampled census; eval stage then verified 9,024 shots).

### Build-stage cost breakdown (seconds)

| Stage | Static T | Ops | Time |
|---|---:|---:|---:|
| `q1223_shave` (6 rounds) | +138 overhead | — | ~10 s |
| `dec3_pack` at cap 1223 | 760,494 | 11,827,661 | — |
| `post_opt::wave2b` | 760,494 -> 760,389 | 10,187,078 | 148.1 s |
| `product` | 760,389 -> 760,389 | 10,186,982 | 17.9 s |
| `cwide_prod` | 760,389 -> 760,387 | 10,186,982 | 34.3 s |
| `post` | 760,387 -> 760,387 | 10,186,982 | 15.3 s |
| `cfx` | 760,387 -> 760,386 | 10,186,984 | 8.5 s |
| `cwide` | 760,386 -> 760,385 | 10,186,987 | 18.9 s |
| `ctx_holds` | 760,385 -> 760,292 | 10,197,465 | 218.1 s |
| `final_cap_cleanup` | unchanged | 10,197,465 | — |
| `census::cut` (4,194,304 sampled shots) | executed 715,443.2 -> 715,175.6 | final 10,197,450 | ~206 s |

### Baseline census telemetry

`k0=459, k1=268, k2=184, k3=174, k4p=759207, texec=715443.2, thr=9.524e-7, cut=283, del=111, cut_t=273.5, check_mism=18.14, check_phase=13.98, check_hit=0.516, check_hit_ok=0.448`.

### Key constraint for any candidate

The stream is approximate: fresh draws fail about 24.66 shots per 9,024. Any change to emitted operations (or to the tail nonce) changes the Fiat-Shamir draw. Therefore an apparent static/local gain is not a valid contender until a clean draw is found and the full 9,024-shot evaluator passes. Every experiment below must record whether it was validated end-to-end or only build-stage inspected.

## 2026-12-20 — optimization probes

All probes below used a temporary local instrumentation hook in `mod.rs`, since reverted. The baseline commit stayed unchanged.

### P1. Push packed width to Q=1222 (negative)

- Changed only `dec3_pack::PEAK_CAP` 1223 -> 1222 and ran `build_circuit`.
- `q1223_shave` overflow trajectory: 550 -> 323 -> 196 -> 86 -> 47 -> 40 -> 37. First round alone applied 22 CCZ rewrites, 4 slides, 380 Cuccaro (+1 T each), and 76 Bona (+2 T each): `dT=+532`; cumulative paid shave reached `+1143` by round 6. Break-even for Q=1222 over the current best allows only about +585 executed T total.
- 37 sites were unmatched and remained at round 6; `dec3_pack` then aborted with `NO_FREE op=1753016 ... cap=1222`.
- Conclusion: the existing matcher set cannot reach Q=1222 on this stream, and even if misses were covered the observed rewrite cost would already exceed the score budget. New structural Q-reduction ideas would be required. Reverted.

### P2. Dormant exact passes on the completed frontier stream (negative)

Temporarily wired three existing but uncalled passes after `ctx_holds` (tail still stripped), then ran `build_circuit` with census disabled to read static Toffoli counts. All three completed without panic; none touched harness files.

| Pass | Pre static T | Post static T | Delta | Notes |
|---|---:|---:|---:|---|
| `gate_fold::apply` + `finish_rounds` (five passes total) | 760,292 | 760,292 | 0 | Every `NCT_FOLD` reported `equal_pairs=0, sandwiches=0, shared_control=0, shared_product=0, saved_ccx=0`; plain-gate runs are too short on this stream. |
| `hold_pass::hold_pass_loans_flat` (after cleanup) | 760,292 | 760,291 | -1 | 3,184 duplicate loans inserted; 265 late-copy candidates, only 1 hold placed; extra Clifford traffic for one Toffoli. |
| `named_controls::apply_with_retention` | 760,292 | 760,292 | 0 | Processed 10,197,465 ops; all counts zero. |
| `named_controls::apply_in_place` | 760,292 | 760,292 | 0 | Processed 10,197,465 ops; all counts zero. |

Reproduce with the source-level experiment switches described in the handoff section (or simply wire the calls after the `ctx_holds` stage, before the tail is restored). No correctness run was needed because none yielded a material metric change; reverted to keep the submitted source clean.

### P3. Other leads evaluated and not pursued

- Freeze/dead pass repetitions: `product/cwide_prod/post/cfx/cwide` together remove only 4 T on the final stream; `ctx_holds` removes 93 T for ~192-291 s; `polar_ctx` only places 5 holds at peak occupancy 1223/1223. Marginal returns are tens of T, not enough to justify a fresh nonce hunt.
- Raising CDCL proof budgets or recovering the ~95 proved-but-unapplied holds is capped around 100 T and requires nontrivial proof/occupancy work.
- Narrowing `--lf-chunk-floor`, `--ksq-*`, or other comparator levers can save hundreds of static T (historical C2 estimate ~1,273 executed T) but simultaneously increases λ and invalidates the clean nonce. Without a locally feasible nonce hunt this cannot yield a validated submission.
- Public nonce tooling was inspected as an external reference only: the general GPU island toolkit targets an older dialog-GCD Rust generator, and the classical leapfrog screen targets an older 138/139-tick Rust schedule rather than this 125-tick Lumbda/Lisp generator. No ready-made filter for the current stream was found. At λ≈24.66 a clean draw costs about e^24.66 ≈ 5.1e10 nonces; prior laptop-scale exact walk models on M4 ran only hundreds of draws/s, so a local hunt is infeasible and rented GPU fleets are explicitly the published norm.

## 2026-12-20 — P4. Raise sampled-census cut budget (build-stage gain, failed end-to-end)

- Single source change: `census::BUDGET` 0.3 -> 0.6. Rationale: telemetry showed 459 gates never fired in 4,194,304 census shots with total executed-T mass 449.5, while the BUDGET=0.3 cut admitted only 283 gates saving 273.5 T. The Good-Turing price at the top zero-firing bucket is about 0.58 expected failing actions per 9,024-shot evaluation, below 0.6.
- Command: `./benchmark.sh --note "experiment: census cut budget 0.3 -> 0.6"` (Rust 1.93.0, Apple M5, 10 cores).
- Build completed and packed Q=1223 with 10,197,437 emitted ops, 38,565,030 bytes compressed ops.bin, SHA-256 `e239e3baee0a5cbc7fb059a36031d28ad76e353a1c97832107ed10e9e3bfee76`.
- Census changed as intended: `texec=715443.2`, `thr=2.500e-1`, `cut=459`, `del=124` (remaining are CCZ->CZ/CX or CCX->CX downgrades), `cut_t=449.5`, validation `check_mism=18.14`, `check_phase=13.98`, `check_hit=0.654`, `check_hit_ok=0.551`; census stage took 179.5 s of build.
- Measured average executed Toffoli improved further than the linear estimate: `714,994.815` (baseline `715,175.605`, delta `-180.790`; rounded `714,995`). Hypothetical Q*T would be `1223 * 714,995 = 874,438,885` (baseline `874,660,248`, delta `-221,363`) if the draw were clean.
- **Official 9,024-shot validation FAILED** on this changed stream's fresh draw: `classical mismatches 19`, `phase-garbage batches 11`, `ancilla-garbage batches 0`. First reported failure: shot 923, classical mismatch. `results.tsv` row was appended automatically with FAIL. `score.json` was not produced. This matches the expected fresh-circuit failure rate (λ≈24.66; cutting more gates raises risk slightly).
- Conclusion: the Toffoli gain is real at build/execution level, but an unsearched approximate circuit is invalid. Changing the stream re-randomizes the SHAKE-derived 567 KB of scalar seed material; the old clean nonce no longer applies. With no local prefilter/GPU fleet, a clean replacement nonce is not reachable in this session. The candidate is kept only as a transparent negative-result archive; it is not a valid improvement claim.

