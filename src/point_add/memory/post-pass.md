# Post-pass: a census cut at the end of post_e1_opt

Unit r.1. The stage is `census::cut` in `src/point_add/post_e1_opt/census.rs`. It is the last step of
`post_e1_opt::apply`, after `g1_equiv.txt` and `e1_rare.txt`. It has no table bound to the stream. It computes its
edits from the stream at build time.

## What the stage does

1. It simulates the final stream on 4,194,304 shots (1,024 blocks of 4,096 shots, on all threads). The inputs are
   random secp256k1 pairs. The measurement results are random, as in the evaluator.
2. For each CCX and CCZ it counts the executed shots, the firings, and the firings of each two-qubit downgrade
   (CCX to CX on one control, CCZ to CZ on two of its qubits).
3. A gate is a candidate when its best option (delete or downgrade) never fires. The candidates go in the sequence of
   their independence rate (the product of the control rates, with one added to each count).
4. The price is a Good-Turing estimate: 9,024 x (the gates that fire on one census shot, below the same rate) /
   census shots. The cut stops at 0.3 expected failing shots for each evaluation.
5. A check on new shots counts the shots that the cut changes. It does not change the cut.

The census also checks the base circuit on each shot. Its failure level agrees with the evaluator, thus the simulator
is correct: Toffoli mean 721,604.4 (evaluator 721,601.7), 17.26 mismatches and 11.36 phase batches for each 9,024
shots.

## Results (16 draws, `python3 -m bench test oracles/frontier.json`, qubits 1,227 in each run)

| Try | Cut | Mean score | Mean Toffoli | Mean mismatches | Mean phase batches | Frontier oracle |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Frontier (base) | 0 | 885,405,194 | 721,601.7 | 16.50 | 10.38 | fails |
| 65k-shot census, uniform Good-Turing price | 4 gates | 885,401,743 | 721,598.8 | 17.12 | 11.50 | FAIL (score) |
| 2M-shot census, held-out price, tie bug | 66 gates | 885,323,752 | 721,535.2 | 18.50 | 10.56 | FAIL (mismatches) |
| 2M-shot census, held-out price | 4 gates | 885,404,887 | 721,601.4 | 17.19 | 12.00 | FAIL (score) |
| 4.2M-shot census, Good-Turing price by rate | 124 gates | 885,254,963 | 721,479.2 | 18.88 | 12.06 | FAIL (mismatches) |
| Same, R also takes a random value (final) | 124 gates | 885,256,804 | 721,480.7 | 16.06 | 11.44 | PASS |

The last two rows cut the same class of gates (all 124 candidates, 123.5 Toffoli). The streams are different, so the
draws have different measurement results. The difference of the failures (18.88 against 16.06) is draw noise. The
standard error of a 16-draw failure mean is about 1.0.

The census of the final run: k0 = 124 gates (123.5 Toffoli), k1 = 124, k2 = 122, k3 = 146. The Good-Turing price of
all 124 candidates is 0.27 failing shots for each evaluation. On 1,048,576 new shots, the cut changed 0.370 shots for
each 9,024, and 0.258 of these shots had no other failure. Thus the cut adds about 0.26 failures for each evaluation.

## What we learned

- The held-out price (select on one half, count on the other half) is too high by a factor of about 6. Each half has
  only half of the shots, so it selects gates that fire at a rate of about 1e-6.
- The independence rate is 0 for many candidates (one control never is 1). Without the +1 smoothing, a large tie
  group enters the cut at one time.
- A 2M-shot census gives k0 = 288 and k1 = 255. The Good-Turing price of all 288 is 1.15 failures. A 4.2M-shot census
  makes the candidate set clean: k0 = k1 = 124.
- The frontier stream already sits near the failure limit: 17.26 mismatches and 11.36 phase batches in our census,
  against the limits 18.22 and 12.22. Thus a frontier pass of any changed stream depends on draw noise. The cut adds
  only about 0.26 of the about 1.0 noise.
- Build time of the stage: 25 s for the census on 18 threads, and about 2 s for the check.

## Earlier tries in the corpus

- bc74166b-5b04-4828-9a0b-c2d91724e933 (zuiris): `e1_rare.txt`, the top 200 rare gates from a 7.67M-shot census,
  -195.50 T and +0.225 failures. Our stage runs after this table and finds the gates that remain.
- 74d3cdbd-bbd5-4e58-9748-f3353b9763ba (odinfree): 486 never-fire CCX in a 577k-shot census gave about 447 T, but
  +4.6 classical and +1.4 phase failures. Their census had no measurement randomness. Ours has it, and a larger sample.
- 0c7f6650-6cba-4810-aa4a-ff1c5ed985b1 (gopikannappan), df11ac0c-18e0-4ea6-880c-e3e75da07b92 (gnuchev) and
  46ae05c5-afc3-4787-add8-1208f74ac582 (Champollion9012): priced rare-fire tables bound to one stream.

## Next steps

- A larger census (8M shots, about 50 s) can find more candidates at the same price.
- The nonce search must find a clean sample for this stream. The added 0.26 failures make a clean nonce about
  e^0.26 = 1.3 times rarer.
