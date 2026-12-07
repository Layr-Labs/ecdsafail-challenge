# Phase Toffoli: a narrower compare in a late forward tick

Unit r.3 tried to lower the expected Toffoli of divide at the same peak of 1,227 qubits. The try failed. The circuit
is back at the base. All scores are means of 16 draws (`python3 -m bench test oracles/frontier.json`).

The run lands only the census cut of r.1 (memory/post-pass.md). Unit r.3 gives only notes.

## The base

- Score 885,405,194, Toffoli 721,601.6, 16.5 mismatches, 10.4 phase batches.
- The frontier oracle asks for a mean score below 885,397,697 (about -6 Toffoli).

## Re-anchor of g1_equiv.txt and e1_rare.txt (peak/anchor.rs)

The two tables save 312 Toffoli (memory/divide-peak.md), but a SHA3 hash binds them to the whole base stream.
peak/anchor.rs replaces this hash with block hashes:

- peak/base_blocks.txt holds a hash and a start fingerprint of each 65,536-op block of the base stream (189 blocks).
- `segments` finds each base block in the new stream, also at a shifted position (radius 2^21 ops).
- `run` keeps a table row only when its expected ops are fully in one found segment. It checks the expected ops
  of each kept row, and counts the Toffoli of the dropped rows.

On the base stream, the anchor finds 1 segment over all 12,361,778 ops and keeps all 616 rows. The score is the
same as the base, op for op. The file is not compiled now. Its header tells how to connect it again.

## Try 1: LL_CMPF -1 on tick 120 (corpus: bc74166b set the LL_CMPF bands)

The recipe change was `LL_CMPF=...,111-119:1,120-123:-1`. Tick 120 moves from the +1 band to the -1 band.

| Measurement | Base | Try 1 |
| --- | ---: | ---: |
| Divide, Toffoli in the stream | 355,406 | 355,362 |
| Divide, expected Toffoli | 340,850.0 | 340,826.0 |
| g1_equiv.txt rows dropped (Toffoli lost) | 0 | 435 of 437 (140) |
| e1_rare.txt rows dropped (Toffoli lost) | 0 | 120 of 179 (120) |
| Mean score | 885,405,194 | 885,679,658 |
| Mismatches | 16.5 | 18.1 |
| Phase batches | 10.4 | 12.7 (over the 12.22 level) |

The tick saves 24 expected Toffoli. But the tick takes one temporary wire less, so the LIFO free list leaves the
tick in a different order. Thus all later ops get other qubit labels, and the anchor keeps only 4,063,232 ops (2
segments). The lost rows cost 260 Toffoli, which is much more than the gain.

## Try 2: allocator pin and relabel after tick 120

- At the end of tick 120, the base holds wires 0x4bd and 0x4bb. Try 1 holds 0xbc and 0x4c1 in their place.
- A pin set the allocator to the state of the base at the end of the tick. It also swapped the labels of the two
  wire pairs (0xbc with 0x4bb, 0x4c1 with 0x4bd), from the start of the tick to the start of square.
- The four wires were free at the start of the tick in the builder.

Result: 4,533 mismatches and 141 phase batches, also with the two tables off. Thus the relabel itself is not
correct. The cause is not known. The anchor then found 6 segments (5,373,952 ops): the rest of divide matched, but
blocks 0 and 1, square and multiply did not match. The relabel was removed.

## Lessons

- A change in divide drops almost all rows of the two tables, because the labels of each later op change.
  The Toffoli that the rows save, by the op position in millions:
  - g1_equiv.txt (142): 5.5 to 6.0 = 104, 4.0 to 5.5 = 10, 6.0 to 6.5 = 10, 7.5 to 8.5 = 14, other = 4.
  - e1_rare.txt (179): 0 to 2 = 56, 3.5 to 4.5 = 20, 5 to 7 = 56, 7.5 to 10 = 31, 11 to 12.5 = 16.
  - A change at op 11.5 million or later drops at most about 18 Toffoli of rows.
- A change that gives a gain only when it is local must keep the free list of the base. A pin of the free list
  is not sufficient when the change also moves a live wire.
- A late post-pass (cond_pass, hold_pass, the post_e1 passes) can change ops far before the change. In try 2,
  blocks 0 and 1 changed for a change at op 4,053,660.
- The next try needs the tool that made the two tables, or a gain of more than 312 Toffoli that is not bound to
  the stream.
