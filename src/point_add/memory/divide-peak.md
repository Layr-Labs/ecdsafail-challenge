# Divide peak: 1226 qubits

Unit r.2 tried to lower the peak from 1,227 to 1,226 qubits. The try failed. All numbers are means of 16 draws.

## Measurements

| Try | Toffoli | Score | Mismatches |
| --- | ---: | ---: | ---: |
| (1) Base, 1,227 qubits | 721,601 | 885,405,194 | 16.5 |
| (2) Caps at 1,227, without g1_equiv.txt and e1_rare.txt | 721,913 | - | 18.0 |
| (3) Caps at 1,226, without the tables | 722,456 | 885,731,056 | 18.3 |

- Try (2) shows that the two tables save 312 Toffoli.
- In try (3), the lower cap costs 543 Toffoli: divide +248, multiply +281, square +3.

## Why the tables do not move to the 1226 stream

- (4) A replay of the tables at shifted positions, without a check, matched 429 of the 616 rows. But 9,011 of
  9,024 shots failed, because the cap changes the qubit labels.
- (5) A local symbolic check (hashed values and a phase polynomial) refuted all 616 rows, also on the bound 1227
  stream. Many rows are correct only as a group.
- (6) An exact qubit relabel of the final stream gives no gain. 715 qubits that are not in a register are
  occupied at the peak, in 1,882 peak episodes. Only 18 episodes have a redundant copy.

## Closest corpus tries

- e82920ea, 420c7aad, e922a152: 1,226 qubits.
- 3e074db5: back to 1,227 qubits, -751 Toffoli.

## Conclusion

1226 passes only if the tool that made g1_equiv.txt and e1_rare.txt recovers 272 or more of their 312 Toffoli on
the 1226 stream. This tool is not in the repository.
