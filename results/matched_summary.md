# Matched-statistics experiments (auto-generated)

## Tseitin twins: same graph, odd vs even total charge
variable_signature ignores per-clause sign profiles; wl_hash is 1-WL on the literal-clause graph.
| pair | member | sat | n | m | cyclomatic | sb_up | wb_up | depth_up | signature | variable_signature | wl_hash |
|---|---|---|---|---|---|---|---|---|---|---|---|
| tseitin-ladder-3 | odd | False | 9 | 24 | 4 | 4 | - | 4 | fa2535f2223d | fac1ce7c2532 | fe4f2e73676d |
| tseitin-ladder-3 | even | True | 9 | 24 | 4 | 4 | 4 | 4 | a225c50649e5 | fac1ce7c2532 | fe4f2e73676d |
| tseitin-ladder-4 | odd | False | 12 | 32 | 5 | 5 | - | 5 | 44a95107813f | 3f1f37484fa5 | 21b2b226a6d8 |
| tseitin-ladder-4 | even | True | 12 | 32 | 5 | 5 | 5 | 5 | 81530f181deb | 3f1f37484fa5 | 21b2b226a6d8 |
| tseitin-ladder-5 | odd | False | 15 | 40 | 6 | 6 | - | 6 | 703c64c58f97 | 073d1e8bd158 | 0a0ed374cf4a |
| tseitin-ladder-5 | even | True | 15 | 40 | 6 | 6 | 6 | 6 | 1914833f45f2 | 073d1e8bd158 | 0a0ed374cf4a |
| tseitin-regular3-6 | odd | False | 9 | 24 | 4 | 4 | - | 4 | fa2535f2223d | fac1ce7c2532 | fe4f2e73676d |
| tseitin-regular3-6 | even | True | 9 | 24 | 4 | 4 | 4 | 4 | a225c50649e5 | fac1ce7c2532 | fe4f2e73676d |
| tseitin-regular3-8 | odd | False | 12 | 32 | 5 | 5 | - | 5 | 44a95107813f | 3f1f37484fa5 | 21b2b226a6d8 |
| tseitin-regular3-8 | even | True | 12 | 32 | 5 | 5 | 5 | 5 | 81530f181deb | 3f1f37484fa5 | 21b2b226a6d8 |
| tseitin-regular3-10 | odd | False | 15 | 40 | 6 | 6 | - | 6 | 703c64c58f97 | 073d1e8bd158 | 0a0ed374cf4a |
| tseitin-regular3-10 | even | True | 15 | 40 | 6 | 6 | 6 | 6 | 1914833f45f2 | 073d1e8bd158 | 0a0ed374cf4a |

## XOR-chain miters: ladder-like input order vs signature-matched random order (both UNSAT)
| pair | member | sat | n | sb_up | depth_up | graph_cyclomatic | graph_adaptive_exact | signature | wl_hash |
|---|---|---|---|---|---|---|---|---|---|
| miter-4 | shifted | False | 11 | 4 | 4 | 4 | 4 | 925815e0759a | 748ace7e2c0b |
| miter-4 | random | False | 11 | 4 | 4 | 4 | 4 | 925815e0759a | 748ace7e2c0b |
| miter-5 | shifted | False | 14 | 5 | 5 | 5 | 5 | 83f1e0f22719 | e1ced1834573 |
| miter-5 | random | False | 14 | 5 | 5 | 5 | 5 | 83f1e0f22719 | 47405baaa701 |
| miter-6 | shifted | False | 17 | 6 | 5 | 6 | 5 | d26bc4459549 | 3f0e78cd291f |
| miter-6 | random | False | 17 | 6 | 6 | 6 | 6 | d26bc4459549 | 3f0e78cd291f |
| miter-7 | shifted | False | 20 | 7 | 6 | 7 | 6 | 8146c809f860 | 0906be5be7b6 |
| miter-7 | random | False | 20 | 7 | 6 | 7 | 6 | 8146c809f860 | d457b2bd30f3 |
| miter-8 | shifted | - | 23 | - | - | 8 | 6 | 94bc93cd3a71 | a1d3b05c8687 |
| miter-8 | random | - | 23 | - | - | 8 | 7 | 94bc93cd3a71 | e2bde81167d1 |
| miter-10 | shifted | - | 29 | - | - | 10 | 7 | 66ec88eb9f2a | 2ebbe2ae384b |
| miter-10 | random | - | 29 | - | - | 10 | 8 | 66ec88eb9f2a | ca0215844d9a |
| miter-12 | shifted | - | 35 | - | - | 12 | 7 | 4078e84cb68c | cff45aa0f386 |
| miter-12 | random | - | 35 | - | - | 12 | 9 | 4078e84cb68c | 236ae06b9556 |

## Statistic-preserving hill climbs on random 3-CNF (objective: exact strong UP-backdoor)
| n | ratio | seed | start_sb_up | min_sb_up | max_sb_up | start_sat | min_formula_sat | max_formula_sat | same_signature | same_wl_hash | evaluations |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 10 | 4.26 | 0 | 5 | 2 | 6 | True | True | True | True | False | 502 |
| 10 | 4.26 | 1 | 3 | 2 | 5 | True | True | True | True | False | 305 |
| 10 | 4.26 | 2 | 3 | 2 | 5 | True | True | True | True | False | 502 |
| 10 | 4.26 | 3 | 4 | 2 | 6 | True | True | True | True | False | 502 |
| 10 | 6 | 0 | 2 | 2 | 3 | False | False | True | True | False | 502 |
| 10 | 6 | 1 | 2 | 2 | 3 | False | False | False | True | False | 427 |
| 10 | 6 | 2 | 3 | 2 | 4 | True | True | True | True | False | 400 |
| 10 | 6 | 3 | 2 | 2 | 3 | False | False | True | True | False | 502 |
| 12 | 4.26 | 0 | 5 | 3 | 5 | True | True | True | True | False | 472 |
| 12 | 4.26 | 1 | 3 | 2 | 4 | True | True | True | True | False | 502 |
| 12 | 4.26 | 2 | 4 | 2 | 5 | True | True | True | True | False | 502 |
| 12 | 4.26 | 3 | 3 | 2 | 5 | False | False | True | True | False | 502 |
| 12 | 6 | 0 | 2 | 2 | 3 | False | False | False | True | False | 502 |
| 12 | 6 | 1 | 2 | 2 | 3 | True | True | True | True | False | 502 |
| 12 | 6 | 2 | 2 | 2 | 3 | False | False | False | True | False | 502 |
| 12 | 6 | 3 | 3 | 2 | 3 | False | False | False | True | False | 502 |
