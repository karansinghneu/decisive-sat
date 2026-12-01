# Competing definitions of K on canonical formulas (auto-generated)

eval_* = query measures of evaluating f_F (D, max certificate C, min certificate, sensitivity);
min_implicant = smallest partial assignment all of whose completions satisfy F;
wb/sb/depth = weak backdoor / strong backdoor / adaptive depth relative to a propagator
(none = only falsified/satisfied clauses; up = unit propagation; fl = failed literals; gauss = UP + GF(2) elimination).
The omniscient status oracle would give 0 for every row.

| example | n_used | m | sat | eval_D | eval_C | eval_Cmin | eval_s | min_implicant | wb_up | sb_none | depth_none | sb_up | depth_up | leaves_up | sb_fl | depth_fl | sb_gauss | depth_gauss | backbone | independent_support |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| PHP(4->3) | 12 | 22 | False | 0 | 0 | 0 | 0 | - | - | 12 | 7 | 4 | 3 | 6 | 1 | 1 | 4 | 3 | - | 0 |
| Tseitin K4 odd | 6 | 16 | False | 0 | 0 | 0 | 0 | - | - | 6 | 5 | 3 | 3 | 8 | 2 | 2 | 0 | 0 | - | 0 |
| Tseitin K4 even | 6 | 16 | True | 6 | 6 | 3 | 6 | 6 | 3 | 6 | - | 3 | 3 | 8 | 3 | 3 | 0 | 0 | 0 | 3 |
| Tseitin ladder4 odd | 12 | 32 | False | 0 | 0 | 0 | 0 | - | - | 12 | 7 | 5 | 5 | 32 | 4 | 4 | 0 | 0 | - | 0 |
| Tseitin ladder4 even | 12 | 32 | True | 12 | 12 | 3 | 12 | 12 | 5 | 12 | - | 5 | 5 | 32 | 5 | 5 | 0 | 0 | 0 | 5 |
| parity (direct) n=6 | 6 | 32 | True | 6 | 6 | 6 | 6 | 6 | 5 | 6 | - | 5 | 5 | 32 | 5 | 5 | 0 | 0 | 0 | 5 |
| complete formula n=5 | 5 | 32 | False | 0 | 0 | 0 | 0 | - | - | 5 | 5 | 4 | 4 | 16 | 3 | 3 | 0 | 0 | - | 0 |
| implication chain n=10 | 10 | 11 | False | 0 | 0 | 0 | 0 | - | - | 10 | 4 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | - | 0 |
| pebbling pyramid h=4 | 10 | 11 | False | 0 | 0 | 0 | 0 | - | - | 10 | 5 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | - | 0 |
| disjoint pairs k=5 | 10 | 5 | True | 10 | 5 | 2 | 5 | 5 | 5 | 10 | - | 5 | 5 | 32 | 5 | 5 | 5 | 5 | 0 | 10 |
| escape hatch (ladder3) | 10 | 24 | True | 1 | 1 | 1 | 1 | 1 | 1 | 10 | - | 5 | 5 | 17 | 4 | 4 | 5 | 5 | 1 | 9 |
| AND-chain(6) = 0 | 11 | 16 | True | 11 | 11 | 1 | 11 | 6 | 1 | 11 | - | 5 | 3 | 6 | 5 | 3 | 5 | 3 | 1 | 6 |
| random 3-CNF UNSAT n=10 | 10 | 60 | False | 0 | 0 | 0 | 0 | - | - | 8 | 5 | 2 | 2 | 4 | 1 | 1 | 2 | 2 | - | 0 |
| random 3-CNF SAT n=10 | 10 | 40 | True | 10 | 10 | 1 | 10 | 10 | 2 | 10 | - | 3 | 2 | 4 | 1 | 1 | 3 | 2 | 10 | 0 |
