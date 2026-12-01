# independent/ladders: second solver and proof checks for Theorem C1

This folder supports Theorem C1 in [`../../REPORT.md`](../../REPORT.md) §6: the exact value of the
forest game on circular ladders and ladder segments,

    g_forest(C_k × K₂) = 2 + ⌈log₂ k⌉ + ⌈log₂(k/3)⌉   (k ≥ 3),
    g_forest(P_L × K₂) =     ⌈log₂ L⌉ + ⌈log₂(L/3)⌉   (L ≥ 2).

The code was written from scratch during an independent audit (2026-11-30). It **shares no code
with `decisive_sat/`** and does not import it. Its solver uses only the generic bounds
`1 + ⌈log₂ c⌉ ≤ g ≤ c`, never the ladder formula or the potential bound, so its ladder values are
independent evidence for the theorem.

## Requirements

Python 3.11+ with `pynauty` (nauty canonical labelling) and `networkx`. `pynauty` is **not** in the
main `requirements.txt`; install it in a separate environment:

```bash
/usr/bin/env python3 -m venv .venv-ladders
.venv-ladders/bin/pip install pynauty networkx
```

Run every command below from this folder (`cd independent/ladders`) with that interpreter.

## Scripts

| script | what it does |
|---|---|
| `gsolver.py` | main exact solver for `g_forest`: kernel multigraph (2-core, degree-2 vertices suppressed), one move per edge orbit of the automorphism group, iterative deepening on `g ≤ d`, exact transposition table keyed by nauty canonical forms |
| `brute.py` | literal brute force from the definition of the game (no kernel, no bounds) |
| `solver_plain.py` | a third exact solver: no kernel, no nauty, no symmetry; states are sets of original edge ids |
| `validate.py` | compares `brute.py`, `gsolver.py` and `gsolver.py` on a randomly relabelled copy on 187 graphs (cycles, K₄, K₅, theta graphs, K₃,₃, Petersen, multigraphs with loops, ladders k ≤ 8, segments L ≤ 8, 150 random multigraphs) |
| `run_ladders.py` | exact values for circular ladders (`circ`) or segments (`seg`) in a range |
| `analyze_moves.py` | lists every optimal first move (and second move after a rim cut) |
| `potential_check.py` | machine check of the structure and transition lemmas of the proof (`exhaustive k`, `random k trials p`) and of the bound `g ≥ ⌈log₂ F⌉` against exact values (`gbound k trials p`) |
| `arith_check.py` | exact-integer check of the arithmetic facts about the weight function f and of the closed form |
| `potential_bound.py` | exploratory: the largest weight compatible with the two transition inequalities, compared with s(L); not part of the proof |

## Commands

```bash
python validate.py                         # 187 cases, "ALL OK" at the end (~1 min)
python solver_plain.py circ 3 12           # third solver on circular ladders
python run_ladders.py circ 3 24            # exact values (k = 3…34 takes ~25 min in total)
python run_ladders.py seg 2 24
python potential_check.py exhaustive 5     # all 2^15 subgraphs of C_5 × K₂ (k = 6: ~262k subgraphs)
python potential_check.py random 12 1500 0.85
python potential_check.py gbound 8 300 0.85
python arith_check.py 1500                 # arithmetic lemmas (M ≤ 1500) and closed form (L < 30000)
python analyze_moves.py 14
```

## Logs

The `*.log` files are the outputs of the runs reported in REPORT.md §5.5 and §6: `circ.log`
(k = 3…34), `seg.log` (L = 2…36), `plain_circ.log` and `plain_seg.log` (third solver),
`validate.log` (187/187 OK), `moves.log`, `pc_ex6.log` (exhaustive k = 6), `pc_rand.log` (random
subgraphs, k = 7…20) and `pc_gb.log` (bound vs exact g). The exhaustive checks for k = 3, 4, 5 were
printed to the console only; rerun them with the command above.

The machine checks are evidence for the hand proof, not part of it.
