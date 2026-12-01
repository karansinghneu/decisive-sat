#!/usr/bin/env python3
"""Cross-check gsolver (kernel + nauty + iterative deepening) against literal brute force."""
import random, time, itertools
from gsolver import Solver, circular_ladder, ladder_segment, C1, s_rec
from brute import make


def relabel(n, E, rng):
    p = list(range(n)); rng.shuffle(p)
    E2 = [(p[u], p[v]) if rng.random() < .5 else (p[v], p[u]) for u, v in E]
    rng.shuffle(E2)
    return n, E2


def check(name, n, E, prune=False, expect=None):
    t = time.time()
    b = make(E, prune_pendant=prune)()
    tb = time.time() - t
    t = time.time()
    s = Solver().value(n, E)
    ts = time.time() - t
    rng = random.Random(hash(name) & 0xffff)
    s2 = Solver().value(*relabel(n, E, rng))
    ok = (b == s == s2) and (expect is None or expect == b)
    print(f"{name:28s} m={len(E):3d} brute={b} solver={s} relabelled={s2} expect={expect} "
          f"{'OK' if ok else 'MISMATCH'} (brute {tb:.1f}s, solver {ts:.2f}s)", flush=True)
    return ok


def cycle(n):
    return n, [(i, (i + 1) % n) for i in range(n)]


def complete(n):
    return n, list(itertools.combinations(range(n), 2))


def theta(*lens):
    # two poles 0,1 joined by internally disjoint paths of given lengths
    E = []; n = 2
    for L in lens:
        prev = 0
        for _ in range(L - 1):
            E.append((prev, n)); prev = n; n += 1
        E.append((prev, 1))
    return n, E


allok = True
for k in range(3, 7):
    allok &= check(f"cycle C{k}", *cycle(k), expect=1)
allok &= check("K4", *complete(4), expect=3)
allok &= check("K5", *complete(5), expect=6)
allok &= check("bowtie", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], expect=2)
allok &= check("friendship F3", 7, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 0)], expect=3)
allok &= check("friendship F4", 9, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 0), (0, 7), (7, 8), (8, 0)], expect=4)
for lens in [(1, 2, 3), (2, 2, 2), (2, 3, 4), (1, 2, 2, 2), (2, 2, 2, 2), (3, 3, 3, 3, 3)]:
    allok &= check(f"theta{lens}", *theta(*lens))
allok &= check("K33", 6, [(a, b) for a in range(3) for b in range(3, 6)])
pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
allok &= check("Petersen", 10, pet)
# multigraphs with loops / parallel edges
allok &= check("loop", 1, [(0, 0)], expect=1)
allok &= check("dumbbell", 2, [(0, 0), (1, 1), (0, 1)], expect=2)
allok &= check("triple-loop path", 3, [(0, 0), (1, 1), (2, 2), (0, 1), (1, 2)])
allok &= check("4 parallel", 2, [(0, 1)] * 4)
allok &= check("prism k=1 (multi)", *circular_ladder(1))
allok &= check("prism k=2 (multi)", *circular_ladder(2))
for k in range(3, 7):
    allok &= check(f"circular ladder k={k}", *circular_ladder(k), expect=C1(k))
for k in range(7, 9):
    allok &= check(f"circular ladder k={k} (pr)", *circular_ladder(k), prune=True, expect=C1(k))
for L in range(1, 9):
    allok &= check(f"segment L={L}", *ladder_segment(L), prune=(L > 6), expect=s_rec(L))
# random graphs / multigraphs
rng = random.Random(1)
for t in range(150):
    n = rng.randint(2, 8)
    m = rng.randint(n, min(14, n + 9))
    E = []
    for _ in range(m):
        u = rng.randrange(n); v = rng.randrange(n) if rng.random() > .05 else u
        E.append((u, v))
    allok &= check(f"random#{t} n={n}", n, E)
print("ALL OK" if allok else "SOME MISMATCH")
