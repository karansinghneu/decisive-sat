"""Hypothesis tests over results/prior_art/computations.csv -> computations_summary data.

    python3 -m decisive_sat.prior_art_summary        # prints markdown fragments
"""

from __future__ import annotations

import csv
import math
from collections import Counter, defaultdict
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "results" / "prior_art"


def load(path: Path = OUT / "computations.csv") -> list[dict]:
    with path.open() as handle:
        return list(csv.DictReader(handle))


def num(row: dict, key: str):
    value = row.get(key, "")
    if value in ("", "inf", None):
        return None
    return float(value) if "." in value else int(value)


def label(row: dict) -> str:
    return f"{row['graph_id']} (v={row['v']}, m={row['m']}, g6 `{row['graph6']}`)"


def compare(rows, left, right, transform=lambda x: x):
    """(checked, missing, counterexamples sorted by (m, v))."""
    checked, missing, bad = 0, 0, []
    for row in rows:
        a, b = num(row, left), num(row, right)
        if a is None or b is None:
            missing += 1
            continue
        checked += 1
        if a != transform(b):
            bad.append(row)
    bad.sort(key=lambda r: (int(r["m"]), int(r["v"])))
    return checked, missing, bad


def functional(rows, target, source):
    """Is ``target`` a function of ``source``?  Returns mapping source -> Counter(target)."""
    table = defaultdict(Counter)
    for row in rows:
        a, b = num(row, target), num(row, source)
        if a is not None and b is not None:
            table[b][a] += 1
    return dict(sorted(table.items()))


def main() -> None:
    rows = load()
    print(f"rows: {len(rows)}")
    families = Counter(r["family"] for r in rows)
    print("families:", dict(families))
    for key in ("g_forest", "g_edgeless", "edge_rank", "ed_F", "edge_rank_core", "ed_line_forests",
                "block_deletion_depth", "ed_F_vertex", "treedepth", "tw", "pw", "bisection_width",
                "edge_expansion"):
        miss = [r["graph_id"] for r in rows if r[key] == ""]
        print(f"missing {key}: {len(miss)} {miss[:12]}")

    def report(name, left, right, transform=lambda x: x, subset=None):
        sub = rows if subset is None else [r for r in rows if subset(r)]
        checked, missing, bad = compare(sub, left, right, transform)
        print(f"\n## {name}: checked {checked}, missing {missing}, counterexamples {len(bad)}")
        for r in bad[:8]:
            print(f"  {label(r)}: {left}={r[left]} {right}={r[right]}")

    report("g_edgeless == edge_rank", "g_edgeless", "edge_rank")
    report("g_forest == ed_F", "g_forest", "ed_F")
    report("g_forest == ed_line_forests", "g_forest", "ed_line_forests")
    report("g_forest == ed_line_forests + 1", "g_forest", "ed_line_forests", lambda x: x + 1)
    report("g_forest == block_deletion_depth", "g_forest", "block_deletion_depth")
    report("g_forest == edge_rank_core", "g_forest", "edge_rank_core")

    print("\n## g_forest as a function of edge_rank_core (cyclic graphs):")
    cyclic = [r for r in rows if int(r["c"]) >= 1]
    for key, counter in functional(cyclic, "g_forest", "edge_rank_core").items():
        print(f"  er_core={key}: {dict(sorted(counter.items()))}")
    print("\n## g_forest - ed_line_forests distribution:", Counter(
        num(r, "g_forest") - num(r, "ed_line_forests") for r in rows
        if num(r, "g_forest") is not None and num(r, "ed_line_forests") is not None))
    tri = [r for r in rows if num(r, "g_forest") is not None and num(r, "ed_line_forests") is not None
           and num(r, "g_forest") != num(r, "ed_line_forests")]
    print("   examples with difference:", [label(r) for r in sorted(tri, key=lambda r: int(r["m"]))[:5]])

    # inequalities
    def inequality(name, predicate, needed):
        sub = [r for r in rows if all(num(r, k) is not None for k in needed)]
        bad = sorted((r for r in sub if not predicate(r)), key=lambda r: (int(r["m"]), int(r["v"])))
        print(f"\n## {name}: checked {len(sub)}, violations {len(bad)}")
        for r in bad[:5]:
            print("  ", label(r), {k: r[k] for k in needed})

    g = lambda r, k: num(r, k)
    inequality("block_deletion_depth <= g_forest <= ed_line_forests+1 <= edge_rank_core+1",
               lambda r: g(r, "block_deletion_depth") <= g(r, "g_forest") <= g(r, "ed_line_forests") + 1,
               ["block_deletion_depth", "g_forest", "ed_line_forests"])
    inequality("g_forest <= edge_rank_core", lambda r: g(r, "g_forest") <= g(r, "edge_rank_core"),
               ["g_forest", "edge_rank_core"])
    inequality("1+ceil(log2 c) <= g_forest <= c (c>=1)",
               lambda r: g(r, "c") == 0 or g(r, "lb_1_plus_ceil_log2_c") <= g(r, "g_forest") <= g(r, "c"),
               ["g_forest", "c", "lb_1_plus_ceil_log2_c"])
    inequality("g_forest >= tw", lambda r: g(r, "g_forest") >= g(r, "tw"), ["g_forest", "tw"])
    inequality("g_forest >= tw when c >= 2", lambda r: g(r, "c") < 2 or g(r, "g_forest") >= g(r, "tw"),
               ["g_forest", "tw", "c"])
    inequality("g_forest >= pw when c >= 2", lambda r: g(r, "c") < 2 or g(r, "g_forest") >= g(r, "pw"),
               ["g_forest", "pw", "c"])
    inequality("g_forest >= bisection_width", lambda r: g(r, "g_forest") >= g(r, "bisection_width"),
               ["g_forest", "bisection_width"])
    inequality("g_forest >= treedepth - 1", lambda r: g(r, "g_forest") >= g(r, "treedepth") - 1,
               ["g_forest", "treedepth"])
    inequality("g_forest <= treedepth * ceil(log2 v) (v>=2)",
               lambda r: g(r, "v") < 2 or g(r, "g_forest") <= g(r, "treedepth") * math.ceil(math.log2(g(r, "v"))),
               ["g_forest", "treedepth", "v"])
    print("\n## g_forest - bisection_width by family:",
          {f: dict(sorted(Counter(g(r, "g_forest") - g(r, "bisection_width") for r in rows
                                  if r["family"] == f and g(r, "bisection_width") is not None and g(r, "g_forest") is not None).items()))
           for f in sorted({r["family"] for r in rows})})
    inequality("g_forest >= tw - 1", lambda r: g(r, "g_forest") >= g(r, "tw") - 1, ["g_forest", "tw"])
    inequality("g_forest <= pw + ... (g_forest <= 2*pw)", lambda r: g(r, "g_forest") <= 2 * g(r, "pw"),
               ["g_forest", "pw"])
    inequality("g_forest >= ed_F_vertex", lambda r: g(r, "g_forest") >= g(r, "ed_F_vertex"),
               ["g_forest", "ed_F_vertex"])
    inequality("g_forest >= expansion*v/2 - 1",
               lambda r: g(r, "g_forest") >= g(r, "edge_expansion") * g(r, "v") / 2 - 1,
               ["g_forest", "edge_expansion", "v"])

    # tw ratios
    print("\n## tw ratios (graphs with c >= 2)")
    by_family = defaultdict(list)
    for r in rows:
        f, t, v = g(r, "g_forest"), g(r, "tw"), g(r, "v")
        if f is None or t is None or t < 1 or g(r, "c") < 2:
            continue
        by_family[r["family"]].append((f / t, f / (t * math.log2(v)), r))
        by_family["ALL"].append((f / t, f / (t * math.log2(v)), r))
    for family, values in by_family.items():
        lo = min(values, key=lambda x: x[0]); hi = max(values, key=lambda x: x[0])
        lo2 = min(values, key=lambda x: x[1]); hi2 = max(values, key=lambda x: x[1])
        print(f"  {family}: n={len(values)} g/tw in [{lo[0]:.3f} ({lo[2]['graph_id']}), {hi[0]:.3f} ({hi[2]['graph_id']})];"
              f" g/(tw log2 v) in [{lo2[1]:.3f} ({lo2[2]['graph_id']}), {hi2[1]:.3f} ({hi2[2]['graph_id']})]")

    # edgeless - forest gap
    print("\n## edge_rank - g_forest - ceil(log2 v)")
    gaps = defaultdict(list)
    for r in rows:
        e, f, v = g(r, "edge_rank"), g(r, "g_forest"), g(r, "v")
        if e is None or f is None:
            continue
        gap = e - f - math.ceil(math.log2(v)) if v > 1 else e - f
        gaps[r["family"]].append((gap, r))
        gaps["ALL"].append((gap, r))
        gaps[f"maxdeg={r['max_deg']}"].append((gap, r))
    for key, values in sorted(gaps.items()):
        hi = max(values, key=lambda x: (x[0], -int(x[1]["m"])))
        print(f"  {key}: n={len(values)} max gap {hi[0]} at {label(hi[1])}, min gap {min(x[0] for x in values)}")
    print("  cubic exhaustive, raw edge_rank - g_forest by n:",
          {n: Counter(g(r, "edge_rank") - g(r, "g_forest") for r in rows if r["family"] == "cubic"
                      and int(r["v"]) == n and g(r, "edge_rank") is not None and g(r, "g_forest") is not None)
           for n in sorted({int(r["v"]) for r in rows if r["family"] == "cubic"})})

    # C1
    print("\n## C1 (ladders)")
    for r in rows:
        if r["family"] == "circular_ladder":
            print(f"  k={int(r['v']) // 2}: g_forest={r['g_forest']} C1={r['c1_formula']} "
                  f"{'OK' if r['g_forest'] == r['c1_formula'] else ('MISSING' if r['g_forest'] == '' else 'FAIL')}")

    # correlations for cubic graphs at fixed n
    print("\n## Spearman correlation with g_forest, exhaustive cubic graphs at fixed n")
    try:
        from scipy.stats import spearmanr
    except ImportError:  # pragma: no cover
        spearmanr = None
    import numpy as np

    def spearman(x, y):
        if spearmanr is not None:
            return spearmanr(x, y).statistic
        def ranks(values):
            values = np.asarray(values, dtype=float)
            order = np.argsort(values, kind="stable")
            out = np.empty(len(values))
            out[order] = np.arange(len(values))
            for value in np.unique(values):  # average ranks over ties
                tie = values == value
                out[tie] = out[tie].mean()
            return out

        return float(np.corrcoef(ranks(x), ranks(y))[0, 1])

    for n in (12, 14, 16):
        sub = [r for r in rows if r["family"] == "cubic" and int(r["v"]) == n]
        if not sub:
            continue
        out = {}
        for key in ("tw", "pw", "girth", "bisection_width", "edge_expansion", "treedepth", "edge_rank",
                    "block_deletion_depth", "ed_F_vertex"):
            pairs = [(g(r, "g_forest"), g(r, key)) for r in sub if g(r, "g_forest") is not None and g(r, key) is not None]
            if len(pairs) > 5 and len({b for _, b in pairs}) > 1 and len({a for a, _ in pairs}) > 1:
                out[key] = round(spearman([a for a, _ in pairs], [b for _, b in pairs]), 3)
        dist = Counter(g(r, "g_forest") for r in sub)
        print(f"  n={n} ({len(sub)} graphs) g_forest distribution {dict(sorted((k, v) for k, v in dist.items() if k is not None))}"
              f" missing {dist.get(None, 0)}; rho: {out}")
        print("    g_forest by tw:", {k: dict(sorted(v.items())) for k, v in functional(sub, "g_forest", "tw").items()})
        print("    g_forest by bisection:", {k: dict(sorted(v.items())) for k, v in functional(sub, "g_forest", "bisection_width").items()})


if __name__ == "__main__":
    main()
