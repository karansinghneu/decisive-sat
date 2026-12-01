"""Driver for the prior-art comparison table (writes results/prior_art/).

    python3 -m decisive_sat.prior_art_run table --workers N
    python3 -m decisive_sat.prior_art_run crosscheck
    python3 -m decisive_sat.prior_art_run summarize
"""

from __future__ import annotations

import argparse
import csv
import math
import os
import random
import sys
import time
from multiprocessing import Pool
from pathlib import Path

import networkx as nx

from decisive_sat import prior_art as pa
from decisive_sat.measures import Budget, BudgetExceeded
from decisive_sat.tseitin_game import cyclomatic_number, forest_game_value, game_value

OUT = Path(__file__).resolve().parent.parent / "results" / "prior_art"
COLUMNS = [
    "family", "graph_id", "class_status", "v", "m", "c", "max_deg", "girth",
    "g_forest", "g_edgeless", "edge_rank", "ed_F", "edge_rank_core", "ed_line_forests", "block_deletion_depth", "ed_F_vertex", "treedepth",
    "tw", "pw", "ceil_log2_c", "lb_1_plus_ceil_log2_c", "feedback_edge_set", "bisection_width",
    "edge_expansion", "cotree_er_min", "cotree_er_max", "cotree_exhaustive", "c1_formula",
    "seconds", "skipped", "graph6",
]

BUDGETS = {
    "g_forest": 5_000_000,
    "g_edgeless": 3_000_000,
    "edge_rank": 3_000_000,
    "ed_F": 3_000_000,
    "edge_rank_core": 3_000_000,
    "ed_F_vertex": 3_000_000,
    "ed_line_forests": 3_000_000,
    "block_deletion_depth": 300_000,
    "treedepth": 3_000_000,
    "tw": 30_000_000,
    "pw": 30_000_000,
}


# wall-clock limit per measure (seconds); exceeding it also counts as "budget exceeded"
SECONDS = {"g_forest": 900}
DEFAULT_SECONDS = 240


class TimedBudget(Budget):
    """Node budget that also gives up after a wall-clock deadline."""

    def __init__(self, limit: int, seconds: float):
        super().__init__(limit)
        self.deadline = time.monotonic() + seconds

    def tick(self, amount: int = 1) -> None:
        super().tick(amount)
        if self.used & 1023 == 0 and time.monotonic() > self.deadline:
            raise BudgetExceeded("wall-clock limit exceeded")


def _exact(name, function, *args):
    try:
        return function(*args, TimedBudget(BUDGETS[name], SECONDS.get(name, DEFAULT_SECONDS)))
    except BudgetExceeded:
        return None


def analyse(task: tuple) -> dict:
    family, graph_id, status, graph6 = task
    graph = nx.from_graph6_bytes(graph6.encode())
    start = time.time()
    v, m = graph.number_of_nodes(), graph.number_of_edges()
    c = cyclomatic_number(graph)
    row = {
        "family": family, "graph_id": graph_id, "class_status": status, "v": v, "m": m, "c": c,
        "max_deg": max((d for _, d in graph.degree()), default=0),
        "girth": nx.girth(graph) if c else "inf",
        "ceil_log2_c": pa.ceil_log2(c) if c else "",
        "lb_1_plus_ceil_log2_c": 1 + pa.ceil_log2(c) if c else 0,
        "feedback_edge_set": c,
        "graph6": graph6,
    }
    # exhaustive cubic n >= 16 (4060 graphs): skip the slowest optional measures
    light = family == "cubic" and v >= 16
    skipped = ["edge_rank", "edge_rank_core", "ed_line_forests", "block_deletion_depth"] if light else []
    row["skipped"] = " ".join(skipped)
    row["g_forest"] = _exact("g_forest", forest_game_value, graph)
    # the generic (unreduced) reference solver of tseitin_game is slow; keep it to m <= 18
    row["g_edgeless"] = _exact("g_edgeless", lambda g, b: game_value(g, "edgeless", b), graph) if m <= 18 else None
    row["edge_rank"] = None if "edge_rank" in skipped else _exact("edge_rank", pa.edge_ranking_number, graph)
    row["ed_F"] = _exact("ed_F", pa.elimination_distance_forest_edges, graph)
    core = pa.two_core_graph(graph)
    row["edge_rank_core"] = None if "edge_rank_core" in skipped else _exact("edge_rank_core", pa.edge_ranking_number, core) if core.number_of_edges() else 0
    row["ed_line_forests"] = None if "ed_line_forests" in skipped else _exact("ed_line_forests", pa.elimination_distance_line_forests, graph)
    row["block_deletion_depth"] = None if "block_deletion_depth" in skipped else _exact("block_deletion_depth", pa.block_deletion_depth, graph)
    row["ed_F_vertex"] = _exact("ed_F_vertex", pa.vertex_elimination_distance_forest, graph)
    row["treedepth"] = _exact("treedepth", pa.treedepth, graph)
    row["tw"] = _exact("tw", pa.treewidth_exact, graph)
    row["pw"] = _exact("pw", lambda g, b: pa.pathwidth_exact(g, row["tw"] or 0, b), graph)
    row["bisection_width"] = pa.bisection_width_exact(graph)
    expansion = pa.edge_expansion_exact(graph)
    row["edge_expansion"] = "" if expansion is None else round(expansion, 6)
    if c and m <= 12:
        lo, hi, exhaustive = pa.cotree_edge_ranks(graph)
        row.update(cotree_er_min=lo, cotree_er_max=hi, cotree_exhaustive=exhaustive)
    if family == "circular_ladder":
        row["c1_formula"] = pa.ladder_c1(v // 2)
    row["seconds"] = round(time.time() - start, 3)
    return {k: ("" if row.get(k) is None else row.get(k, "")) for k in COLUMNS}


def g6(graph: nx.Graph) -> str:
    return nx.to_graph6_bytes(nx.convert_node_labels_to_integers(graph), header=False).decode().strip()


def tasks(max_cubic: int, min_cubic: int = 4, cubic_only: bool = False) -> list[tuple]:
    out = []
    for n in range(min_cubic, max_cubic + 1, 2):
        path = OUT / f"cubic_{n}.g6"
        lines = path.read_text().split()
        assert len(lines) == pa.A002851[n], (n, len(lines))
        for index, line in enumerate(lines):
            out.append(("cubic", f"cubic{n}_{index}", "exhaustive", line))
    if cubic_only:
        return out
    for index, graph in enumerate(nx.graph_atlas_g()):
        if graph.number_of_nodes() >= 1 and nx.is_connected(graph):
            out.append(("atlas", f"G{index}", "exhaustive", g6(graph)))
    rng = random.Random(2026)
    for n in (14, 16, 18, 20):
        for index in range(10):
            while True:
                graph = nx.random_regular_graph(3, n, seed=rng.randrange(1 << 30))
                if nx.is_connected(graph):
                    break
            out.append(("random_cubic", f"rc{n}_{index}", "sampled", g6(graph)))
    for k in range(3, 17):
        out.append(("circular_ladder", f"ladder{k}", "named", g6(nx.circular_ladder_graph(k))))
    for k in range(3, 11):
        out.append(("mobius_ladder", f"mobius{k}", "named", g6(nx.circulant_graph(2 * k, [1, k]))))
    for a, b in [(2, 3), (2, 5), (2, 8), (3, 3), (3, 4), (3, 5), (3, 6), (4, 4), (4, 5), (4, 6), (5, 5)]:
        out.append(("grid", f"grid{a}x{b}", "named", g6(nx.grid_2d_graph(a, b))))
    out.append(("named", "petersen", "named", g6(nx.petersen_graph())))
    out.append(("named", "heawood", "named", g6(nx.heawood_graph())))
    out.append(("named", "cube_Q3", "named", g6(nx.hypercube_graph(3))))
    out.append(("named", "K3_3", "named", g6(nx.complete_bipartite_graph(3, 3))))
    out.append(("named", "dodecahedron", "named", g6(nx.dodecahedral_graph())))
    return out


def table(workers: int, max_cubic: int, min_cubic: int, cubic_only: bool, name: str,
          reverse: bool = False, skip_from: str | None = None) -> None:
    """Compute rows; ``skip_from`` names another partial CSV whose ids are skipped."""
    skip_ids = set()
    if skip_from:
        with (OUT / skip_from).open() as handle:
            skip_ids = {row["graph_id"] for row in csv.DictReader(handle)}
    OUT.mkdir(parents=True, exist_ok=True)
    work = tasks(max_cubic, min_cubic, cubic_only)
    path = OUT / name
    start = time.time()
    partial = path.with_suffix(".partial.csv")
    done: dict[str, dict] = {}
    if partial.exists():
        with partial.open() as handle:
            for row in csv.DictReader(handle):
                done[row["graph_id"]] = row
    todo = [t for t in work if t[1] not in done and t[1] not in skip_ids]
    if reverse:
        todo.reverse()
    print(f"{len(done)} rows resumed, {len(todo)} to compute", flush=True)
    new_file = not partial.exists()
    with partial.open("a", newline="") as handle, Pool(workers) as pool:
        writer = csv.DictWriter(handle, fieldnames=COLUMNS, extrasaction="ignore")
        if new_file:
            writer.writeheader()
        for count, row in enumerate(pool.imap_unordered(analyse, todo, chunksize=1), 1):
            writer.writerow(row)
            handle.flush()
            done[row["graph_id"]] = row
            if count % 200 == 0 or len(todo) - count < 40:
                print(f"{count}/{len(todo)} rows, {time.time() - start:.0f}s ({row['graph_id']})", flush=True)
    order = {t[1]: i for i, t in enumerate(work)}
    rows = sorted(done.values(), key=lambda r: order[r["graph_id"]])
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=COLUMNS, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)
    print(f"wrote {path} ({len(rows)} rows) in {time.time() - start:.0f}s")


def merge(parts: list[str]) -> None:
    """Merge part CSVs (first occurrence of a graph id wins) into computations.csv."""
    work = tasks(16)
    order = {t[1]: i for i, t in enumerate(work)}
    rows: dict[str, dict] = {}
    for part in parts:
        with (OUT / part).open() as handle:
            for row in csv.DictReader(handle):
                rows.setdefault(row["graph_id"], row)
    missing = [t[1] for t in work if t[1] not in rows]
    out = sorted(rows.values(), key=lambda r: order[r["graph_id"]])
    with (OUT / "computations.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=COLUMNS, extrasaction="ignore", restval="")
        writer.writeheader()
        writer.writerows(out)
    print(f"merged {len(out)} rows; graphs not yet computed: {len(missing)} {missing[:20]}")


def crosscheck() -> None:
    """dt_UP / dt_none of odd-charge Tseitin CNFs vs the graph parameters."""
    from decisive_sat.generators import odd_charges, tseitin
    from decisive_sat.measures import adaptive_depth
    from decisive_sat.propagation import CompiledCNF, NoPropagation, UnitPropagation

    graphs = {
        "K4": nx.complete_graph(4), "K3_3": nx.complete_bipartite_graph(3, 3),
        "prism3": nx.circular_ladder_graph(3), "ladder4": nx.circular_ladder_graph(4),
        "K5": nx.complete_graph(5), "grid3x3": nx.grid_2d_graph(3, 3), "bowtie": nx.from_edgelist(
            [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]),
        "petersen": nx.petersen_graph(), "wheel6": nx.wheel_graph(6), "star5+cycle": nx.from_edgelist(
            [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4), (0, 5), (0, 6)]),
    }
    lines = ["graph,v,m,dt_UP_cnf,g_forest,ed_F,dt_none_cnf,g_edgeless,edge_rank,seconds"]
    for name, graph in graphs.items():
        start = time.time()
        cnf = tseitin(graph, odd_charges(graph, random.Random(1)))
        cc = CompiledCNF(cnf)
        try:
            up = adaptive_depth(UnitPropagation(cc), Budget(20_000_000))
        except BudgetExceeded:
            up = ""
        try:
            none = adaptive_depth(NoPropagation(cc), Budget(20_000_000)) if graph.number_of_edges() <= 15 else ""
        except BudgetExceeded:
            none = ""
        row = [name, graph.number_of_nodes(), graph.number_of_edges(), up, forest_game_value(graph),
               pa.elimination_distance_forest_edges(graph), none, game_value(graph, "edgeless"),
               pa.edge_ranking_number(graph), round(time.time() - start, 2)]
        print(row, flush=True)
        lines.append(",".join(map(str, row)))
    (OUT / "crosscheck_cnf.csv").write_text("\n".join(lines) + "\n")


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["table", "crosscheck", "merge"])
    parser.add_argument("parts", nargs="*")
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    parser.add_argument("--max-cubic", type=int, default=16)
    parser.add_argument("--min-cubic", type=int, default=4)
    parser.add_argument("--cubic-only", action="store_true")
    parser.add_argument("--out", default="computations.csv")
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--skip-from", default=None)
    args = parser.parse_args(argv)
    if args.command == "table":
        table(args.workers, args.max_cubic, args.min_cubic, args.cubic_only, args.out, args.reverse, args.skip_from)
    elif args.command == "merge":
        merge(args.parts)
    else:
        crosscheck()


if __name__ == "__main__":
    main(sys.argv[1:])
