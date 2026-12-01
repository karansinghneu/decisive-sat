"""Instance registry and exact per-instance analysis used by the experiment suites."""

from __future__ import annotations

import logging
import math
import random
import time
from typing import Any, Callable

import networkx as nx

from decisive_sat import generators as gen
from decisive_sat.cnf import CNF, models, truth_table
from decisive_sat.features import structural_features, wl_hash
from decisive_sat.measures import (
    Budget,
    BudgetExceeded,
    adaptive_depth,
    min_tree_leaves,
    strong_backdoor,
    weak_backdoor,
)
from decisive_sat.propagation import (
    CompiledCNF,
    FailedLiteralPropagation,
    GaussUnitPropagation,
    NoPropagation,
    Propagator,
    UnitPropagation,
)
from decisive_sat.semantic import (
    backbone,
    certificate_profile,
    decision_tree_depth,
    independent_support,
    min_implicant,
    sensitivity,
)

LOGGER = logging.getLogger(__name__)


def build_instance(spec: dict[str, Any]) -> CNF:
    """Construct the formula described by ``spec`` (deterministic given its seed)."""
    family = spec["family"]
    rng = random.Random(spec.get("seed", 0))
    n = spec.get("n", 0)
    if family == "random3":
        return gen.random_kcnf(n, round(spec["ratio"] * n), 3, rng)
    if family == "planted3":
        return gen.planted_kcnf(n, round(spec["ratio"] * n), 3, rng)
    if family == "random2":
        return gen.random_kcnf(n, round(spec["ratio"] * n), 2, rng)
    if family == "horn":
        return gen.random_horn(n, round(spec["ratio"] * n), 3, rng)
    if family == "band3":
        return gen.band_3cnf(n, round(spec["ratio"] * n), rng)
    if family == "tree2":
        return gen.tree_2cnf(n, rng)
    if family == "xorsat3":
        return gen.random_xorsat(n, round(spec["ratio"] * n), 3, rng, planted=spec.get("planted", False))
    if family.startswith("tseitin-"):
        graph = tseitin_graph(spec, rng)
        charges = gen.odd_charges(graph, rng) if spec["charge"] == "odd" else gen.even_charges(graph, rng)
        return gen.tseitin(graph, charges, f"{family}-{spec['size']}-{spec['charge']}")
    if family == "php":
        return gen.pigeonhole(spec["size"] + 1, spec["size"])
    if family == "parity":
        return gen.parity_direct(n)
    if family == "complete":
        return gen.complete_formula(n)
    if family == "chain":
        return gen.implication_chain(n, unsat=spec.get("unsat", True))
    if family == "pebbling":
        return gen.pebbling_pyramid(spec["size"])
    if family == "pairs":
        return gen.disjoint_pairs(spec["size"])
    if family.startswith("circuit-"):
        return gen.circuit_family(family[len("circuit-"):], spec["size"], rng)
    if family == "escape-tseitin":
        graph = tseitin_graph({"family": "tseitin-ladder", "size": spec["size"]}, rng)
        return gen.escape_hatch(gen.tseitin(graph, gen.odd_charges(graph), "ladder"))
    if family == "equiv-padded":
        base = gen.random_kcnf(n, round(spec["ratio"] * n), 3, rng)
        return gen.pad_equivalences(base, spec["copies"], rng)
    if family == "irrelevant-padded":
        base = gen.random_kcnf(n, round(spec["ratio"] * n), 3, rng)
        return gen.pad_irrelevant(base, spec["extra"])
    if family == "hidden-random3":
        base = gen.random_kcnf(n, round(spec["ratio"] * n), 3, rng)
        return gen.hide(base, rng)
    raise ValueError(f"unknown family {family!r}")


def tseitin_graph(spec: dict[str, Any], rng: random.Random) -> nx.Graph:
    """Underlying graph of a Tseitin family member."""
    family = spec["family"]
    size = spec["size"]
    if family == "tseitin-ladder":
        return nx.circular_ladder_graph(size)
    if family == "tseitin-regular3":
        return gen.connected_random_regular(3, size, rng)
    if family == "tseitin-grid":
        return nx.grid_2d_graph(2, size)
    if family == "tseitin-cycle":
        return nx.cycle_graph(size)
    if family == "tseitin-complete":
        return nx.complete_graph(size)
    if family == "tseitin-regular4":
        return gen.connected_random_regular(4, size, rng)
    raise ValueError(f"unknown Tseitin family {family!r}")


def _timed(results: dict[str, Any], key: str, func: Callable[[], Any]) -> Any:
    start = time.perf_counter()
    try:
        value = func()
    except BudgetExceeded:
        value = None
        results[f"{key}_timeout"] = True
    except (ValueError, RecursionError) as exc:
        LOGGER.warning("%s failed: %s", key, exc)
        value = None
    results[f"{key}_seconds"] = round(time.perf_counter() - start, 4)
    results[key] = value
    return value


def analyze(
    cnf: CNF,
    budget: int = 3_000_000,
    evaluation_max_n: int = 10,
    leaves_max_n: int = 12,
    probing_budget: int = 200_000,
) -> dict[str, Any]:
    """Compute every structural feature and decisive-information measure of ``cnf``.

    Measures whose exact search exceeds its node budget are recorded as
    ``None`` with a ``<measure>_timeout`` flag; they are never estimated.
    """
    row: dict[str, Any] = {"name": cnf.name}
    row.update(structural_features(cnf))
    row["wl_hash"] = wl_hash(cnf)
    compiled = CompiledCNF(cnf)
    model_array = models(cnf) if cnf.num_vars <= 22 else None
    satisfiable = None if model_array is None else bool(model_array.size)
    row["sat"] = satisfiable
    if model_array is not None:
        row["models"] = int(model_array.size)
        row["log2_models"] = math.log2(model_array.size) if model_array.size else None
        row["backbone"] = len(backbone(model_array, cnf.num_vars)) if model_array.size else None
        if cnf.num_vars <= 16:
            _timed(row, "independent_support", lambda: independent_support(model_array, cnf.num_vars))
    if satisfiable:
        _timed(row, "min_implicant", lambda: min_implicant(cnf))
    gauss = GaussUnitPropagation(compiled)
    row["xor_constraints"] = len(gauss.xors)
    propagators: dict[str, tuple[Propagator, int]] = {
        "none": (NoPropagation(compiled), budget),
        "up": (UnitPropagation(compiled), budget),
        "fl": (FailedLiteralPropagation(compiled), probing_budget),
    }
    if gauss.xors:
        propagators["gauss"] = (gauss, budget)
    for key, (prop, limit) in propagators.items():
        if satisfiable and key != "none":
            weak = _timed(row, f"wb_{key}", lambda p=prop, b=limit: weak_backdoor(p, Budget(b)))
            row[f"wb_{key}"] = weak[0] if weak else None
        strong = _timed(row, f"sb_{key}", lambda p=prop, b=limit: strong_backdoor(p, Budget(b)))
        row[f"sb_{key}"] = strong[0] if strong else None
        if key != "none" or satisfiable is False:
            _timed(row, f"depth_{key}", lambda p=prop, b=limit: adaptive_depth(p, Budget(b)))
    # Without propagation, "SAT" means every clause is satisfied by the decisions
    # themselves, so the weak measure coincides with the minimum implicant.
    row["wb_none"] = row.get("min_implicant")
    if not gauss.xors:
        for measure in ("wb", "sb", "depth"):
            row[f"{measure}_gauss"] = row.get(f"{measure}_up")
    if cnf.num_vars <= leaves_max_n:
        _timed(row, "leaves_up", lambda: min_tree_leaves(propagators["up"][0], Budget(budget)))
    if cnf.num_vars <= evaluation_max_n:
        table = truth_table(cnf)
        row["eval_D"] = decision_tree_depth(table, cnf.num_vars)
        c_all, c0, c1, c_min = certificate_profile(table, cnf.num_vars)
        row.update(eval_C=c_all, eval_C0=c0, eval_C1=c1, eval_Cmin=c_min, eval_s=sensitivity(table, cnf.num_vars))
    for key in ("up", "gauss"):
        weak = row.get(f"wb_{key}")
        strong = row.get(f"sb_{key}")
        row[f"kcert_{key}"] = weak if satisfiable else strong
    n_used = max(1, row["n_used"])
    for key in ("sb_up", "wb_up", "depth_up", "kcert_up", "sb_gauss", "depth_none"):
        value = row.get(key)
        row[f"{key}_frac"] = None if value is None else value / n_used
    return row


def census_specs(quick: bool = False) -> list[dict[str, Any]]:
    """The instance population for the census experiment."""
    seeds = range(3) if quick else range(8)
    specs: list[dict[str, Any]] = []

    def add(family: str, count_seeds: bool = True, **params: Any) -> None:
        for seed in (seeds if count_seeds else [0]):
            specs.append({"family": family, "seed": seed, **params})

    sizes = (8, 10) if quick else (8, 10, 12, 14)
    for n in sizes:
        for ratio in (3.0, 4.26, 5.5, 8.0):
            add("random3", n=n, ratio=ratio)
        add("planted3", n=n, ratio=4.26)
        add("random2", n=n, ratio=1.2)
        add("horn", n=n, ratio=2.0)
        add("band3", n=n, ratio=2.5)
        add("tree2", n=n)
        add("xorsat3", n=n, ratio=0.6, planted=True)
        add("xorsat3", n=n, ratio=1.4)
        add("hidden-random3", n=n, ratio=4.26)
    for size in ((3, 4) if quick else (3, 4, 5, 6)):
        for charge in ("odd", "even"):
            add("tseitin-ladder", size=size, charge=charge, count_seeds=False)
            add("tseitin-grid", size=size, charge=charge, count_seeds=False)
    for size in ((6, 8) if quick else (6, 8, 10, 12)):
        for charge in ("odd", "even"):
            add("tseitin-regular3", size=size, charge=charge)
    for size in (5, 6):
        for charge in ("odd", "even"):
            add("tseitin-regular4", size=size, charge=charge)
    for n in range(3, 9 if quick else 10):
        add("parity", n=n, count_seeds=False)
    for n in range(3, 7 if quick else 8):
        add("complete", n=n, count_seeds=False)
    for size in (2, 3) if quick else (2, 3, 4):
        add("php", size=size, count_seeds=False)
    for n in (6, 10, 16):
        add("chain", n=n, unsat=True, count_seeds=False)
        add("chain", n=n, unsat=False, count_seeds=False)
    for size in (3, 4, 5):
        add("pebbling", size=size, count_seeds=False)
    for size in (3, 5, 7):
        add("pairs", size=size, count_seeds=False)
    for size in (4, 6, 8):
        for kind in ("and-chain-false", "and-chain-true", "xor-chain", "xor-balanced"):
            add(f"circuit-{kind}", size=size, count_seeds=False)
    for size in (3, 4, 5):
        add("circuit-miter-identity", size=size, count_seeds=False)
        add("circuit-miter-random", size=size)
        add("circuit-random-deep", size=size)
        add("circuit-random-shallow", size=size)
        add("circuit-formula-tree", size=size)
    for size in (3, 4):
        add("escape-tseitin", size=size, count_seeds=False)
    for n in (5, 6):
        add("equiv-padded", n=n, ratio=4.26, copies=2)
        add("irrelevant-padded", n=n, ratio=4.26, extra=n)
    return specs
