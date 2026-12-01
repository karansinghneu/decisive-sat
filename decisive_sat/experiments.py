"""Experiment suites.  Usage::

    python -m decisive_sat.experiments all [--quick] [--workers N]
    python -m decisive_sat.experiments census|tseitin|matched|definitions|scaling|maxk

Every suite writes CSV/JSON files and a Markdown summary into ``results/``.
All reported K values are exact (exhaustive search); values whose search
exceeded its node budget are reported as missing, never estimated.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import logging
import math
import os
import random
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any, Callable, Iterable

import networkx as nx
import numpy as np

from decisive_sat import generators as gen
from decisive_sat.adversarial import hill_climb
from decisive_sat.circuits import tseitin_encode, xor_chain_miter
from decisive_sat.cnf import CNF, is_satisfiable_bruteforce
from decisive_sat.features import feature_signature, wl_hash
from decisive_sat.instances import analyze, build_instance, census_specs
from decisive_sat.measures import Budget, BudgetExceeded, adaptive_depth, strong_backdoor, weak_backdoor
from decisive_sat.propagation import CompiledCNF, UnitPropagation
from decisive_sat.tseitin_game import (
    bisection_strategy_depth,
    cyclomatic_lower_bound,
    cyclomatic_number,
    forest_game_value_or_none,
    ladder_strategy_depth,
)

LOGGER = logging.getLogger("decisive_sat.experiments")
RESULTS = Path(__file__).resolve().parent.parent / "results"


# --------------------------------------------------------------------------- helpers


def parallel_map(func: Callable[[Any], Any], items: list[Any], workers: int) -> list[Any]:
    """Map ``func`` over ``items`` with a process pool, preserving order."""
    if workers <= 1:
        return [func(item) for item in items]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(func, items, chunksize=1))


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    """Write dictionaries to CSV using the union of their keys."""
    keys: list[str] = []
    for row in rows:
        for key in row:
            if key not in keys:
                keys.append(key)
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=keys)
        writer.writeheader()
        for row in rows:
            writer.writerow({k: _plain(row.get(k)) for k in keys})


def _plain(value: Any) -> Any:
    if isinstance(value, float):
        return round(value, 6)
    if isinstance(value, (list, tuple, dict)):
        return json.dumps(value, default=str)
    return value


def write_json(path: Path, payload: Any) -> None:
    """Write JSON with a default for non-serialisable objects."""
    path.write_text(json.dumps(payload, indent=2, default=str))


def markdown_table(rows: list[dict[str, Any]], columns: list[str]) -> str:
    """Render rows as a Markdown table."""
    def fmt(value: Any) -> str:
        if value is None:
            return "-"
        if isinstance(value, float):
            return f"{value:.3g}"
        return str(value)

    lines = ["| " + " | ".join(columns) + " |", "|" + "---|" * len(columns)]
    for row in rows:
        lines.append("| " + " | ".join(fmt(row.get(c)) for c in columns) + " |")
    return "\n".join(lines)


def signature_hash(cnf: CNF) -> str:
    """Short hash of :func:`feature_signature`."""
    return hashlib.sha1(repr(feature_signature(cnf)).encode()).hexdigest()[:12]


def rankdata(values: np.ndarray) -> np.ndarray:
    """Average ranks (ties share the mean rank)."""
    order = np.argsort(values, kind="mergesort")
    ranks = np.empty(len(values), dtype=float)
    sorted_values = values[order]
    i = 0
    while i < len(values):
        j = i
        while j + 1 < len(values) and sorted_values[j + 1] == sorted_values[i]:
            j += 1
        ranks[order[i:j + 1]] = (i + j) / 2.0
        i = j + 1
    return ranks


def spearman(x: np.ndarray, y: np.ndarray) -> float | None:
    """Spearman rank correlation, ``None`` if undefined."""
    if len(x) < 3:
        return None
    rx, ry = rankdata(x), rankdata(y)
    if rx.std() == 0 or ry.std() == 0:
        return None
    return float(np.corrcoef(rx, ry)[0, 1])


# --------------------------------------------------------------------------- census


def _census_task(spec: dict[str, Any]) -> dict[str, Any]:
    start = time.perf_counter()
    cnf = build_instance(spec)
    row = {"family": spec["family"], "seed": spec.get("seed", 0), "spec": json.dumps(spec)}
    try:
        row.update(analyze(cnf))
    except Exception as exc:  # noqa: BLE001 - keep the census going, record the failure
        LOGGER.exception("analysis failed for %s", spec)
        row["error"] = repr(exc)
    row["signature"] = signature_hash(cnf)
    row["total_seconds"] = round(time.perf_counter() - start, 3)
    return row


STRUCTURAL_FEATURES = [
    "n_used", "m", "size", "clause_ratio", "width_mean", "width_max", "frac_binary", "frac_horn",
    "occ_mean", "occ_std", "occ_max", "polarity_imbalance", "frac_pure_vars", "primal_density",
    "primal_deg_mean", "primal_deg_max", "primal_clustering", "spectral_gap", "tw_upper",
    "cyclomatic_primal", "circuit_depth", "max_fan_out",
]
PROBE_FEATURES = [
    "up_root_implied", "failed_literals", "up_gain_mean", "up_gain_max", "up_rounds_max",
    "up_decided_frac_25", "up_decided_frac_50",
]
FEATURE_SETS = {
    "syntactic": STRUCTURAL_FEATURES,
    "syntactic+UP-probes": STRUCTURAL_FEATURES + PROBE_FEATURES,
}


def _family_group(family: str) -> str:
    if family.startswith("tseitin"):
        return "tseitin"
    if family.startswith("circuit-"):
        return "circuit"
    return family


def summarize_census(rows: list[dict[str, Any]]) -> dict[str, Any]:
    """Per-family statistics, rank correlations, and predictor cross-validation."""
    by_family: dict[str, list[dict[str, Any]]] = {}
    for row in rows:
        if "error" not in row:
            by_family.setdefault(row["family"], []).append(row)
    family_rows = []
    for family, members in sorted(by_family.items()):
        def stat(key: str) -> tuple[float | None, float | None, float | None]:
            values = [m[key] for m in members if m.get(key) is not None]
            if not values:
                return None, None, None
            return float(np.mean(values)), float(np.min(values)), float(np.max(values))

        entry: dict[str, Any] = {
            "family": family,
            "count": len(members),
            "n": f"{min(m['n_used'] for m in members)}-{max(m['n_used'] for m in members)}",
            "sat_frac": float(np.mean([bool(m.get("sat")) for m in members])),
        }
        for key in ("sb_up_frac", "wb_up_frac", "depth_up_frac", "kcert_up_frac", "depth_none_frac"):
            mean, low, high = stat(key)
            entry[key] = mean
            entry[f"{key}_range"] = None if mean is None else f"{low:.2f}-{high:.2f}"
        for key in ("sb_gauss", "kcert_gauss", "sb_up", "depth_up"):
            entry[f"{key}_mean"] = stat(key)[0]
        entry["timeouts"] = sum(1 for m in members for k, v in m.items() if k.endswith("_timeout") and v)
        family_rows.append(entry)

    usable = [r for r in rows if "error" not in r]
    correlations = []
    all_features = STRUCTURAL_FEATURES + PROBE_FEATURES
    for target in ("kcert_up_frac", "sb_up_frac", "depth_up_frac"):
        subset = [r for r in usable if r.get(target) is not None]
        y = np.array([r[target] for r in subset], dtype=float)
        for feature in all_features:
            x = np.array([float(r.get(feature) or 0.0) for r in subset])
            correlations.append({"target": target, "feature": feature, "spearman_all": spearman(x, y)})
        random3 = [r for r in subset if r["family"] == "random3"]
        y3 = np.array([r[target] for r in random3], dtype=float)
        for entry in correlations[-len(all_features):]:
            x3 = np.array([float(r.get(entry["feature"]) or 0.0) for r in random3])
            entry["spearman_random3"] = spearman(x3, y3)
    predictor = cross_validate_predictors(usable)
    within = within_cell_analysis(usable)
    return {"families": family_rows, "correlations": correlations, "predictors": predictor, "within_cell": within}


RANDOM_FAMILIES = ("random3", "planted3", "hidden-random3", "horn", "band3", "random2", "tree2", "xorsat3")


def within_cell_analysis(rows: list[dict[str, Any]], seed: int = 0) -> list[dict[str, Any]]:
    """Can features explain instance-to-instance variation at fixed family, n and density?

    Instances of random families are grouped into cells with identical
    generator parameters (only the seed differs).  In each of 5 folds, targets
    and features are centred with the *training* instances' cell means (so no
    held-out label leaks into the transform), a ridge model is fitted on the
    centred training rows, and scored on the centred held-out rows.  The
    baseline is "predict the cell's training mean", so R^2 measures what the
    features add beyond family, size and density.
    """
    results = []
    for target in ("kcert_up_frac", "sb_up_frac", "depth_up_frac"):
        for set_name, features in FEATURE_SETS.items():
            keys, xs, ys = [], [], []
            for row in rows:
                if row["family"] in RANDOM_FAMILIES and row.get(target) is not None:
                    spec = json.loads(row["spec"])
                    spec.pop("seed", None)
                    keys.append(json.dumps(spec, sort_keys=True))
                    xs.append([float(row.get(f) or 0.0) for f in features])
                    ys.append(float(row[target]))
            if len(ys) < 10:
                continue
            keys_arr = np.array(keys)
            x_all, y_all = np.array(xs), np.array(ys)
            folds = np.random.default_rng(seed).integers(0, 5, size=len(y_all))
            sse = sst = 0.0
            scored = 0
            for fold in range(5):
                train, test = folds != fold, folds == fold
                x_train, y_train, x_test, y_test = [], [], [], []
                for cell in set(keys_arr[train]):
                    in_train = train & (keys_arr == cell)
                    in_test = test & (keys_arr == cell)
                    x_mean = x_all[in_train].mean(axis=0)
                    y_mean = y_all[in_train].mean()
                    x_train.append(x_all[in_train] - x_mean)
                    y_train.append(y_all[in_train] - y_mean)
                    if in_test.any():
                        x_test.append(x_all[in_test] - x_mean)
                        y_test.append(y_all[in_test] - y_mean)
                if not x_test:
                    continue
                model = ridge_fit(np.vstack(x_train), np.concatenate(y_train))
                predicted = ridge_predict(model, np.vstack(x_test))
                observed = np.concatenate(y_test)
                sse += float(np.sum((predicted - observed) ** 2))
                sst += float(np.sum(observed ** 2))
                scored += len(observed)
            centred_x = np.zeros_like(x_all)
            centred_y = np.zeros_like(y_all)
            for cell in set(keys):
                mask = keys_arr == cell
                centred_x[mask] = x_all[mask] - x_all[mask].mean(axis=0)
                centred_y[mask] = y_all[mask] - y_all[mask].mean()
            best_feature, best_rho = None, 0.0
            for index, feature in enumerate(features):
                rho = spearman(centred_x[:, index], centred_y)
                if rho is not None and abs(rho) > abs(best_rho):
                    best_feature, best_rho = feature, rho
            results.append({
                "target": target,
                "features": set_name,
                "cells": len(set(keys)),
                "instances": scored,
                "within_cell_sd": float(np.sqrt(np.mean(centred_y ** 2))),
                "cv_r2": None if sst == 0 else 1 - sse / sst,
                "best_single_feature": best_feature,
                "best_spearman": best_rho,
            })
    return results


def ridge_fit(x: np.ndarray, y: np.ndarray, alpha: float = 1.0) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Standardised ridge regression; returns (weights, mean, scale, intercept)."""
    mean = x.mean(axis=0)
    scale = x.std(axis=0)
    scale[scale == 0] = 1.0
    z = (x - mean) / scale
    intercept = float(y.mean())
    weights = np.linalg.solve(z.T @ z + alpha * np.eye(z.shape[1]), z.T @ (y - intercept))
    return weights, mean, scale, intercept


def ridge_predict(model: tuple[np.ndarray, np.ndarray, np.ndarray, float], x: np.ndarray) -> np.ndarray:
    """Predict with a model from :func:`ridge_fit`."""
    weights, mean, scale, intercept = model
    return intercept + ((x - mean) / scale) @ weights


def cross_validate_predictors(rows: list[dict[str, Any]], seed: int = 0) -> list[dict[str, Any]]:
    """Ridge predictors of K/n under three protocols, for two feature sets.

    * random 5-fold CV over the pooled population (optimistic);
    * leave-one-family-group-out CV (can it extrapolate to a new family?);
    * random 5-fold CV *within* the random 3-CNF family (can it explain
      instance-to-instance variation where families cannot be told apart?).
    """
    def r2(pred: np.ndarray, y: np.ndarray) -> float | None:
        spread = np.sum((y - y.mean()) ** 2)
        return None if spread == 0 else float(1 - np.sum((pred - y) ** 2) / spread)

    def kfold(x: np.ndarray, y: np.ndarray) -> np.ndarray:
        folds = np.random.default_rng(seed).integers(0, 5, size=len(y))
        predictions = np.zeros_like(y)
        for fold in range(5):
            train, test = folds != fold, folds == fold
            if test.any() and train.sum() > 2:
                predictions[test] = ridge_predict(ridge_fit(x[train], y[train]), x[test])
        return predictions

    results = []
    for target in ("kcert_up_frac", "sb_up_frac", "depth_up_frac"):
        for set_name, features in FEATURE_SETS.items():
            subset = [r for r in rows if r.get(target) is not None]
            x = np.array([[float(r.get(f) or 0.0) for f in features] for r in subset])
            y = np.array([r[target] for r in subset], dtype=float)
            groups = np.array([_family_group(r["family"]) for r in subset])
            predictions_random = kfold(x, y)
            predictions_group = np.zeros_like(y)
            per_group = []
            for group in sorted(set(groups)):
                train, test = groups != group, groups == group
                predictions_group[test] = ridge_predict(ridge_fit(x[train], y[train]), x[test])
                per_group.append({
                    "group": group,
                    "count": int(test.sum()),
                    "mae": float(np.mean(np.abs(predictions_group[test] - y[test]))),
                    "true_mean": float(y[test].mean()),
                    "pred_mean": float(predictions_group[test].mean()),
                })
            within = groups == "random3"
            within_pred = kfold(x[within], y[within]) if within.sum() > 10 else None
            results.append({
                "target": target,
                "features": set_name,
                "instances": len(y),
                "baseline_mae": float(np.mean(np.abs(y - y.mean()))),
                "random_cv_mae": float(np.mean(np.abs(predictions_random - y))),
                "random_cv_r2": r2(predictions_random, y),
                "group_cv_mae": float(np.mean(np.abs(predictions_group - y))),
                "group_cv_r2": r2(predictions_group, y),
                "random3_instances": int(within.sum()),
                "random3_baseline_mae": float(np.mean(np.abs(y[within] - y[within].mean()))) if within.any() else None,
                "random3_cv_mae": None if within_pred is None else float(np.mean(np.abs(within_pred - y[within]))),
                "random3_cv_r2": None if within_pred is None else r2(within_pred, y[within]),
                "per_group": per_group,
            })
    return results


def run_census(args: argparse.Namespace) -> None:
    """Exact measures and features for the whole instance population."""
    specs = census_specs(args.quick)
    LOGGER.info("census: %d instances on %d workers", len(specs), args.workers)
    start = time.perf_counter()
    rows = parallel_map(_census_task, specs, args.workers)
    write_csv(RESULTS / "census.csv", rows)
    write_census_summary(rows, time.perf_counter() - start)


def _parse_cell(value: str) -> Any:
    if value == "":
        return None
    if value in ("True", "False"):
        return value == "True"
    try:
        number = float(value)
    except ValueError:
        return value
    return int(number) if number.is_integer() and "." not in value else number


def run_resummarize(args: argparse.Namespace) -> None:
    """Rebuild the census summary from an existing ``census.csv`` (no recomputation)."""
    with (RESULTS / "census.csv").open() as handle:
        rows = [{k: _parse_cell(v) for k, v in row.items()} for row in csv.DictReader(handle)]
    write_census_summary(rows, float("nan"))


def write_census_summary(rows: list[dict[str, Any]], seconds: float) -> None:
    """Write census_summary.json and census_summary.md."""
    summary = summarize_census(rows)
    write_json(RESULTS / "census_summary.json", summary)
    lines = [
        "# Census summary (auto-generated)",
        f"Instances: {len(rows)}; wall time " + (f"{seconds:.0f}s." if seconds == seconds else "n/a (rebuilt from census.csv)."),
        "",
        "`*_frac` = measure / number of used variables. kcert = weak UP-backdoor if SAT, strong if UNSAT.",
        "",
        markdown_table(summary["families"], [
            "family", "count", "n", "sat_frac", "kcert_up_frac", "kcert_up_frac_range", "sb_up_frac",
            "sb_up_frac_range", "depth_up_frac", "wb_up_frac", "depth_none_frac", "sb_gauss_mean", "timeouts",
        ]),
        "",
        "## Predictors (ridge regression; see cross_validate_predictors for protocols)",
        markdown_table(summary["predictors"], [
            "target", "features", "instances", "baseline_mae", "random_cv_mae", "random_cv_r2", "group_cv_mae",
            "group_cv_r2", "random3_instances", "random3_baseline_mae", "random3_cv_mae", "random3_cv_r2",
        ]),
    ]
    for entry in summary["predictors"]:
        if entry["features"] != "syntactic":
            continue
        lines += ["", f"### Leave-one-group-out detail ({entry['features']}): {entry['target']}", markdown_table(entry["per_group"], ["group", "count", "mae", "true_mean", "pred_mean"])]
    lines += [
        "",
        "## Within-cell analysis (random families; fixed family, n and density; targets and features centred per cell)",
        markdown_table(summary["within_cell"], ["target", "features", "cells", "instances", "within_cell_sd", "cv_r2", "best_single_feature", "best_spearman"]),
    ]
    top = sorted(
        (c for c in summary["correlations"] if c["target"] == "kcert_up_frac" and c["spearman_all"] is not None),
        key=lambda c: -abs(c["spearman_all"]),
    )[:12]
    lines += ["", "## Strongest rank correlations with kcert_up_frac", markdown_table(top, ["feature", "spearman_all", "spearman_random3"])]
    (RESULTS / "census_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- tseitin


def miter_graph(num_inputs: int, order: list[int]) -> nx.MultiGraph:
    """Constraint multigraph of the XOR-chain miter (vertices = XOR constraints)."""
    graph = nx.MultiGraph()
    readers: dict[int, list[str]] = {i: [] for i in range(num_inputs)}
    for chain, sequence in (("a", list(range(num_inputs))), ("b", order)):
        readers[sequence[0]].append(f"{chain}1")
        for position in range(1, num_inputs):
            gate = f"{chain}{position}"
            readers[sequence[position]].append(gate)
            if position > 1:
                graph.add_edge(f"{chain}{position - 1}", gate)
        graph.add_edge(f"{chain}{num_inputs - 1}", "out")
    for reader_pair in readers.values():
        graph.add_edge(*reader_pair)
    return graph


def shifted_order(num_inputs: int) -> list[int]:
    """Ladder-like input order for the second chain (cyclic shift by one)."""
    return list(range(1, num_inputs)) + [0]


def matched_random_order(num_inputs: int, rng: random.Random, reference: CNF) -> list[int]:
    """Random order whose miter CNF has exactly the reference statistics signature."""
    target = feature_signature(reference)
    for _ in range(5000):
        order = list(range(num_inputs))
        rng.shuffle(order)
        cnf = tseitin_encode(xor_chain_miter(num_inputs, order), True)
        if feature_signature(cnf) == target:
            return order
    raise RuntimeError("no signature-matched random order found")


def _tseitin_task(item: dict[str, Any]) -> dict[str, Any]:
    kind, size, seed = item["kind"], item["size"], item.get("seed", 0)
    rng = random.Random(seed)
    if kind == "ladder":
        graph = nx.circular_ladder_graph(size)
    elif kind == "regular3":
        graph = gen.connected_random_regular(3, size, rng)
    elif kind == "grid3":
        graph = nx.grid_2d_graph(3, size)
    elif kind == "miter-shift":
        graph = miter_graph(size, shifted_order(size))
    else:
        reference = tseitin_encode(xor_chain_miter(size, shifted_order(size)), True)
        graph = miter_graph(size, matched_random_order(size, rng, reference))
    row: dict[str, Any] = {
        "kind": kind,
        "size": size,
        "seed": seed,
        "vertices": graph.number_of_nodes(),
        "edges_m": graph.number_of_edges(),
        "static_K_cyclomatic": cyclomatic_number(graph),
        "adaptive_lower_bound": cyclomatic_lower_bound(cyclomatic_number(graph)),
    }
    start = time.perf_counter()
    row["adaptive_K_exact"] = forest_game_value_or_none(graph, item.get("budget", 400_000)) if item.get("exact") else None
    row["exact_seconds"] = round(time.perf_counter() - start, 2)
    row["bisection_upper"] = bisection_strategy_depth(graph, seed=seed) if graph.number_of_edges() <= 3000 else None
    if kind == "ladder":
        row["ladder_strategy_upper"] = ladder_strategy_depth(size)
    return row


def run_tseitin(args: argparse.Namespace) -> None:
    """Static versus adaptive UP-decisive information for Tseitin-type formulas."""
    items: list[dict[str, Any]] = []
    exact_ladders = range(3, 11) if args.quick else range(3, 15)
    for size in exact_ladders:
        items.append({"kind": "ladder", "size": size, "exact": True, "budget": 3_000_000})
    for size in (16, 24, 32, 48, 64, 96, 128, 256, 512):
        items.append({"kind": "ladder", "size": size, "exact": False})
    for size in (range(6, 16, 2) if args.quick else range(6, 22, 2)):
        for seed in range(3):
            items.append({"kind": "regular3", "size": size, "seed": seed, "exact": True, "budget": 3_000_000})
    for size in (24, 32, 48, 64, 96, 128, 256, 512):
        for seed in range(2):
            items.append({"kind": "regular3", "size": size, "seed": seed, "exact": False})
    for size in (3, 4, 5, 6, 8):
        items.append({"kind": "grid3", "size": size, "exact": size <= 6, "budget": 3_000_000})
    for size in (4, 6, 8, 10, 12):
        items.append({"kind": "miter-shift", "size": size, "exact": True, "budget": 2_000_000})
        items.append({"kind": "miter-random", "size": size, "seed": 1, "exact": True, "budget": 2_000_000})
    for size in (16, 24, 32, 64, 128):
        items.append({"kind": "miter-shift", "size": size, "exact": False})
        items.append({"kind": "miter-random", "size": size, "seed": 1, "exact": False})
    rows = parallel_map(_tseitin_task, items, args.workers)
    write_csv(RESULTS / "tseitin.csv", rows)
    lines = [
        "# Tseitin / XOR-miter: static vs adaptive UP-decisive information (auto-generated)",
        "",
        "static_K = min strong UP-backdoor = cyclomatic number (theorem, verified exactly for small cases).",
        "adaptive_K_exact = min depth of a UP-decision tree for the odd-charge formula = forest-game value.",
        "Upper bounds come from explicit strategies; the lower bound is 1 + ceil(log2 cyclomatic).",
        "",
        markdown_table(rows, [
            "kind", "size", "seed", "vertices", "edges_m", "static_K_cyclomatic", "adaptive_lower_bound",
            "adaptive_K_exact", "bisection_upper", "ladder_strategy_upper", "exact_seconds",
        ]),
    ]
    (RESULTS / "tseitin_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- matched pairs


def exact_up_measures(cnf: CNF, budget: int = 2_000_000) -> dict[str, Any]:
    """Exact UP-relative measures with budgets."""
    up = UnitPropagation(CompiledCNF(cnf))
    row: dict[str, Any] = {"n": cnf.num_vars, "m": cnf.num_clauses}
    sat = is_satisfiable_bruteforce(cnf) if cnf.num_vars <= 22 else None
    row["sat"] = sat
    try:
        row["sb_up"] = strong_backdoor(up, Budget(budget))[0]
    except BudgetExceeded:
        row["sb_up"] = None
    try:
        row["depth_up"] = adaptive_depth(up, Budget(budget))
    except BudgetExceeded:
        row["depth_up"] = None
    if sat:
        try:
            weak = weak_backdoor(up, Budget(budget))
            row["wb_up"] = weak[0] if weak else None
        except BudgetExceeded:
            row["wb_up"] = None
    row["signature"] = signature_hash(cnf)
    row["wl_hash"] = wl_hash(cnf)[:12]
    return row


def _climb_task(item: dict[str, Any]) -> dict[str, Any]:
    rng = random.Random(item["seed"])
    start = gen.random_kcnf(item["n"], round(item["ratio"] * item["n"]), 3, rng)

    def objective(cnf: CNF) -> float | None:
        try:
            return float(strong_backdoor(UnitPropagation(CompiledCNF(cnf)), Budget(300_000))[0])
        except BudgetExceeded:
            return None

    results = {}
    for direction in ("max", "min"):
        climb = hill_climb(start, objective, random.Random(item["seed"] + 1), steps=item["steps"], maximize=direction == "max")
        results[direction] = climb
    best_max, best_min = results["max"].best, results["min"].best
    return {
        "n": item["n"],
        "ratio": item["ratio"],
        "seed": item["seed"],
        "start_sb_up": results["max"].start_value,
        "min_sb_up": results["min"].best_value,
        "max_sb_up": results["max"].best_value,
        "start_sat": is_satisfiable_bruteforce(start),
        "min_formula_sat": is_satisfiable_bruteforce(best_min),
        "max_formula_sat": is_satisfiable_bruteforce(best_max),
        "same_signature": feature_signature(best_min) == feature_signature(best_max) == feature_signature(start),
        "same_wl_hash": wl_hash(best_min) == wl_hash(best_max),
        "evaluations": results["max"].evaluations + results["min"].evaluations,
        "min_formula": best_min.to_dimacs(),
        "max_formula": best_max.to_dimacs(),
    }


def _twin_task(item: dict[str, Any]) -> dict[str, Any]:
    kind, size = item["kind"], item["size"]
    rng = random.Random(item.get("seed", 0))
    if kind == "tseitin-ladder":
        graph = nx.circular_ladder_graph(size)
    else:
        graph = gen.connected_random_regular(3, size, rng)
    odd = gen.tseitin(graph, {next(iter(graph.nodes)): 1}, f"{kind}-{size}-odd")
    even = gen.tseitin(graph, {}, f"{kind}-{size}-even")
    rows = []
    for label, cnf in (("odd", odd), ("even", even)):
        row = {"pair": f"{kind}-{size}", "member": label, "cyclomatic": cyclomatic_number(graph)}
        row.update(exact_up_measures(cnf))
        row["variable_signature"] = hashlib.sha1(repr(feature_signature(cnf)[:2] + feature_signature(cnf)[3:]).encode()).hexdigest()[:12]
        rows.append(row)
    return {"rows": rows}


def _miter_pair_task(size: int) -> dict[str, Any]:
    rng = random.Random(size)
    shifted = tseitin_encode(xor_chain_miter(size, shifted_order(size)), True, f"miter-shift-{size}")
    order = matched_random_order(size, rng, shifted)
    scrambled = tseitin_encode(xor_chain_miter(size, order), True, f"miter-random-{size}")
    rows = []
    for label, cnf, graph in (
        ("shifted", shifted, miter_graph(size, shifted_order(size))),
        ("random", scrambled, miter_graph(size, order)),
    ):
        row = {"pair": f"miter-{size}", "member": label}
        row.update(exact_up_measures(cnf) if cnf.num_vars <= 20 else {"n": cnf.num_vars, "signature": signature_hash(cnf), "wl_hash": wl_hash(cnf)[:12]})
        row["graph_cyclomatic"] = cyclomatic_number(graph)
        row["graph_adaptive_exact"] = forest_game_value_or_none(graph, 2_000_000)
        rows.append(row)
    return {"rows": rows}


def run_matched(args: argparse.Namespace) -> None:
    """Formulas with identical statistics but different decisive information."""
    twin_items = [{"kind": "tseitin-ladder", "size": s} for s in (3, 4, 5)] + [
        {"kind": "tseitin-regular3", "size": s, "seed": 0} for s in (6, 8, 10)
    ]
    twin_rows = [row for result in parallel_map(_twin_task, twin_items, args.workers) for row in result["rows"]]
    miter_sizes = [4, 5, 6] if args.quick else [4, 5, 6, 7, 8, 10, 12]
    miter_rows = [row for result in parallel_map(_miter_pair_task, miter_sizes, args.workers) for row in result["rows"]]
    climb_items = []
    for n in ((10,) if args.quick else (10, 12)):
        for ratio in (4.26, 6.0):
            for seed in range(2 if args.quick else 4):
                climb_items.append({"n": n, "ratio": ratio, "seed": seed, "steps": 60 if args.quick else 250})
    climb_rows = parallel_map(_climb_task, climb_items, args.workers)
    write_csv(RESULTS / "matched_twins.csv", twin_rows)
    write_csv(RESULTS / "matched_miters.csv", miter_rows)
    write_csv(RESULTS / "matched_climbs.csv", climb_rows)
    lines = [
        "# Matched-statistics experiments (auto-generated)",
        "",
        "## Tseitin twins: same graph, odd vs even total charge",
        "variable_signature ignores per-clause sign profiles; wl_hash is 1-WL on the literal-clause graph.",
        markdown_table(twin_rows, ["pair", "member", "sat", "n", "m", "cyclomatic", "sb_up", "wb_up", "depth_up", "signature", "variable_signature", "wl_hash"]),
        "",
        "## XOR-chain miters: ladder-like input order vs signature-matched random order (both UNSAT)",
        markdown_table(miter_rows, ["pair", "member", "sat", "n", "sb_up", "depth_up", "graph_cyclomatic", "graph_adaptive_exact", "signature", "wl_hash"]),
        "",
        "## Statistic-preserving hill climbs on random 3-CNF (objective: exact strong UP-backdoor)",
        markdown_table(climb_rows, ["n", "ratio", "seed", "start_sb_up", "min_sb_up", "max_sb_up", "start_sat", "min_formula_sat", "max_formula_sat", "same_signature", "same_wl_hash", "evaluations"]),
    ]
    (RESULTS / "matched_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- definitions


def definition_examples() -> list[tuple[str, CNF]]:
    """Canonical examples used to compare competing definitions of K."""
    rng = random.Random(5)
    ladder = nx.circular_ladder_graph(4)
    k4 = nx.complete_graph(4)
    unsat_random = next(
        cnf for cnf in (gen.random_kcnf(10, 60, 3, rng) for _ in range(200)) if not is_satisfiable_bruteforce(cnf)
    )
    sat_random = next(
        cnf for cnf in (gen.random_kcnf(10, 40, 3, rng) for _ in range(200)) if is_satisfiable_bruteforce(cnf)
    )
    return [
        ("PHP(4->3)", gen.pigeonhole(4, 3)),
        ("Tseitin K4 odd", gen.tseitin(k4, {0: 1})),
        ("Tseitin K4 even", gen.tseitin(k4, {})),
        ("Tseitin ladder4 odd", gen.tseitin(ladder, {0: 1})),
        ("Tseitin ladder4 even", gen.tseitin(ladder, {})),
        ("parity (direct) n=6", gen.parity_direct(6)),
        ("complete formula n=5", gen.complete_formula(5)),
        ("implication chain n=10", gen.implication_chain(10)),
        ("pebbling pyramid h=4", gen.pebbling_pyramid(4)),
        ("disjoint pairs k=5", gen.disjoint_pairs(5)),
        ("escape hatch (ladder3)", gen.escape_hatch(gen.tseitin(nx.circular_ladder_graph(3), {0: 1}))),
        ("AND-chain(6) = 0", gen.circuit_family("and-chain-false", 6, rng)),
        ("random 3-CNF UNSAT n=10", unsat_random.with_name("random-unsat")),
        ("random 3-CNF SAT n=10", sat_random.with_name("random-sat")),
    ]


def run_definitions(args: argparse.Namespace) -> None:
    """Compare every candidate definition of K on canonical formulas."""
    rows = []
    for label, cnf in definition_examples():
        row = {"example": label}
        row.update(analyze(cnf, budget=2_000_000, evaluation_max_n=12, leaves_max_n=13))
        rows.append(row)
    write_csv(RESULTS / "definitions.csv", rows)
    columns = [
        "example", "n_used", "m", "sat", "eval_D", "eval_C", "eval_Cmin", "eval_s", "min_implicant",
        "wb_up", "sb_none", "depth_none", "sb_up", "depth_up", "leaves_up", "sb_fl", "depth_fl",
        "sb_gauss", "depth_gauss", "backbone", "independent_support",
    ]
    lines = [
        "# Competing definitions of K on canonical formulas (auto-generated)",
        "",
        "eval_* = query measures of evaluating f_F (D, max certificate C, min certificate, sensitivity);",
        "min_implicant = smallest partial assignment all of whose completions satisfy F;",
        "wb/sb/depth = weak backdoor / strong backdoor / adaptive depth relative to a propagator",
        "(none = only falsified/satisfied clauses; up = unit propagation; fl = failed literals; gauss = UP + GF(2) elimination).",
        "The omniscient status oracle would give 0 for every row.",
        "",
        markdown_table(rows, columns),
    ]
    (RESULTS / "definitions_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- scaling


def _scaling_task(item: dict[str, Any]) -> dict[str, Any]:
    cnf = build_instance(item)
    row = {
        "family": item["family"],
        "ratio": item.get("ratio"),
        "seed": item.get("seed", 0),
        "param": item.get("n", item.get("size")),
    }
    row.update(exact_up_measures(cnf, budget=item.get("budget", 1_500_000)))
    return row


def run_scaling(args: argparse.Namespace) -> None:
    """How K grows with n in selected families."""
    items: list[dict[str, Any]] = []
    random_sizes = range(6, 17, 2) if args.quick else range(6, 23, 2)
    for n in random_sizes:
        for seed in range(4 if args.quick else 10):
            items.append({"family": "random3", "n": n, "ratio": 8.0, "seed": seed})
            items.append({"family": "random3", "n": n, "ratio": 4.26, "seed": seed})
    for size in (2, 3, 4):
        items.append({"family": "php", "size": size, "budget": 4_000_000})
    for n in range(3, 11):
        items.append({"family": "parity", "n": n})
    for size in (4, 6, 8, 10, 12, 16):
        items.append({"family": "circuit-and-chain-false", "size": size})
    rows = parallel_map(_scaling_task, items, args.workers)
    write_csv(RESULTS / "scaling.csv", rows)
    grouped: dict[tuple, list[dict[str, Any]]] = {}
    for row in rows:
        grouped.setdefault((row["family"], row["ratio"] or 0.0, row["param"]), []).append(row)
    summary = []
    for (family, ratio, param), members in sorted(grouped.items()):
        def mean(key: str, predicate: Callable[[dict[str, Any]], bool] = lambda r: True) -> float | None:
            values = [m[key] for m in members if m.get(key) is not None and predicate(m)]
            return float(np.mean(values)) if values else None

        summary.append({
            "family": family,
            "ratio": ratio or None,
            "param": param,
            "instances": len(members),
            "unsat_count": sum(1 for m in members if m.get("sat") is False),
            "sb_up_mean_unsat": mean("sb_up", lambda r: r.get("sat") is False),
            "depth_up_mean_unsat": mean("depth_up", lambda r: r.get("sat") is False),
            "sb_up_mean_sat": mean("sb_up", lambda r: bool(r.get("sat"))),
            "wb_up_mean_sat": mean("wb_up", lambda r: bool(r.get("sat"))),
            "missing": sum(1 for m in members if m.get("sb_up") is None or m.get("depth_up") is None),
        })
    lines = [
        "# Scaling of exact UP-decisive information (auto-generated)",
        "",
        "Means over seeds; SAT and UNSAT members are averaged separately. Missing = budget exhausted.",
        markdown_table(summary, ["family", "ratio", "param", "instances", "unsat_count", "sb_up_mean_unsat", "depth_up_mean_unsat", "sb_up_mean_sat", "wb_up_mean_sat", "missing"]),
    ]
    (RESULTS / "scaling_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- maximum K search


def _maxk_task(item: dict[str, Any]) -> dict[str, Any]:
    """Local search over UNSAT 3-CNFs on n variables maximising the exact strong UP-backdoor.

    Starts either from a random 3-CNF or from a Tseitin formula on a cubic
    graph (a strong structured baseline); moves replace, add, or delete a clause.
    """
    n, m, seed, steps = item["n"], item["m"], item["seed"], item["steps"]
    rng = random.Random(seed)
    variables = list(range(1, n + 1))

    def score(cnf: CNF) -> float:
        if is_satisfiable_bruteforce(cnf):
            return -1.0
        return float(strong_backdoor(UnitPropagation(CompiledCNF(cnf)), Budget(200_000), seed=seed)[0])

    def random_clause() -> tuple[int, ...]:
        return tuple(v if rng.random() < 0.5 else -v for v in rng.sample(variables, 3))

    if item.get("start") == "tseitin":
        graph = gen.connected_random_regular(3, 2 * n // 3, rng) if n > 6 else nx.complete_graph(4)
        current = [tuple(c) for c in gen.tseitin(graph, {next(iter(graph.nodes)): 1}).clauses]
    else:
        current = [random_clause() for _ in range(m)]
    best_cnf = CNF.build(n, current)
    best = current_score = start_score = score(best_cnf)
    for _ in range(steps):
        candidate = list(current)
        move = rng.random()
        if move < 0.6 or len(candidate) < 2:
            candidate[rng.randrange(len(candidate))] = random_clause()
        elif move < 0.8:
            candidate.append(random_clause())
        else:
            candidate.pop(rng.randrange(len(candidate)))
        cnf = CNF.build(n, candidate)
        if cnf.num_clauses < len(candidate):
            continue
        try:
            value = score(cnf)
        except BudgetExceeded:
            continue
        if value >= current_score:
            current, current_score = candidate, value
            if value > best:
                best, best_cnf = value, cnf
    return {
        "n": n,
        "start": item.get("start", "random"),
        "m_start": m,
        "m_best": best_cnf.num_clauses,
        "seed": seed,
        "start_sb_up": start_score,
        "best_sb_up": best,
        "best_frac": best / n if best >= 0 else None,
        "formula": best_cnf.to_dimacs(),
    }


def run_maxk(args: argparse.Namespace) -> None:
    """Search for UNSAT 3-CNFs that force K close to n."""
    items = []
    for n in ((6, 9) if args.quick else (6, 7, 8, 9, 12)):
        for factor in ((6,) if n >= 12 else (4, 6, 8)):
            for seed in range(2 if args.quick else 3):
                items.append({"n": n, "m": factor * n, "seed": seed, "steps": 150 if args.quick else (400 if n >= 12 else 800)})
        if n in (6, 9, 12):
            for seed in range(2 if args.quick else 3):
                items.append({"n": n, "m": 0, "seed": seed, "steps": 150 if args.quick else (400 if n >= 12 else 800), "start": "tseitin"})
    rows = parallel_map(_maxk_task, items, args.workers)
    write_csv(RESULTS / "maxk.csv", rows)
    best: dict[tuple[int, str], dict[str, Any]] = {}
    for row in rows:
        key = (row["n"], row["start"])
        if key not in best or row["best_sb_up"] > best[key]["best_sb_up"]:
            best[key] = row
    summary = [
        {"n": n, "start": start, "start_sb_up": r["start_sb_up"], "best_sb_up": r["best_sb_up"], "best_frac": r["best_frac"], "m_best": r["m_best"]}
        for (n, start), r in sorted(best.items())
    ]
    lines = [
        "# Largest strong UP-backdoor found for UNSAT 3-CNF on n variables (auto-generated)",
        "",
        "Lower bounds on max_F sb_UP(F) from local search (not exhaustive over formulas).",
        "start=tseitin: search seeded with an odd Tseitin formula on a cubic graph (K4 for n=6).",
        markdown_table(summary, ["n", "start", "start_sb_up", "best_sb_up", "best_frac", "m_best"]),
    ]
    (RESULTS / "maxk_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- extras


def _extras_task(item: dict[str, Any]) -> dict[str, Any]:
    cnf = build_instance(item)
    up = UnitPropagation(CompiledCNF(cnf))
    row: dict[str, Any] = {"family": item["family"], "size": item["size"], "n": cnf.num_vars}
    for key, func in (
        ("sb_up", lambda: strong_backdoor(up, Budget(item["budget"]))[0]),
        ("depth_up", lambda: adaptive_depth(up, Budget(item["budget"]))),
        ("wb_up", lambda: (weak_backdoor(up, Budget(item["budget"])) or (None,))[0]),
    ):
        if key in item.get("skip", ()):
            continue
        start = time.perf_counter()
        try:
            row[key] = func()
        except BudgetExceeded:
            row[key] = None
        row[f"{key}_seconds"] = round(time.perf_counter() - start, 1)
    return row


def run_extras(args: argparse.Namespace) -> None:
    """Dedicated larger-budget runs cited in the report (PHP(5->4), long AND-chains)."""
    items: list[dict[str, Any]] = [{"family": "php", "size": 4, "budget": 60_000_000, "skip": ("wb_up",)}]
    for size in (4, 6, 8, 10, 12, 16, 20, 24, 32):
        skip = ("sb_up",) if size > 16 else ()
        items.append({"family": "circuit-and-chain-false", "size": size, "budget": 5_000_000, "skip": skip})
    rows = parallel_map(_extras_task, items, args.workers)
    write_csv(RESULTS / "extras.csv", rows)
    lines = [
        "# Dedicated larger-budget runs (auto-generated)",
        "",
        markdown_table(rows, ["family", "size", "n", "sb_up", "depth_up", "wb_up", "sb_up_seconds", "depth_up_seconds"]),
    ]
    (RESULTS / "extras_summary.md").write_text("\n".join(lines) + "\n")


# --------------------------------------------------------------------------- CLI


SUITES: dict[str, Callable[[argparse.Namespace], None]] = {
    "definitions": run_definitions,
    "matched": run_matched,
    "tseitin": run_tseitin,
    "scaling": run_scaling,
    "maxk": run_maxk,
    "census": run_census,
    "extras": run_extras,
    "resummarize": run_resummarize,
}


def main(argv: Iterable[str] | None = None) -> None:
    """Parse arguments and run the selected suites."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("suite", choices=sorted(SUITES) + ["all"])
    parser.add_argument("--quick", action="store_true", help="smaller populations for a fast smoke run")
    parser.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    parser.add_argument("--results", type=Path, default=None, help="output directory (default: results/)")
    args = parser.parse_args(list(argv) if argv is not None else None)
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    global RESULTS
    if args.results is not None:
        RESULTS = args.results
    RESULTS.mkdir(parents=True, exist_ok=True)
    suites = list(SUITES) if args.suite == "all" else [args.suite]
    for name in suites:
        start = time.perf_counter()
        LOGGER.info("running suite %s", name)
        SUITES[name](args)
        LOGGER.info("suite %s finished in %.0fs", name, time.perf_counter() - start)


if __name__ == "__main__":
    main()
