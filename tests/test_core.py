"""Cross-validation of propagators, exact searches, and the Tseitin lemmas."""

from __future__ import annotations

import itertools
import random

import networkx as nx
import numpy as np
import pytest

from decisive_sat import generators as gen
from decisive_sat.adversarial import sign_swap
from decisive_sat.cnf import CNF, is_satisfiable_bruteforce, iter_bits, models, truth_table
from decisive_sat.features import exact_treewidth, feature_signature
from decisive_sat.measures import (
    adaptive_depth,
    strong_backdoor,
    strong_backdoor_bruteforce,
    weak_backdoor,
    weak_backdoor_bruteforce,
)
from decisive_sat.propagation import (
    CONFLICT,
    OPEN,
    SAT,
    CompiledCNF,
    FailedLiteralPropagation,
    GaussUnitPropagation,
    NoPropagation,
    SemanticConstant,
    UnitPropagation,
)
from decisive_sat.semantic import decision_tree_depth, independent_support, min_implicant
from decisive_sat.tseitin_game import cyclomatic_number, game_value


def random_small_formulas(count: int, seed: int) -> list[CNF]:
    rng = random.Random(seed)
    formulas = []
    for _ in range(count):
        n = rng.randint(3, 8)
        k = rng.choice((2, 3, 3))
        m = rng.randint(n, 5 * n)
        formulas.append(gen.random_kcnf(n, m, min(k, n), rng))
    return formulas


def naive_up(cnf: CNF, t: int, f: int) -> tuple[int, int, int]:
    if t & f:
        return CONFLICT, t, f
    changed = True
    while changed:
        changed = False
        for clause in cnf.clauses:
            values = []
            free = []
            for lit in clause:
                bit = 1 << (abs(lit) - 1)
                if t & bit:
                    values.append(lit > 0)
                elif f & bit:
                    values.append(lit < 0)
                else:
                    free.append(lit)
            if any(values):
                continue
            if not free:
                return CONFLICT, t, f
            if len(free) == 1:
                lit = free[0]
                bit = 1 << (abs(lit) - 1)
                if lit > 0:
                    t |= bit
                else:
                    f |= bit
                changed = True
    for clause in cnf.clauses:
        if not any((t >> (abs(l) - 1) & 1) if l > 0 else (f >> (abs(l) - 1) & 1) for l in clause):
            return OPEN, t, f
    return SAT, t, f


def random_partial(n: int, rng: random.Random) -> tuple[int, int]:
    t = f = 0
    for var in range(n):
        r = rng.random()
        if r < 0.25:
            t |= 1 << var
        elif r < 0.5:
            f |= 1 << var
    return t, f


def consistent_models(model_array: np.ndarray, t: int, f: int) -> np.ndarray:
    return model_array[(model_array & (t | f)) == t]


def all_propagators(cnf: CNF) -> list:
    cc = CompiledCNF(cnf)
    return [
        NoPropagation(cc),
        UnitPropagation(cc),
        FailedLiteralPropagation(cc),
        GaussUnitPropagation(cc),
        SemanticConstant(cc, models(cnf)),
    ]


def test_unit_propagation_matches_naive() -> None:
    rng = random.Random(7)
    for cnf in random_small_formulas(60, 1):
        up = UnitPropagation(CompiledCNF(cnf))
        for _ in range(20):
            t, f = random_partial(cnf.num_vars, rng)
            fast = up.closure(t, f)
            slow = naive_up(cnf, t, f)
            assert fast[0] == slow[0]
            if fast[0] != CONFLICT:
                assert fast[1:] == slow[1:]


def test_propagators_are_sound_and_monotone() -> None:
    rng = random.Random(11)
    formulas = random_small_formulas(40, 2) + [gen.tseitin(nx.cycle_graph(4), {0: 1})]
    for cnf in formulas:
        model_array = models(cnf)
        n = cnf.num_vars
        for prop in all_propagators(cnf):
            for _ in range(25):
                t, f = random_partial(n, rng)
                status, t2, f2 = prop.closure(t, f)
                extending = consistent_models(model_array, t, f)
                if status == CONFLICT:
                    assert extending.size == 0, prop.name
                else:
                    assert (t2 & t) == t and (f2 & f) == f
                    assert np.array_equal(consistent_models(model_array, t2, f2), extending), prop.name
                if status == SAT:
                    assert extending.size > 0, prop.name
                if status != OPEN:
                    t3, f3 = t, f
                    for var in range(n):
                        if rng.random() < 0.3 and not ((t3 | f3) >> var & 1):
                            if rng.random() < 0.5:
                                t3 |= 1 << var
                            else:
                                f3 |= 1 << var
                    assert prop.closure(t3, f3)[0] != OPEN, prop.name


def test_up_sat_means_implicant() -> None:
    rng = random.Random(3)
    for cnf in random_small_formulas(30, 3):
        up = UnitPropagation(CompiledCNF(cnf))
        table = truth_table(cnf)
        for _ in range(20):
            t, f = random_partial(cnf.num_vars, rng)
            status, t2, f2 = up.closure(t, f)
            if status == SAT:
                points = np.arange(1 << cnf.num_vars)
                inside = (points & (t2 | f2)) == t2
                assert table[inside].all()


@pytest.mark.parametrize("name", ["none", "up", "failed-literal"])
def test_strong_backdoor_matches_bruteforce(name: str) -> None:
    for index, cnf in enumerate(random_small_formulas(40, 4)):
        cc = CompiledCNF(cnf)
        prop = {"none": NoPropagation, "up": UnitPropagation, "failed-literal": FailedLiteralPropagation}[name](cc)
        fast, mask = strong_backdoor(prop, seed=index)
        slow, _ = strong_backdoor_bruteforce(prop)
        assert fast == slow, cnf.clauses
        ok = True
        variables = list(iter_bits(mask))
        for values in itertools.product((False, True), repeat=len(variables)):
            t = sum(1 << v for v, b in zip(variables, values) if b)
            f = sum(1 << v for v, b in zip(variables, values) if not b)
            ok &= prop.closure(t, f)[0] != OPEN
        assert ok


def test_weak_backdoor_and_ordering_inequalities() -> None:
    for cnf in random_small_formulas(50, 5):
        cc = CompiledCNF(cnf)
        up = UnitPropagation(cc)
        sat = is_satisfiable_bruteforce(cnf)
        weak = weak_backdoor(up)
        assert (weak is not None) == sat
        assert (weak[0] if weak else None) == weak_backdoor_bruteforce(up)
        depth = adaptive_depth(up)
        strong, _ = strong_backdoor(up)
        assert depth <= strong
        if sat:
            assert weak[0] <= depth
            implicant = min_implicant(cnf)
            assert implicant is not None and weak[0] <= implicant
        else:
            assert min_implicant(cnf) is None


def test_semantic_depth_is_decision_tree_complexity() -> None:
    for cnf in random_small_formulas(25, 6):
        table = truth_table(cnf)
        oracle = SemanticConstant(CompiledCNF(cnf), models(cnf))
        assert adaptive_depth(oracle) == decision_tree_depth(table, cnf.num_vars)


def test_min_implicant_matches_subcube_search() -> None:
    for cnf in random_small_formulas(30, 8):
        table = truth_table(cnf)
        n = cnf.num_vars
        best = None
        points = np.arange(1 << n)
        for mask in range(1 << n):
            for bits in iter_subsets(mask):
                inside = (points & mask) == bits
                if table[inside].all():
                    size = bin(mask).count("1")
                    best = size if best is None else min(best, size)
        assert min_implicant(cnf) == best


def iter_subsets(mask: int):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & mask


def small_graphs() -> list[nx.Graph]:
    rng = random.Random(9)
    graphs = [
        nx.cycle_graph(5),
        nx.complete_graph(4),
        nx.circular_ladder_graph(3),
        nx.circular_ladder_graph(4),
        nx.grid_2d_graph(2, 4),
        nx.petersen_graph(),
        gen.connected_random_regular(3, 8, rng),
        nx.path_graph(4),
    ]
    for _ in range(4):
        while True:
            graph = nx.gnm_random_graph(6, 8, seed=rng.randrange(1 << 20))
            if nx.is_connected(graph) and max(d for _, d in graph.degree()) <= 4:
                graphs.append(graph)
                break
    return graphs


def test_tseitin_static_backdoors_equal_cyclomatic_number() -> None:
    rng = random.Random(10)
    for graph in small_graphs():
        cyc = cyclomatic_number(graph)
        odd = gen.tseitin(graph, gen.odd_charges(graph, rng))
        even = gen.tseitin(graph, gen.even_charges(graph, rng))
        assert not is_satisfiable_bruteforce(odd)
        assert is_satisfiable_bruteforce(even)
        up_odd = UnitPropagation(CompiledCNF(odd))
        up_even = UnitPropagation(CompiledCNF(even))
        assert strong_backdoor(up_odd)[0] == cyc
        assert strong_backdoor(up_even)[0] == cyc
        assert weak_backdoor(up_even)[0] == cyc
        assert independent_support(models(even), even.num_vars) == cyc
        gauss_odd = GaussUnitPropagation(CompiledCNF(odd))
        gauss_even = GaussUnitPropagation(CompiledCNF(even))
        assert gauss_odd.closure(0, 0)[0] == CONFLICT
        assert gauss_even.closure(0, 0)[0] == SAT


def test_tseitin_adaptive_depth_equals_graph_games() -> None:
    rng = random.Random(12)
    for graph in small_graphs():
        if graph.number_of_edges() > 15:
            continue
        cyc = cyclomatic_number(graph)
        odd = gen.tseitin(graph, gen.odd_charges(graph, rng))
        even = gen.tseitin(graph, gen.even_charges(graph, rng))
        cc_odd = CompiledCNF(odd)
        assert adaptive_depth(UnitPropagation(cc_odd)) == game_value(graph, "forest")
        assert adaptive_depth(NoPropagation(cc_odd)) == game_value(graph, "edgeless")
        assert adaptive_depth(UnitPropagation(CompiledCNF(even))) == cyc


def test_sign_swap_preserves_signature() -> None:
    rng = random.Random(13)
    cnf = gen.random_kcnf(10, 45, 3, rng)
    signature = feature_signature(cnf)
    changed = 0
    current = cnf
    for _ in range(50):
        nxt = sign_swap(current, rng, strict=True)
        if nxt is None:
            continue
        assert feature_signature(nxt) == signature
        changed += nxt.clauses != current.clauses
        current = nxt
    assert changed > 0


def test_exact_treewidth_known_values() -> None:
    assert exact_treewidth(nx.path_graph(6)) == 1
    assert exact_treewidth(nx.cycle_graph(7)) == 2
    assert exact_treewidth(nx.complete_graph(5)) == 4
    assert exact_treewidth(nx.grid_2d_graph(3, 3)) == 3
    assert exact_treewidth(nx.petersen_graph()) == 4
