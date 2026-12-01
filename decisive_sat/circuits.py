"""Boolean circuits and their Tseitin CNF encodings.

Circuits are used to give CNF formulas a meaningful *expression depth*,
fan-in and fan-out, which a flat CNF does not have (every CNF has depth 2).
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field

from decisive_sat.cnf import CNF

GATE_TYPES = ("AND", "OR", "XOR", "NOT")


@dataclass
class Circuit:
    """A combinational circuit.

    Node ids ``0..num_inputs-1`` are inputs; gate ``i`` has node id
    ``num_inputs + i`` and reads earlier nodes only (so the circuit is a DAG).
    """

    num_inputs: int
    gates: list[tuple[str, tuple[int, ...]]] = field(default_factory=list)
    output: int | None = None

    def add(self, op: str, *inputs: int) -> int:
        """Append a gate and return its node id."""
        if op not in GATE_TYPES:
            raise ValueError(f"unknown gate type {op!r}")
        node = self.num_inputs + len(self.gates)
        if any(i < 0 or i >= node for i in inputs):
            raise ValueError("gate inputs must refer to earlier nodes")
        if op == "NOT" and len(inputs) != 1:
            raise ValueError("NOT takes one input")
        if op != "NOT" and len(inputs) < 2:
            raise ValueError(f"{op} needs at least two inputs")
        self.gates.append((op, tuple(inputs)))
        self.output = node
        return node

    @property
    def num_nodes(self) -> int:
        """Inputs plus gates."""
        return self.num_inputs + len(self.gates)

    def depths(self) -> list[int]:
        """Depth of every node (inputs have depth 0)."""
        depth = [0] * self.num_nodes
        for index, (_, inputs) in enumerate(self.gates):
            depth[self.num_inputs + index] = 1 + max(depth[i] for i in inputs)
        return depth

    def depth(self) -> int:
        """Depth of the output node."""
        if self.output is None:
            return 0
        return self.depths()[self.output]

    def fan_out(self) -> list[int]:
        """Number of gates reading each node."""
        counts = [0] * self.num_nodes
        for _, inputs in self.gates:
            for i in inputs:
                counts[i] += 1
        return counts

    def evaluate(self, inputs: list[bool]) -> list[bool]:
        """Values of all nodes on the given input vector."""
        values = list(inputs) + [False] * len(self.gates)
        for index, (op, args) in enumerate(self.gates):
            bits = [values[i] for i in args]
            if op == "AND":
                value = all(bits)
            elif op == "OR":
                value = any(bits)
            elif op == "XOR":
                value = sum(bits) % 2 == 1
            else:
                value = not bits[0]
            values[self.num_inputs + index] = value
        return values


def tseitin_encode(circuit: Circuit, output_value: bool = True, name: str = "circuit") -> CNF:
    """Encode ``circuit(x) == output_value`` as CNF with one variable per node."""
    if circuit.output is None:
        raise ValueError("circuit has no output")
    clauses: list[list[int]] = []
    for index, (op, args) in enumerate(circuit.gates):
        g = circuit.num_inputs + index + 1
        a = [i + 1 for i in args]
        if op == "AND":
            clauses.extend([-g, x] for x in a)
            clauses.append([g] + [-x for x in a])
        elif op == "OR":
            clauses.extend([g, -x] for x in a)
            clauses.append([-g] + a)
        elif op == "NOT":
            clauses.append([g, a[0]])
            clauses.append([-g, -a[0]])
        else:
            if len(a) != 2:
                raise ValueError("XOR gates are encoded with fan-in 2")
            x, y = a
            clauses.extend([[-g, x, y], [-g, -x, -y], [g, -x, y], [g, x, -y]])
    out = circuit.output + 1
    clauses.append([out] if output_value else [-out])
    fan_out = circuit.fan_out()
    meta = {
        "circuit_depth": circuit.depth(),
        "max_fan_in": max((len(args) for _, args in circuit.gates), default=0),
        "max_fan_out": max(fan_out) if fan_out else 0,
        "num_inputs": circuit.num_inputs,
        "num_gates": len(circuit.gates),
    }
    return CNF.build(circuit.num_nodes, clauses, name=name, meta=meta)


def xor_chain(num_inputs: int, order: list[int] | None = None, circuit: Circuit | None = None) -> tuple[Circuit, int]:
    """Parity of the inputs computed left-to-right (depth ``num_inputs - 1``)."""
    circuit = circuit or Circuit(num_inputs)
    order = order or list(range(num_inputs))
    node = order[0]
    for i in order[1:]:
        node = circuit.add("XOR", node, i)
    return circuit, node


def xor_balanced(num_inputs: int) -> Circuit:
    """Parity of the inputs computed by a balanced tree (depth ``ceil(log2 n)``)."""
    circuit = Circuit(num_inputs)
    layer = list(range(num_inputs))
    while len(layer) > 1:
        nxt = []
        for i in range(0, len(layer) - 1, 2):
            nxt.append(circuit.add("XOR", layer[i], layer[i + 1]))
        if len(layer) % 2:
            nxt.append(layer[-1])
        layer = nxt
    return circuit


def and_chain(num_inputs: int) -> Circuit:
    """Conjunction of the inputs as a deep chain (depth ``num_inputs - 1``)."""
    circuit = Circuit(num_inputs)
    node = 0
    for i in range(1, num_inputs):
        node = circuit.add("AND", node, i)
    return circuit


def xor_chain_miter(num_inputs: int, permutation: list[int]) -> Circuit:
    """Miter of two parity chains reading the inputs in different orders.

    The output (``chain1 XOR chain2``) is constantly 0, so asserting it true is
    UNSAT.  Identity order gives a ladder-shaped XOR graph; a random order gives
    an expander-like one, with identical counts of every local statistic.
    """
    circuit = Circuit(num_inputs)
    _, first = xor_chain(num_inputs, list(range(num_inputs)), circuit)
    _, second = xor_chain(num_inputs, permutation, circuit)
    circuit.add("XOR", first, second)
    return circuit


def random_circuit(
    num_inputs: int,
    num_gates: int,
    rng: random.Random,
    ops: tuple[str, ...] = ("AND", "OR", "XOR"),
    window: int | None = None,
) -> Circuit:
    """Random fan-in-2 DAG; ``window`` limits how far back gates may read (deep, narrow circuits)."""
    circuit = Circuit(num_inputs)
    for _ in range(num_gates):
        node = circuit.num_nodes
        low = 0 if window is None else max(0, node - window)
        a, b = rng.sample(range(low, node), 2)
        circuit.add(rng.choice(ops), a, b)
    return circuit


def random_formula_tree(num_inputs: int, num_gates: int, rng: random.Random, ops: tuple[str, ...] = ("AND", "OR")) -> Circuit:
    """Random Boolean *formula*: every gate output is used at most once (fan-out 1).

    Leaves are input variables (inputs may be reused), gates form a tree.
    """
    circuit = Circuit(num_inputs)
    pool: list[int] = [rng.randrange(num_inputs) for _ in range(num_gates + 1)]
    while len(pool) > 1:
        i, j = sorted(rng.sample(range(len(pool)), 2), reverse=True)
        a, b = pool.pop(i), pool.pop(j)
        if a == b:
            b = (b + 1) % num_inputs
        pool.append(circuit.add(rng.choice(ops), a, b))
    return circuit
