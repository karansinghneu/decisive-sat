# A 2-core covering upper bound for the Gaussian-elimination backdoor of nonlinearly perturbed Tseitin formulas

*Theory write-up, 2026-12-06. Extends Theorem 4.4 of `REPORT.md` (repository root)
(pure-Tseitin characterization: `sb_UP = c`, `dt_UP(odd) = g_forest`, `sb_gauss = 0`). This note treats
the hybrid object: a Tseitin (GF(2)) parity system in which some vertices carry an arbitrary non-affine
Boolean constraint instead of a parity. The experimental companion is
`../experiments/perturb/NOTES.md`; the prior-art check is `../literature/NOVELTY.md`.*

**Status discipline.** "Theorem" / "Lemma" below are mathematical proofs. "Computation" / "observed"
denote exact exhaustive checks on small instances (a standalone brute-force verifier written for this
note; it does **not** touch the `experiments/` tree). A computation is never cited as a proof. The
honest bottom line is in §9.

---

## 1. Setup and definitions

### 1.1 The hybrid Tseitin formula `T(G, chi, W)`

Let `G = (V, E)` be a finite connected graph, **without self-loops** (parallel edges allowed, as in
REPORT §4.4). Variables are the edges: one Boolean variable `x_e` per `e in E`. A *charge* is a map
`chi : V -> {0,1}`. A set `W ⊆ V` of vertices is designated **nonlinear**.

Each vertex `v` imposes a Boolean constraint on the set `U_v` of its incident edges:

* if `v ∉ W` (*linear vertex*): `⊕_{e ∈ U_v} x_e = chi(v)` (the ordinary Tseitin/XOR constraint);
* if `v ∈ W` (*nonlinear vertex*): an arbitrary Boolean function `h_v : {0,1}^{U_v} -> {0,1}`
  that is **not affine** (not of the form `⊕ x_e ⊕ const`); the constraint is `h_v(x_{U_v}) = 1`.

**Direct ("forbid") CNF encoding (load-bearing; §7).** Every vertex constraint `g_v(x_{U_v}) = 1`
is encoded by exactly one clause per *non-accepting* assignment `b ∈ {0,1}^{U_v}`: the clause that is
false only at `b`, i.e. `⋁_{e: b_e = 0} x_e ∨ ⋁_{e: b_e = 1} ¬x_e`. For a linear vertex of degree `d`
this is the usual `2^{d-1}` parity clauses; **no auxiliary variables are introduced for any vertex.**
This is bit-identical to the reference XOR encoding on linear vertices, so `T(G, chi, ∅)` is exactly the
pure Tseitin formula `T(G, chi)` of REPORT §4.4.

Because a function of `≤ 1` variable is affine, a vertex of degree `≤ 1` cannot be made nonlinear; such a
"perturbation" is silently the XOR constraint. Hence every genuinely nonlinear vertex has degree `≥ 2`.

### 1.2 The 2-core and the covering number

The **2-core** of `G` is the subgraph left after iteratively deleting vertices of degree `≤ 1`. Write
`C ⊆ E` for its edge set. Standard facts used throughout:

* every vertex of the 2-core has `≥ 2` incident edges in `C` (minimum degree `≥ 2`);
* `E ∖ C` is a forest, and each of its maximal tree components attaches to the 2-core at **exactly one**
  vertex (its *root*, which lies in the 2-core); every non-root vertex of such a hanging tree is outside
  the 2-core. (If `C = ∅`, `G` itself is a tree.)

The **2-core degree** of `v`, written `d_v`, is the number of its incident edges lying in `C`. Thus
`d_v = 0` for vertices outside the 2-core (*tree vertices*) and `d_v ≥ 2` for 2-core vertices.

> **Definition (2-core covering number).**
> `cov(G, W) = min { |S| : S ⊆ C and for every v ∈ W, #{ e ∈ C : e incident to v, e ∉ S } ≤ 1 }.`

`cov` counts **edges**, not vertices. Equivalently, `S` must delete at least `d_v − 1` of the incident
2-core edges of every nonlinear vertex `v` (a set-cover/hitting-set problem on 2-core edges). A nonlinear
vertex with `d_v ≤ 1` (a tree vertex) imposes no requirement and costs 0, matching "tree vertices cost 0".

### 1.3 The engine and `sb_gauss`

Fix the **UP+Gauss** base class exactly as in REPORT §2.3 / Part 4 of §4.4: a CNF is *decided by
UP+Gauss* if, running unit propagation (UP) to a fixpoint and then extracting XOR constraints by grouping
the surviving clauses by variable set and accepting *complete parity classes* (a group of `2^{k−1}`
clauses forbidding exactly one parity on `k` variables), the resulting GF(2) system together with any
surviving clauses lets the propagator answer **SAT** (UP satisfied everything, or the XOR system is
consistent and no non-parity clause survives) or **CONFLICT** (UP falsified a clause, or the XOR system
is inconsistent). Otherwise it answers **OPEN**.

A set `S ⊆ E` is a **strong UP+Gauss backdoor** if for *every* assignment `alpha : S -> {0,1}` the
residual `T(G, chi, W)|alpha` is decided by UP+Gauss. Then

> `sb_gauss(T(G, chi, W)) = min { |S| : S is a strong UP+Gauss backdoor }.`

This is the WGS-2003 strong backdoor (Williams–Gomes–Selman) for the sub-solver "UP + GF(2)
Gaussian elimination". For pure Tseitin, `sb_gauss = 0` (REPORT §4.4 Part 4): the whole formula is one
GF(2) system.

### 1.4 Notation carried from REPORT §4.4

For a partial edge-assignment `beta`, `H_beta = (V, E ∖ dom beta)` is the graph of unassigned edges (all
vertices kept); the *free degree* of a vertex is its degree in `H_beta`. The *residual charge* /
*residual function* of a vertex is its constraint with the assigned incident edges substituted. The
**residual-clause analysis** of REPORT §4.4 holds verbatim for *any* vertex function under the direct
encoding: substituting values on some incident edges of `v` turns `v`'s clause set into the complete
forbid-CNF of the restricted function on `v`'s free incident edges. Consequently, at a vertex of free
degree `f`:

* `f = 0`: `v` has a falsified clause iff its residual constant is 0 (reject), else all its clauses are
  satisfied;
* `f = 1`: `v`'s residual is a function of one variable — either it *forces* that variable (a unit
  clause), is *vacuous* (both values accepted; no surviving clause), or is *contradictory* (neither value
  accepted; a falsified/empty clause). In every case the residual is **affine**;
* `f ≥ 2`: `v`'s surviving clauses are the forbid-CNF of its residual function on `≥ 2` variables.

The cyclomatic number is `c = |E| − |V| + 1` (equal to the cyclomatic number of the 2-core, since the
hanging forest contributes 0).

---

## 2. The decision criterion

Everything reduces to a single local criterion for when UP+Gauss decides a branch.

> **Lemma D (affine-residual criterion).** Let `beta` be the UP-closure of some assignment (no unit
> clause, no falsified clause; not everything satisfied). If **every nonlinear vertex `v ∈ W` has free
> degree `≤ 1` under `beta`**, then UP+Gauss decides the formula (it answers SAT or CONFLICT).

*Proof.* At the UP fixpoint `beta` no clause is unit or falsified. Take any surviving (unsatisfied)
clause; it comes from some vertex `x` of free degree `f`. If `f = 0` the vertex has no surviving clause
(it is satisfied, else UP would have stopped at a falsified clause). If `f = 1`, `x`'s residual is affine:
non-vacuous ⇒ a unit clause (impossible at the fixpoint), contradictory ⇒ a falsified clause (impossible),
hence vacuous ⇒ no surviving clause. So every surviving clause comes from a vertex of free degree `≥ 2`.
By hypothesis such a vertex is **linear**; its surviving clauses are, by the residual-clause analysis,
exactly the complete parity class of `⊕_{e free at x} x_e = (residual charge of x)`. In a simple graph two
distinct vertices never share the same incident-edge set, so the clause groups are disjoint and each is a
full parity class; the Gauss detector recovers one XOR row per such vertex and **no non-parity clause
survives**. Gaussian elimination then certifies the GF(2) system as consistent (SAT) or inconsistent
(CONFLICT). ∎

(The simple-graph remark only removes a degenerate parallel-edge coincidence, handled exactly as in
REPORT §4.4 Part 4; it never weakens the upper bound, and the brute-force verifier uses the literal
detector, so if anything it under-reports "decided".)

Lemma D is a *sufficient* condition. Its converse ("free degree `≥ 2` at some nonlinear vertex ⇒ OPEN")
is **not** exact: a nonlinear function can *restrict* to an affine function on `≥ 2` free variables (then
its clauses do form a parity class and Gauss still decides). This asymmetry is the source of the
"UNSAT/degeneracy collapse" of §6 and is why the matching lower bound is hard.

---

## 3. Main theorem (upper bound)

> **Theorem 1.** If every nonlinear vertex lies in the 2-core, i.e. **`W ⊆ V(2\text{-core}(G))`**, then
> `sb_gauss(T(G, chi, W)) ≤ cov(G, W)` for every charge `chi`.

The hypothesis `W ⊆ V(2\text{-core})` is exactly "every nonlinear vertex has 2-core degree `≥ 2`",
equivalently "every hanging-tree vertex is linear". §4 shows this hypothesis is **necessary**: dropping it
makes the bound false.

### 3.1 The peeling lemma

> **Lemma Peel.** Assume `W ⊆ V(2\text{-core})`. Let `S ⊆ C` and `alpha : S -> {0,1}`, and let `beta` be
> the UP-closure of `alpha` on `T(G, chi, W)|alpha` (if UP did not already report CONFLICT). Then **every
> edge of `E ∖ C` (every tree edge) is assigned in `beta`.**

*Proof.* Suppose not. The free tree edges `(E ∖ C) ∖ dom beta` form a non-empty forest `F`. Pick any
component of `F`; it is a subtree of one hanging tree, whose only possible 2-core vertex is that hanging
tree's root. A tree with `≥ 1` edge has `≥ 2` leaves, and at most one of them is the root, so `F` has a
leaf `y` that is **not** a 2-core vertex. Being outside the 2-core, `y` has no incident 2-core edge and
(as a leaf of `F`) exactly one free tree edge, hence free degree `1` under `beta`. By hypothesis `y ∉ W`,
so `y` is linear; the residual of an XOR on one free variable is a **unit clause** — never vacuous. Thus
UP could still fire at `y`, contradicting that `beta` is a fixpoint. ∎

The single place the hypothesis is used: a linear leaf *always forces*, so hanging trees peel completely.
A nonlinear leaf could instead be *vacuous* and leave its edge dangling — this is the gap of §4.

### 3.2 Proof of Theorem 1

Let `S` attain `cov(G, W)` (so `S ⊆ C`, `|S| = cov(G, W)`, and every `v ∈ W` has `≤ 1` incident 2-core
edge outside `S`). Fix any `alpha : S -> {0,1}`. Run UP on `T(G, chi, W)|alpha`. If UP reports CONFLICT,
the branch is decided. Otherwise let `beta` be the UP-closure. For any `v ∈ W`:

* every tree edge incident to `v` is assigned in `beta` (Lemma Peel);
* its free incident 2-core edges number `≤ #{ e ∈ C : e incident v, e ∉ S } ≤ 1` (choice of `S`; UP only
  assigns *more* edges, never fewer).

Hence every nonlinear vertex has free degree `≤ 1` under `beta`, and Lemma D decides the branch. As this
holds for every `alpha`, `S` is a strong UP+Gauss backdoor, so
`sb_gauss ≤ |S| = cov(G, W)`. ∎

**Remark (robustness, and why the proof does not care how many vertices are nonlinear).** The argument
fixes `v`'s free 2-core edges *directly* through `S`; it never relies on peeling 2-core edges or on one
nonlinear vertex helping another. So Theorem 1 is insensitive to `|W|` and to the particular functions
`h_v`. This matches computation: with *every* 2-core vertex made nonlinear and arbitrary non-affine
functions, `sb_gauss ≤ cov` held in **0 violations over 2400 random instances** on `theta_4`, `K_4`,
`prism` (and 700 more with `≤ 2` nonlinear vertices, 120 with AND/MAJ). Not one `sb_gauss > cov` was ever
produced under `W ⊆ V(2\text{-core})`.

---

## 4. The general-`W` bound is false: the stranding gap

The proof skeleton originally asked to peel `v`'s tree edges "by Lemma A ... at/through nonlinear vertices
of effective degree 1". Lemma Peel shows this is valid **only** when hanging-tree vertices are linear. If
a nonlinear vertex sits on a hanging tree it can become *vacuous* at effective degree 1 and **strand** its
edge toward the 2-core; if that edge lands on a nonlinear 2-core vertex, the latter keeps `≥ 2` free edges
with a genuinely non-affine residual, and UP+Gauss returns OPEN. The bound then fails.

### 4.1 Explicit counterexample (nonlinear 2-core vertex + nonlinear tail)

Vertices `v, s, t, x, y, w, z`; edges (indices in build order)
`0=(v,s), 1=(s,t), 2=(t,v), 3=(t,x), 4=(x,y), 5=(y,t), 6=(v,w), 7=(w,z)`. Two triangles `v,s,t` and
`t,x,y` share `t` (the 2-core, `C = {0,1,2,3,4,5}`); a tail `v—w—z` hangs off `v` (tree edges `6,7`). Let
`v` and `w` both be **AND** vertices (`v ∈ W` is a 2-core vertex of 2-core degree 2; `w ∈ W` is a tree
vertex of 2-core degree 0), all charges 0.

`cov(G, W) = 1` (fix one of `v`'s two 2-core edges `{0,2}`; `w` costs 0). But (exhaustive computation):

```
sb_gauss = 2   (e.g. S = {0,2}),   cov = 1,   c = 2.
```

Mechanism, for `S = {0}` (the cov-set) and `alpha(x_0)=1`: the leaf `z` forces `x_7`; then `w = AND`
becomes **vacuous** on its tail edge `x_6` and strands it at `v`; the triangle `t,x,y` is an unbroken free
cycle so `x_2` is not forced; `v` is left with the two free edges `x_2, x_6` and a non-affine residual
`(¬x_2 ∨ ¬x_6)` that is not a parity class — **OPEN**. Every single-edge `S` fails on some `alpha`, so
`sb_gauss = 2 > 1 = cov`.

### 4.2 Minimal counterexample: a pure tree

Even more starkly, take the path `0—1—2—3—4` (`c = 0`, `C = ∅`, so `cov = 0` for any `W`) with the three
internal vertices `{1,2,3}` all **AND** and all charges 0. Computation gives `sb_gauss = 1 > 0 = cov`
(and paths of length `≤ 3` do **not** suffice — three *consecutive* nonlinear internal vertices are
needed, so vertex 2 is stranded from both sides). This is the smallest witness that, for general `W`,
neither `cov` nor `c` bounds `sb_gauss`.

### 4.3 Consequence

`sb_gauss ≤ cov(G, W)` is a **theorem under `W ⊆ V(2\text{-core})`** and **false in general**. The clean,
honest statement keeps the hypothesis. (A sufficient relaxation that still holds: no nonlinear vertex has
a nonlinear vertex anywhere in a hanging tree attached to it — i.e. each tree hanging off a nonlinear
2-core vertex is linear. `W ⊆ V(2\text{-core})` is the simplest sufficient condition and is what all
2-connected test graphs satisfy automatically, since then `C = E`.)

---

## 5. The `k = 1` corollary

> **Corollary 2.** Let `W = {v}` be a single nonlinear vertex.
> (i) If `v` is a 2-core vertex of 2-core degree `d_v`, then `cov(G, {v}) = d_v − 1`, and
> `sb_gauss ≤ d_v − 1`.
> (ii) Moreover `sb_gauss ≤ min(d_v − 1, c)` (interpret `d_v − 1 = +∞`, i.e. no constraint, when `v` is a
> tree vertex, where instead `sb_gauss = cov = 0`).

*Proof.* (i) With one nonlinear vertex the covering requirement is only "delete `≥ d_v − 1` of `v`'s `d_v`
incident 2-core edges", whose minimum is `d_v − 1`; and `v` is a 2-core vertex, so Theorem 1 applies,
giving `sb_gauss ≤ cov = d_v − 1`.

(ii) The bound `sb_gauss ≤ c` holds for a **single** nonlinear vertex regardless of where it sits. Let
`S` be a feedback edge set, `|S| = c`, so that `H_alpha = (V, E ∖ S)` is a spanning forest for every
`alpha : S -> {0,1}`. Let `beta` be the UP-closure. The free-edge graph `H_beta ⊆ H_alpha` is acyclic. If
`H_beta` had an edge it would have `≥ 2` leaves (free degree 1). A *linear* vertex of free degree 1 forces
(unit), impossible at the fixpoint; so every leaf of `H_beta` must be nonlinear. But there is only one
nonlinear vertex, hence `≤ 1` nonlinear leaf, contradiction. Therefore `H_beta` is edgeless: every vertex
has free degree 0, Lemma D decides, and `S` is a strong backdoor, giving `sb_gauss ≤ c`. Combining with
(i) gives `min`. If `v` is a tree vertex, its single hanging position is resolved by peeling (its linear
neighbours force all but one of its edges, then its own 1-free-variable residual is affine), the formula
reduces to pure Tseitin on the 2-core, and `sb_gauss = 0 = cov`. ∎

Computation: `sb_gauss ≤ min(d_v − 1, c)` held in **0 violations over 6078 random single-vertex
instances** with arbitrary non-affine functions on `theta_4, K_4, prism, C_6`; and for AND/MAJ vertices
(the charge-insensitive "clean" families) `sb_gauss = min(d_v − 1, c)` **exactly in 800/800** random
cases. The `−1` and the degree scaling reproduce the NOTES degree-effect table
(`sb_gauss(k=1) = d_v − 1` on grid corners/edges/centres, wheel rims/hubs).

**Caution.** The feedback-set argument in (ii) breaks for `|W| ≥ 3`: in the resulting forest two nonlinear
leaves can both be vacuous and strand a third nonlinear vertex. Computation confirms `sb_gauss > c` then
occurs (e.g. all vertices of `prism` nonlinear with arbitrary functions: `sb_gauss = 5 > 4 = c`). **So
`sb_gauss ≤ c` is not a theorem for general `W`** — only `sb_gauss ≤ cov` survives (Theorem 1), because
the `cov` proof never forms a forest.

---

## 6. Equality: honest discussion

The upper bound `sb_gauss ≤ cov` is proved (Theorem 1, under `W ⊆ V(2\text{-core})`). Equality
`sb_gauss = cov` is **not** general; the data and the following constructions refute it, via exactly the
two failure modes flagged in NOTES.

### 6.1 Failure mode (a): low cyclomatic saturation

By Corollary 2(ii), a single nonlinear vertex obeys `sb_gauss ≤ c`. Whenever the graph has too few
independent cycles — `c < d_v − 1 = cov` — the bound saturates strictly below `cov`. Concrete (computed):

* `C_5` with two nonlinear vertices: `cov = 2`, but `c = 1`, so `sb_gauss = 1 < 2` (one edge breaks the
  only cycle, leaving a forest that UP+Gauss finishes). This is the "theta+tail / prism+2tails low-`c`"
  mode of NOTES.

For a single nonlinear vertex the exact law is the clean `sb_gauss = min(d_v − 1, c)` (computed, AND/MAJ),
so saturation is fully understood in the `k = 1` regime; its *upper* half is the proven Corollary 2.

### 6.2 Failure mode (b): function-degeneracy / UNSAT-collapse

A particular non-affine function can need **fewer** than `d_v − 1` fixes, because its residuals linearize
or refute early (the converse of Lemma D is not exact). Explicit, within `W ⊆ V(2\text{-core})`:

* `theta_4` (`C = {all 5 edges}`, `c = 2`), vertex `v` of 2-core degree 3, with the non-affine constraint
  that accepts exactly the patterns `{(1,0,1),(1,1,0)}` on its incident edges `((v,·))`. Then `cov = 2`
  but `sb_gauss = 1`. The function is secretly `(x_{e0} = 1) ∧ (x_{e3} ⊕ x_{e4} = 1)`: fixing the single
  edge `e0` either refutes it (`e0 = 0`) or reduces it to a parity, so one fix linearizes everything.
* AND with the "wrong" charge is the NOTES degeneracy: `AND = 1` becomes `d` unit clauses forcing all
  incident edges (often flipping the formula to a Gauss-refutable UNSAT), `AND = 0` becomes a single
  wide clause. In the §4.1 graph, flipping the reference charge turns the `sb_gauss = 2` instance into
  `sb_gauss = 0` — total collapse. `rand` behaves similarly (NOTES: `ladder5`/`grid3x3`-corner give
  `sb_gauss = 0`). These are genuine, structural, and function-dependent.

### 6.3 Best statement on equality

* **Proven:** `sb_gauss ≤ cov` (Theorem 1); `sb_gauss ≤ min(d_v − 1, c)` for `k = 1` (Corollary 2).
* **Conjecture (equality, not proved).** *Let `W ⊆ V(2\text{-core})`. Suppose (expansion) `c` is large
  enough that no cover smaller than `cov` exists even allowing non-incident cuts — concretely each
  nonlinear vertex's incident 2-core edges lie on `≥ d_v` edge-disjoint cycles so that fixing fewer than
  `d_v − 1` of them, plus any `o(girth)` other edges, cannot force them through the linear part — and
  (genericity) every restriction of each `h_v` obtained by fixing `≤ d_v − 2` incident edges is still
  non-affine and the formula stays satisfiable on the branch. Then `sb_gauss = cov`.* The hypotheses are
  exactly what rules out modes (a) and (b). The AND/MAJ families on expanders meet them and give equality
  `800/800` in computation. **This direction is not proved here**; see §8. The difficulty is intrinsic:
  the lower bound must (i) show that fixing few edges cannot force a nonlinear vertex's edges via the GF(2)
  part (a width/expansion statement about the *linear* subsystem, in the spirit of Ben-Sasson–Wigderson
  and the Galesi–Talebanfard–Torán Tseitin games), and (ii) rule out the non-exact converse of Lemma D
  (a Boolean-function condition on `h_v`). Neither has a one-line argument.

---

## 7. Encoding dependence

Theorem 1 is proved **only for the direct, no-auxiliary-variable encoding** of §1.1. The single step that
uses it is Lemma D together with the residual-clause analysis: *a vertex of free edge-degree `≤ 1` has an
affine residual whose forbid-CNF is a unit / empty / nothing.* This is true precisely because the only
variables at the vertex are its incident **edges**.

With an auxiliary-variable (Tseitin/circuit-style) encoding of a nonlinear gate `h_v` — gate variables
`g_v,1, …` and clauses relating them to the edges — fixing `v`'s incident edges to leave `≤ 1` free edge
does **not** make `v`'s clauses affine: the auxiliary variables remain free, and the gadget relating them
is in general non-affine (that is the point of encoding a nonlinear function), so the Gauss detector sees
surviving non-parity clauses and UP need not resolve them. Thus **step 2 (Lemma Peel ⇒ affine residual)
breaks at the auxiliary variables**, and additionally a backdoor might have to fix auxiliary variables not
counted by `cov`. 

**Conjecture (encoding robustness, not proved).** Under a standard auxiliary-variable encoding the bound
`sb_gauss ≤ cov(G, W)` does **not** survive unchanged; the honest expectation is `sb_gauss` can *exceed*
`cov` (more fixes needed, because auxiliary variables add their own obstructions), though `cov` should
remain a lower-order structural term. The separate auxiliary-encoding experiment is the right way to
settle this; this note makes no claim there beyond identifying the exact breaking point.

---

## 8. Open / unproved

1. **Equality lower bound.** Prove `sb_gauss ≥ cov` under a clean expansion+genericity hypothesis
   (§6.3). Needs a width/expansion lower bound on the *linear* residual plus a non-degeneracy condition on
   the `h_v`. Not proved.
2. **A valid covering for general `W`.** Find the correct parameter when nonlinear tree vertices are
   allowed — a covering that also neutralizes stranding (e.g. charge each hanging tree that connects two
   nonlinear vertices). `cov` alone is not an upper bound there (§4).
3. **`sb_gauss ≤ c` for general `W`.** Characterize when the feedback-set bound holds; it fails for
   `≥ 3` adjacent nonlinear vertices (§5 caution). Conjecture: holds when the nonlinear vertices induce no
   path of length `≥ 2` in a spanning-forest sense.
4. **Auxiliary-variable encoding** (§7): does any `cov`-type bound hold, and with what constant?
5. **Exact converse of Lemma D.** Characterize the restrictions of `h_v` that keep a free-degree-`≥ 2`
   vertex affine (this governs when collapse happens).
6. `dt_UP`, `sb_UP`: NOTES reports no clean closed form (the per-vertex additive correction is refuted for
   UP). Not addressed here; this note is about `sb_gauss` only.

---

## 9. What is a theorem vs. what is conjecture (blunt summary)

**Theorems (proved here):**

* **Theorem 1 (main deliverable).** If `W ⊆ V(2\text{-core}(G))` then `sb_gauss(T(G, chi, W)) ≤ cov(G,W)`
  for all `chi`, in the direct encoding. **The upper bound is PROVED** (via Lemma D + Lemma Peel).
* **Lemma D** (affine-residual ⇒ UP+Gauss decides) and **Lemma Peel** (linear hanging trees peel
  completely) are proved.
* **Corollary 2 (`k = 1`).** `cov(G, {v}) = d_v − 1` and `sb_gauss ≤ min(d_v − 1, c)`; both parts proved.

**False in general (with explicit counterexamples):**

* `sb_gauss ≤ cov` **without** the `W ⊆ V(2\text{-core})` hypothesis — the stranding graph of §4.1
  (`sb_gauss = 2 > 1 = cov`) and the pure path `P_5` of §4.2 (`sb_gauss = 1 > 0 = cov`).
* `sb_gauss ≤ c` for general `W` — all-nonlinear `prism` gives `sb_gauss = 5 > 4 = c`.
* Equality `sb_gauss = cov` in general — saturation (`C_5`, §6.1) and collapse (`theta_4` function, §6.2;
  AND/`rand` UNSAT-collapse).

**Conjectures (not proved):**

* Equality `sb_gauss = cov` under expansion + function-genericity (§6.3).
* The bound does not survive an auxiliary-variable encoding (§7).

**Steps I am least sure about / flag explicitly.** (i) Lemma D's simple-graph remark (two vertices with
identical free-edge sets) — harmless for an upper bound and matches the reference detector, but stated as a
caveat not a full case analysis. (ii) The equality conjecture's expansion hypothesis is stated
informally; making "cannot force through the linear part" precise is open. (iii) All `0-violation`
statements are exhaustive computations on small graphs (`≤ 9` edges), not proofs — they corroborate the
theorems and sharply refute the false claims, but the asymptotic behaviour (as in REPORT §4.3's caution)
is not visible at these sizes.

---

### References (primary; carried from REPORT §3 and NOVELTY.md)

* Williams, Gomes, Selman. *Backdoors to Typical Case Complexity.* IJCAI 2003. (Strong backdoor = `sb_P`.)
* Gaspers, Misra, Ordyniak, Szeider, Živný. *Backdoors into Heterogeneous Classes of SAT and CSP.*
  JCSS 85 (2017), arXiv:1509.05725. (Backdoors to the affine class; closest prior framework. It gives FPT
  *detection*, excludes affine on the SAT/CNF side, and has no graph-parameter / `cov`-style value.)
* Laitinen, Junttila, Niemelä. *Extending clause learning SAT solvers with complete parity reasoning.*
  CP 2012 (arXiv:1207.0988). (XOR/parity propagation; provenance of the linear endpoint `sb_UP ≤ c`.)
* Galesi, Talebanfard, Torán. *Cops-Robber games and the resolution of Tseitin formulas.* 2020.
  (Tseitin search games; the `g_forest`/`g_edgeless` characterization extended here.)
* REPORT.md §4.4 (Theorem 4.4, Lemmas A/N/P and the UP+Gauss Part 4) — the pure-Tseitin base theory this
  note extends.
