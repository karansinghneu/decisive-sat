# Audit handback: paper B (Lean-verified Gaussian-backdoor theorem)

*Drafted 2026-12-27 by copilot-cli/claude-opus-5.5. One pass, in paper order.*

## Legend
- **Status** uses the ledger vocabulary:
  - `proved (Lean)`: the kernel checked it, `sorry`-free;
  - `proved (pencil)`: a written proof only;
  - `empirical`: exact computations on small instances;
  - `cited`;
  - `refuted`.
- **Claim ids** refer to `../claims.json`.
- **Lean names** are in `decisive_sat/lean/DecisiveSat/`, the public copy. Note that the Lean
  `sbGauss` is the paper's `sb_dec`, not `sb_gauss`.
- **Rebuild.** On 2026-12-27 this session rebuilt `decisive_sat/lean` from source: Lean and Mathlib
  `v4.36.0`, Mathlib compiled from source, 18,273 jobs, 129 minutes.
  - The build reported `Build completed successfully`, with no `sorry`. The only warnings were
    deprecations (`if_neg`, `push_neg`) and three unused variables (`hScore`, `ha`, `hreach` of
    `lemmaPeel`).
  - `lake env lean DecisiveSat/Axioms.lean` reproduced `axioms_output.txt` exactly.
  - A scratch file outside the repository printed the axioms of `cov_singleton`,
    `SimpleGraph.IsAcyclic.exists_degree_one` and `sbGauss_le_card`: only propext,
    Classical.choice and Quot.sound.
  - The `decisive_sat` working tree was left unchanged; `.lake/` is ignored.

## A. Statements

### Definitions (§2)
| # | Paper item | What it says | Claim | Lean name | Status / how to check |
|---|---|---|---|---|---|
| 1 | Def 2.1 | 2-core edge set C (largest set with all endpoint degrees ≥ 2), V(C), d_v | — | `twoCoreEdges`, `inTwoCore`, `twoCoreDeg` | definition; faithfulness (F6), the maximality argument is pencil |
| 2 | Def 2.2 | T(G,χ,W), direct encoding, no auxiliary variables | — | `Tformula` | definition; (F4): `h v` acts on whole assignments, but only incident edges enter the clauses |
| 3 | Def 2.3 | residual clauses, complete parity class Par(U,p) | — | `CNF.residualClauses`, `parityCNF` | definition |
| 4 | Def 2.4 | UP+Gauss: residual groups, each complete class is a row; CONFLICT / SAT / OPEN | — | not formalised | definition; implemented as `ResidualGauss` in `experiments/paper_b_checks.py` |
| 5 | Def 2.5 | conservative model `Decided` | — | `Decided`, `IsAllParityClasses` | definition; check (F3): a group must *equal* one class |
| 6 | Lemma 2.6 | `Decided` ⇒ UP+Gauss decides | GC_THM (transfer) | — | proved (pencil, 3 lines); not formalised |
| 7 | Def 2.7, eq. (1) | strong backdoor; sb_gauss ≤ sb_dec | GC_THM | `IsStrongBackdoor`, `sbGauss` (= sb_dec), `sbGauss_le_card` | (1) is pencil, from Lemma 2.6 |
| 8 | Def 2.8 | cov(G,W) | — | `IsCover`, `cov`, `cov_mem` | definition |
| 9 | Remark 2.9 | cov is a maximum simple b-matching complement, so polynomial-time; cov(G,V) = \|E\| − ν(G) when C = E | COV_BMATCH | — | proved (pencil); novelty known; b-matching is cited from Schrijver 2003 without a theorem number |

### The theorem and its proof (§3)
| # | Paper item | What it says | Claim | Lean name | Status / how to check |
|---|---|---|---|---|---|
| 10 | Lemma 3.1 | residual clauses at a vertex; (a)–(c) | GC_THM | `freeLits_forbidClause`, `card_freeLits_forbidClause`, `parity_forward`, `parity_backward`, `hasUnit_of_linear_freeDeg_one` | proved (Lean) |
| 11 | Lemma 3.2 | affine-residual criterion ⇒ `Decided` | GC_THM | `lemmaD` (uses `freeDeg_ge_two_of_surviving`, `freeInc_distinct`) | proved (Lean) |
| 12 | Lemma 3.3 | W ⊆ V(C) ⇒ every non-core edge is assigned at a conflict-free UP fixpoint | GC_THM | `lemmaPeel` (via `TwoCore.unit_vertex_exists`) | proved (Lean). **Check:** the Lean statement also carries S ⊆ C, `a` with domain S, and `UPReaches a b`, which are unused (docstring). The paper states the lemma without them and gives a pencil proof; it is applied in Thm 3.4, where they hold. |
| 13 | Thm 3.4 | W ⊆ V(C) ⇒ sb_gauss ≤ sb_dec ≤ cov | GC_THM | `theorem1` (sb_dec ≤ cov) | proved (Lean) for sb_dec on simple graphs; the transfer to sb_gauss is Lemma 2.6 (pencil) |
| 14 | Lemma 3.5 | a finite forest with an edge has a leaf | FOREST_LEAF | `SimpleGraph.IsAcyclic.exists_degree_one` | proved (Lean); mathematically classical |
| 15 | Cor 3.6(i) | cov(G,{v}) = d_v − 1; sb ≤ d_v − 1 | GC_K1 | `cov_singleton`, `cor2_i` | proved (Lean) |
| 16 | Cor 3.6(ii) | G connected ⇒ sb ≤ c, v anywhere | GC_K1 | `cor2_c_bound` (hypothesis `G.Connected`) | proved (Lean) |
| 17 | Cor 3.6(iii) | sb ≤ min(d_v − 1, c) | GC_K1 | `cor2_ii` | proved (Lean) |
| 18 | Remark 3.7 | the bound holds for every propagator that decides the "linear-only residual" branches, including the reference engine | GC_THM (scope) | — | proved (pencil), not formalised; check that the reference engine's original-clause detection sees each linear vertex's full class |
| 19 | Remark 3.8 | loopless multigraphs: bound for UP+Gauss, but not via `Decided` (two classes with different parities in one group) | — | — | proved (pencil), not formalised |
| 20 | Thm 1.1 | summary of Thm 3.4 and Cor 3.6 | GC_THM, GC_K1 | as above | check that it adds nothing beyond items 13–17 |

### The Lean formalisation (§4)
| # | Paper item | What it says | Claim | Lean name | Status / how to check |
|---|---|---|---|---|---|
| 21 | §4.3 (F1)–(F8) | faithfulness of the formal definitions | — | — | pencil reading. UP confluence (F2) is standard and not formalised. |
| 22 | §4.4 | `#print axioms` output: only propext, Classical.choice, Quot.sound | — | `Axioms.lean`, `axioms_output.txt` | committed output; see "Rebuild" above |
| 23 | §4.5 | Mathlib's `SimpleGraph/Acyclic.lean` has tree leaf lemmas only; a PR is prepared, not submitted | FOREST_LEAF | — | docs page checked 2026-12-27; **the rest of Mathlib was not searched** |

### Tightness and limits (§5)
| # | Paper item | What it says | Claim | Lean name | Status / how to check |
|---|---|---|---|---|---|
| 24 | Obs 5.1 | AND/MAJ (charge 0) single vertex: sb = min(d_v − 1, c) in 100/100, three propagators | GC_K1_EXACT | — | empirical; `paper_b_checks.py` [C] |
| 25 | §5.1 | random non-affine: ≤ in 200/200; strict 4/41/26; zero in 26 | GC_K1_EXACT | — | empirical; [D] |
| 26 | Table 1 | B1–B5 exact values, three propagators | GAUSS_COVER (refuted) | — | exact computation; [B]. **New this paper:** B1 and B4 are engine-dependent (see the ledger correction of 2026-12-27). |
| 27 | §5.2–5.3 | B2 mechanism; B1 branch x_vs = 1 is OPEN (`Decided`, UP+Gauss) and SAT (reference); B4 branch x_a = 0 is CONFLICT (UP+Gauss) and OPEN (`Decided`, reference), so UP+Gauss and the reference engine are incomparable | GAUSS_COVER | — | [B] prints both branch verdicts |
| 28 | §5.4 | prism, all six vertices random: sb = 5 > c = 4, all engines | GAUSS_COVER | — | [B] B5 |
| 29 | §5.5 | auxiliary-variable encoding: sb > cov in 47/51 AND rows (k ≥ 2), 36/38 MAJ rows (k ≥ 3), 21/51 rand rows (k ≥ 2); MAJ prism5 k=5: 9 (edge-only) and 8 (gates allowed) vs cov 5 | GAUSS_COVER (encoding evidence) | — | empirical; `experiments/encoding/out_run.txt`, **not re-run**; the row counts were read off that file by this session |
| 30 | §5.6 | cov(C_n,V) = ⌈n/2⌉ vs g_edgeless(C_n) = 1 + ⌈log₂ n⌉; tree-like Res(⊕) size of lifts 2^{Θ(g_edgeless)} | — | — | cited from "Lifting is Perturbation", Prop 3.3 and §3; that paper lists Prop 3.3 as independently audited |

### Open problems (§6)
| # | Paper item | What it says | Claim | Lean name | Status / how to check |
|---|---|---|---|---|---|
| 31 | §6 | lower bounds, general W, encodings, collapse, UP alone, upstreaming | HYBRID (conjecture), MECH (empirical) | — | stated as open problems; no conjecture is asserted in the paper |

## B. Citations, and what was verified
- **LJN12, Thm 1.**
  - What it says: "If a conjunction of xor-clauses φxor is tree-like, then it is UP-deducible."
  - How it was checked: read in the Springer PDF snippet of *Classifying and Propagating Parity
    Constraints* (CP 2012, LNCS 7514, doi:10.1007/978-3-642-33558-7_28) on 2026-12-27.
  - Correction: `literature/NOVELTY.md` conflates this paper with the same authors' *Extending Clause
    Learning SAT Solvers with Complete Parity Reasoning* (arXiv:1207.0988). The paper cites the CP
    paper.
- **GMOSZ17.** JCSS 85:38–56 (2017), checked in the White Rose eprint snippet. It is cited without a
  theorem number.
- **[Sin26].**
  - Thm 4.4(4) (pure Tseitin sb_gauss = 0) and §4.10, from `decisive_sat/REPORT.md`.
  - Thm 4.4 Part 4: the parallel-edge discussion used in Remark 3.8.
- **[Sin26a].** Prop 3.3 is numbered 3.3 in the compiled draft (`main.aux` of that paper).
- **No theorem numbers cited:** GK14, Sch03, WGS03, SNC09, HJ12, SGM20, Tse68, Urq87, dMU21, mathlib20.
  Page ranges are omitted where they were not verified.

## C. What I could not verify
- **Lean faithfulness beyond §4.3.** A human or AI reading of the formal definitions against the paper
  is still needed. The Lean kernel checks proofs, not meanings.
- **UP confluence.** Used in (F2); standard, and not formalised.
- **Unarchived runs.** The theory note's computations (2400 / 6078 / 800 instances) used a verifier that
  was never archived. The paper relies only on `paper_b_checks.py`.
- **The encoding experiment** was not re-run.
- **Whether any Mathlib file outside `SimpleGraph/Acyclic.lean`** already states a forest-leaf lemma.
- **Novelty** remains a negative literature search. Scholar, DBLP full text and citation graphs were
  not swept (`literature/NOVELTY.md`).
