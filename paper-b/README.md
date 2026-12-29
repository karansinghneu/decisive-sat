# Paper B: A Machine-Checked 2-Core Bound on Gaussian-Elimination Backdoors for Perturbed Tseitin Formulas

- **Paper:** [`paper/main.pdf`](paper/main.pdf) (17 pages; LaTeX source in `paper/`). Draft preprint,
  not yet on arXiv, not peer reviewed.
- **Lean 4 proof:** [`../lean/`](../lean/) in this repository (zero `sorry`, standard axioms only;
  see `../lean/axioms_output.txt`).
- **Audit checklist:** [`paper/AUDIT_HANDBACK.md`](paper/AUDIT_HANDBACK.md) maps every statement to its
  claim id, Lean name and status. Where it says `decisive_sat/lean/`, read `lean/` at the repository
  root.
- **Companion paper A:** *Lifting is Perturbation*,
  https://github.com/karansinghneu/lifting-is-perturbation

## What is claimed
An **upper bound only**: if every perturbed vertex lies on the 2-core, the minimum strong backdoor of
unit propagation plus Gaussian elimination on T(G,χ,W) is at most the 2-core covering number cov(G,W)
(= d_v − 1 for one perturbed vertex). Machine-checked for a conservative formal model of the
propagator; the transfer to the informal propagator is a short written argument (Lemma 2.6). The exact
law "sb = cov" is **refuted** in the paper; the exact single-vertex values are **empirical** only.

## Use of AI tools
AI agents did the literature search, proofs, Lean formalisation, experiments and drafting. Audits are
by a separate AI system. No human expert has checked the proofs. The author directed the work and
takes full responsibility.

## Layout
| Path | Contents |
|---|---|
| `paper/` | LaTeX source, PDF, audit handback |
| `claims.json` | falsify-first claim ledger for this investigation |
| `experiments/` | `paper_b_checks.py` (the checks the paper relies on) and earlier experiments |
| `theory/` | the original pencil write-up |
| `literature/` | literature map and novelty check |
