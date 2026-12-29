# Paper B draft: "A Machine-Checked 2-Core Bound on Gaussian-Elimination Backdoors for Perturbed Tseitin Formulas"

Target: arXiv cs.LO, with cross-lists cs.CC and cs.DM. This is a draft and is **not submitted**.

## Files and sources

`main.tex` inputs one file per section. They map to their sources as follows.

**Main text**
- **§1 (`sec1-intro.tex`).** No proofs. The credit statements follow `../literature/NOVELTY.md`. The
  LJN12 citation is corrected there to the CP 2012 paper "Classifying and propagating parity
  constraints"; its Theorem 1 was checked in the publisher PDF snippet (see `AUDIT_HANDBACK.md`).
- **§2 (`sec2-defs.tex`).** Definitions from `../theory/GAUSS_COVER_PROOF.md` §1, and from
  `decisive_sat/REPORT.md` §4.4 and §4.10, cited as [Sin26].
  - Def 2.5 (the conservative model `Decided`) is the Lean definition in `decisive_sat/lean/DecisiveSat/Sat.lean`.
  - Lemma 2.6 and Remark 2.9 are new short pencil arguments; Remark 2.9 is claim `COV_BMATCH`.
- **§3 (`sec3-theorem.tex`).** `../theory/GAUSS_COVER_PROOF.md`:
  - Lemma 3.1 = §1.4;
  - Lemma 3.2 = Lemma D;
  - Lemma 3.3 = Lemma Peel;
  - Thm 3.4 = Theorem 1;
  - Cor 3.6 = Corollary 2.

  Lean names: `lemmaD`, `lemmaPeel`, `theorem1`, `cov_singleton`, `cor2_i`, `cor2_c_bound`, `cor2_ii`,
  `SimpleGraph.IsAcyclic.exists_degree_one`. Remarks 3.7 and 3.8 are pencil-only.
- **§4 (`sec4-lean.tex`).** `decisive_sat/lean/` (`README.md`, `STATUS.md`, `axioms_output.txt`,
  `DecisiveSat/*.lean`), the public copy. The local copy `decisive_sat_lean/` has a stale header in
  `Theorems.lean` and is not quoted. The PR note is `decisive_sat_lean/PR_exists_degree_one.md`; that PR
  is prepared and not submitted.
- **§5 (`sec5-limits.tex`).** `../experiments/paper_b_checks.py`, with output in
  `../experiments/results_paper_b_checks.txt`.
  - §5.5 quotes `../experiments/encoding/out_run.txt`, which was not re-run.
  - §5.6 cites "Lifting is Perturbation", Prop 3.3.
- **§6 (`sec6-open.tex`).** Claims `HYBRID` (conjecture) and `MECH` (empirical), and
  `../theory/GAUSS_COVER_PROOF.md` §8.

**Appendices**
- **App A (`appA-lean.tex`).** An ASCII transliteration of the Lean statements; proofs are omitted.
- **App B (`appB-experiments.tex`).** The exact commands.

## Build

`main.pdf` is a build of these sources: 17 pages, of which 12 are the main text. To rebuild, run
`pdflatex main.tex` three times. TeX Live 2018 lives at `/usr/local/texlive/2018/bin/x86_64-darwin/`,
which is not on PATH. The bibliography is inline in `references.tex`.

See `AUDIT_HANDBACK.md` for the statement-by-statement audit checklist.
