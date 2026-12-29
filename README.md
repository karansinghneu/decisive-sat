# decisive_sat

Exact small-instance experiments for the question: *how much variable information must be
fixed before a SAT/UNSAT outcome is inevitable?*  The research report is in
[`REPORT.md`](REPORT.md).

A companion Lean 4 / Mathlib development machine-checking the nonlinear-perturbation result of
REPORT §4.10 (Theorem 4.10 and Corollary 4.10, with Lemma D and Lemma Peel; 0 `sorry`s) is in
[`lean/`](lean/) — see [`lean/STATUS.md`](lean/STATUS.md). The paper written about it, *A Machine-Checked
2-Core Bound on Gaussian-Elimination Backdoors for Perturbed Tseitin Formulas* (draft), is in
[`paper-b/`](paper-b/).

Everything else is pure Python (3.11+) with `numpy` and `networkx`; `pytest` for tests.
An interactive, animated guide for first-time readers (no mathematics or computer science background
assumed), written in ASD-STE100 style, is in [`explainer.html`](explainer.html) (a single self-contained
file; open it in any browser).

Note: the experiment commands below write into `results/` and overwrite the committed results.
Run them on a separate clone (or use `--results <dir>` where offered) if you want to compare.

```bash
python3 -m pytest -q tests                                   # correctness cross-checks (~1 min)
python3 -m decisive_sat.experiments all --workers N          # all suites, writes results/ (~1-2 h)
python3 -m decisive_sat.experiments matched --quick          # one suite, small populations
python3 -m decisive_sat.experiments resummarize              # rebuild census summary from census.csv
```

Prior-art suite (graph parameters vs. the Tseitin games; results in
[`results/prior_art/`](results/prior_art/), summarized in REPORT §5.10 and §8.1):

```bash
python3 -m pytest -q tests/test_prior_art.py
python3 -m decisive_sat.prior_art_run table --workers N      # writes results/prior_art/computations.csv (~26 CPU-hours)
python3 -m decisive_sat.prior_art_run table --cubic-only --max-cubic 12 --out small.csv  # quick check (~4 min)
python3 -m decisive_sat.prior_art_run crosscheck             # writes results/prior_art/crosscheck_cnf.csv
python3 -m decisive_sat.prior_art_summary                    # prints the hypothesis checks; redirect > results/prior_art/summary_raw.txt to regenerate
```

| module | contents |
|---|---|
| `cnf.py` | CNF type, DIMACS I/O, exhaustive truth tables/models, renaming |
| `propagation.py` | sound, monotone propagators: none, unit propagation, failed literals, UP + Gaussian elimination, semantic oracle |
| `measures.py` | exact weak/strong backdoors (implicit hitting sets), adaptive decision depth, minimum tree size |
| `semantic.py` | implicants, backbone, independent support, `D(f)`, certificate complexity, sensitivity |
| `features.py` | syntactic, graph, spectral, treewidth and propagation statistics; 1-WL hash |
| `generators.py`, `circuits.py` | instance families (random, planted, Tseitin, PHP, parity, chains, pebbling, circuits, miters, padding, ...) |
| `tseitin_game.py` | graph-level solvers for the Tseitin decision games (exact and strategy bounds) |
| `adversarial.py` | statistic-preserving sign moves and hill climbing |
| `instances.py`, `experiments.py` | instance registry, per-instance analysis, experiment suites |
| `prior_art.py` | exact graph parameters for the prior-art comparison (edge ranking, edge elimination distance to forests, treedepth, exact treewidth/pathwidth, bisection width, ...) and an isomorph-free connected-cubic-graph generator (checked against OEIS A002851) |
| `prior_art_run.py` | driver for the prior-art table (`table`, `crosscheck`, `merge`); writes `results/prior_art/` |
| `prior_art_summary.py` | hypothesis checks over `results/prior_art/computations.csv` |
| `independent/ladders/` | separate code (shares nothing with `decisive_sat/`; needs `pynauty`, not in `requirements.txt`): a second exact `g_forest` solver, brute-force validation, ladder values to k = 34, and machine checks of the proof of Theorem C1; see its [`README.md`](independent/ladders/README.md) |

All reported measures are exact; a search that exceeds its budget is recorded as missing
(`*_timeout`), never estimated.

License: the source code in `decisive_sat/` and `tests/` is MIT ([`LICENSE`](LICENSE)). The written
works (`REPORT.md`, `explainer.html`, the Markdown summaries in `results/`) and the data files in
`results/` (`*.csv`, `*.json`, `*.g6`) are CC BY 4.0 ([`LICENSE-docs`](LICENSE-docs)). Cite: see
[`CITATION.cff`](CITATION.cff). Archived on Zenodo: [doi:10.5281/zenodo.24708367](https://doi.org/10.5281/zenodo.24708367) (release v1.0).
