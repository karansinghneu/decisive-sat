# Copilot instructions — decisive_sat

This is a mathematics research repository (decisive information for SAT / Tseitin formulas and the
proof complexity of resolution-over-parities). It is **not** a software product.

**Before doing anything, read [`../AGENTS.md`](../AGENTS.md) and [`../HANDOFF.md`](../HANDOFF.md)** (repo
root). `HANDOFF.md` has the current status, a map of all working directories, and the exact open problem
where work stopped.

All research follows the **falsification-first** protocol in the sibling directory `../falsify-first/`
(see its `AGENTS.md`). Core rules:
- Label every claim `proved | cited | empirical | conjecture | refuted | incomplete`; never call
  computation a proof or a conjecture a theorem. Run `ffi check` (`../falsify-first/bin/ffi`).
- The tree-like Res(⊕) lower bound is cited (CMSS, ITCS 2023), not original to this work.
- Use `/usr/bin/env python3` (3.13). Do not push/publish/open PRs without the author's explicit approval.
- Lean build: `cd lean && lake exe cache get && lake build` (expect 0 sorries).
