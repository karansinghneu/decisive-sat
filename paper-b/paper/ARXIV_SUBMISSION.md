# arXiv submission sheet, paper B (not submitted)

Post this **before** paper A, then update paper A to cite it.

| Field | Value |
|---|---|
| Title | A Machine-Checked 2-Core Bound on Gaussian-Elimination Backdoors for Perturbed Tseitin Formulas |
| Authors | Karan Singh |
| Primary category | cs.LO (Logic in Computer Science) |
| Cross-lists | cs.CC, cs.DM |
| License | CC BY 4.0 |
| MSC class | 03F20, 68V15, 05C85 |
| ACM class | F.4.1; F.2.2 |

**Comments field:**
`17 pages. Main theorem machine-checked in Lean 4 with Mathlib (no sorry); Lean code at https://github.com/karansinghneu/decisive-sat/tree/main/lean. Extensive use of AI tools is disclosed in Section 1; not yet peer reviewed.`

**Abstract:** paste `ARXIV_ABSTRACT.txt` (1,774 characters; limit 1,920).

## Upload
```
cd paper-b/paper
tar czf paper-b-src.tar.gz main.tex sec*.tex app*.tex references.tex
```
Check arXiv's generated PDF: 17 pages, same numbering.

## After posting
1. Replace the "companion paper" placeholders: paper A should cite paper B's arXiv id, and paper B's
   [Sin26a] entry should point to paper A once it is posted.
2. Add the arXiv link to `paper-b/README.md` and the repository README.
