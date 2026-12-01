# Prior-art check for Theorem 4.4 / S4 / C1 / C3 (Tseitin under unit propagation)

Date: 2026-11-29. Scope: claims (A)–(D) as stated in REPORT.md §4.4, §6 and §8.
Method: web search (general and extended), arXiv, ECCC and publisher pages, and full-text greps of the
PDFs I could download (listed in §6). Small brute-force computations were done in a scratch script, not in
the repo. They are reproduced in §3.

Notation. G is connected, v = |V|, m = |E|, c = m − v + 1.
g_forest and g_edgeless are as defined in REPORT §4.4. χ'_r(G) is the edge-ranking number. td is treedepth.

---

## 0. Verdicts at a glance

| Claim | Verdict |
|---|---|
| (A) sb_UP = c for every χ; wb_UP = dt_UP = c for even χ | **PARTLY KNOWN / IMPLIED.** The upper bound (fix a feedback edge set, then UP finishes) follows directly from published "acyclic XOR systems are UP-complete" theorems: Laitinen–Junttila–Niemelä CP 2012, Thm 1; Gwynne–Kullmann 2013/14, Lemma 7.1 / Thm 4.6. The matching lower bound and the exact equality "= c for every charge" were **NOT FOUND** stated anywhere. |
| (B) dt_UP(odd) = g_forest(G) | **NOT FOUND.** The UP-free analogue dt_none = resolution depth = g_edgeless is GTT 2018/2020, Thm 10. Beyersdorff–Kullmann (arXiv 1310.7627, §9.2, Lemma 9.6) has the same "delete an edge, keep one component" move structure for Kullmann's hardness hd, which is not depth and has no forest stopping rule. |
| (C) 1+⌈log₂c⌉ ≤ g_forest ≤ c; ladders 2log₂k+O(1); conjecture C1 | **NOT FOUND.** No literature value exists for g_forest, because the parameter itself was not found. The ladder formula is not the known edge-ranking or vertex-ranking formula of any related family (see §3). |
| (D) SAT twin needs c, UNSAT twin needs g_forest ≪ c | **NOT FOUND as stated.** Related but different SAT-side hardness results exist: Glinskih–Itsykson on satisfiable Tseitin vs. read-once branching programs, and a 2026 TCS paper on random-branching DPLL on satisfiable Tseitin (not accessed). None compares UP decision depth across the twins. |
| Is g_edgeless a known parameter? | **YES, and this identification appears to be new to the report.** g_edgeless(G) = lec(G) (GTT) = td(L(G)) = χ'_r(G), the edge-ranking number. GTT do not state this. They only state the treewidth and pathwidth line-graph analogues. |
| Is g_forest a known parameter? | **NOT FOUND under any name.** Closest: (i) elimination distance of L(G) to {line graphs of forests}, which agrees up to an additive 1 (exception: triangle components); (ii) matroid deletion-depth dd(M(G)) − 1, which is a lower bound but **different** (bowtie, prisms, friendship graphs); (iii) edge ranking, which is an upper bound but **different** (C_n: 1 vs 1+⌈log₂n⌉). |

---

## 1. Task 1: does g_forest or g_edgeless coincide with a known parameter?

Recursive form (direct from the game definition, since deletions are permanent and moves are counted along
the robber's branch only). For a graph H, with comp(H) the connected components containing at least one
edge:

* g_X(H) = max over components C of g_X(C);
* for connected C, g_X(C) = 0 if C ∈ X, and otherwise g_X(C) = 1 + min_{e∈E(C)} g_X(C − e).

Here X = forests for g_forest and X = edgeless graphs for g_edgeless.

### 1.1 g_edgeless = edge-ranking number = td(L(G)) (identical)

* **Edge ranking** (Iyer–Ratliff–Vijayan 1991; de la Torre–Greenlaw–Schäffer 1995; Lam–Yue 1998).
  A labeling f: E → {1..k} is an edge ranking if every path between two edges with equal label contains
  an edge of larger label. χ'_r(G) is the minimum k. By definition, χ'_r(G) = χ_r(L(G)) = td(L(G)).
* **Treedepth recursion.** td(H) = 1 + min_x td(H − x) for connected H; max over components; td(K1) = 1.
  Equivalently, td is the lazy-cop / visible-robber game (Giannopoulou–Hunter–Thilikos 2012, "LIFO-search").
* **Line-graph translation.** L(G) − w_e = L(G − e), and components of L(G − Q) are exactly the edge
  sets of the components of G − Q (GTT 2018, Proposition 12).
  * A component of G with ≥1 edge ↔ a component of L(G).
  * An edgeless component ↔ nothing (already won).
  * So the recursion for g_edgeless on G is the treedepth recursion on L(G), with base case "single
    vertex of L(G)" = "single edge of G" (one more move empties it).

Line-by-line comparison:

| Feature | g_edgeless | lec(G) of GTT (Def. 5, Thm 10) | td(L(G)) = χ'_r(G) |
|---|---|---|---|
| Robber choice on splits | yes | yes (robber moves freely in cop-free component) | yes |
| Deletions permanent | yes | yes ("lazy cops") | yes |
| Count | moves on robber's branch | cops placed | depth |
| Win condition | robber's component has no edges | robber's vertex fully surrounded, i.e. her component has no free edges | all vertices of L-component deleted |

So the three are identical. In particular, GTT's Theorem 10, D(T(G,χ)⊢) = lec(G), says:

> **resolution depth of Tseitin = edge-ranking number of G = treedepth of L(G).**

GTT prove ec(G) = tw(L(G)) + 1 (Cor. 16) and iec(G) = pw(L(G)) + 1 (Cor. 20). They never mention tree-depth or
ranking: a full-text grep for "tree-depth", "treedepth", "rank" and "elimination" found nothing.

So the depth/treedepth leg of the triangle {width↔tw(L), space↔pw(L), depth↔td(L)} is not written down
there. I found no other source stating "Tseitin resolution depth = edge ranking". It is a one-line
observation, but citable as such.

Brute-force check (§3): χ'_r(C_n) = 1 + ⌈log₂ n⌉ and χ'_r(K4) = 5 = td(octahedron) both agree with
g_edgeless.

### 1.2 g_forest vs. elimination distance of L(G) to line graphs of forests (identical up to +1)

* **Bulian–Dawar elimination distance.** ed_C(H) = 0 if H ∈ C; max over components if H is
  disconnected; otherwise 1 + min_x ed_C(H − x).
* Take C = {L(F) : F a forest} = claw-free block graphs (Harary 1963).
* Then g_forest(G) is the same recursion on L(G), except for the base test. g_forest tests "component of G is
  a tree", while ed_C tests "L(component) ∈ C".
* By Whitney's line-graph isomorphism theorem, these tests disagree only on a triangle component, since
  L(K3) = K3 = L(K1,3).

Hence:

> ed_C(L(G)) ≤ g_forest(G) ≤ ed_C(L(G)) + 1.

The two are not identical: g_forest(C3) = 1 but ed_C(L(C3)) = ed_C(K3) = 0.

Line by line, the robber choice, permanence and per-branch counting all match. Only the win condition
differs, and only on triangles.

I found no paper that studies elimination distance to claw-free block graphs, or to line graphs of forests.
Elimination distance has been studied to: bounded degree (Bulian–Dawar 2016), minor-closed classes
(Bulian–Dawar 2017), planar graphs, forests by vertex deletion (Dekker–Jansen 2022), and general hereditary
classes (Jansen–de Kroon–Włodarczyk STOC'21; Agrawal et al. SODA'22).

### 1.3 g_forest vs. vertex elimination distance to forests (different)

ed_forest(G) uses vertex deletion. Example: the friendship graph F_n (n triangles sharing one vertex) has
ed_forest = 1 but g_forest = n = c (brute force, n ≤ 4).

### 1.4 g_forest vs. matroid deletion-depth of M(G) (different; dd − 1 is a lower bound)

* **Definition** (DeVos–Kwon–Oum, arXiv 1903.11988, §5.2). dd(M) = 0 if E(M) = ∅. If M is disconnected,
  dd(M) is the max over its components. If M is connected, dd(M) = 1 + min_e dd(M \ e).
* For a graphic matroid, matroid components are the **blocks** (2-connected pieces, with bridges as
  singletons), not the connected components. A forest has dd = 1, and DKO note dd(M(C_n)) = 2.
* So dd(M(G)) − 1 is the game in which the robber may retreat into a single block. That gives her more
  choices but a weaker requirement, so dd(M(G)) − 1 ≤ g_forest(G).
* The difference matters for Tseitin: UP pushes charge across cut vertices, so a cycle in another block
  of the same component still blocks refutation.

Counterexamples (brute force):

| Graph | g_forest | dd − 1 |
|---|---|---|
| bowtie (2 triangles sharing a vertex) | 2 | 1 |
| friendship F_n | n | 1 |
| prism, 4 rungs | 5 | 4 |
| prism, 5 rungs | 6 | 5 |
| prism, 6 rungs | 6 | 5 |

So these are different parameters, even on 2-connected graphs.

### 1.5 g_forest vs. edge ranking (different; edge ranking is an upper bound)

* g_forest ≤ g_edgeless = χ'_r always.
* χ'_r ≤ g_forest + max over subtrees T ⊆ G of χ'_r(T).
* The gap is unbounded:

| Graph | g_forest | χ'_r |
|---|---|---|
| C_n | 1 | 1 + ⌈log₂ n⌉ |
| star K_{1,n} | 0 | n |
| K4 | 3 | 5 |
| K_{3,3} | 4 | 7 |

* **Structural distinction.** g_forest is invariant under removing pendant trees and under subdividing
  edges. Deleting any edge of a degree-2 thread is equivalent to deleting the whole thread. So g_forest
  depends only on the reduced multigraph (the 2-core with degree-2 vertices suppressed), which has
  ≤ 2(c − 1) vertices and ≤ 3(c − 1) edges for c ≥ 2. Edge ranking depends on lengths. The brute-force
  check "theta vs. subdivided theta" gives g_forest = 2 for both.

### 1.6 Other candidates checked (different)

* **Cycle rank (Eggan)** is vertex deletion on digraphs; for symmetric digraphs it equals td − 1.
* **Bridge-depth** (Bougeret–Jansen–Sau, ICALP 2020 / SIDMA 2022) is vertex deletion with bridges
  contracted, and forests have bd = 1.
* **GTT ec/iec**: cops can be removed, so these are width and space, not depth.
* **Kullmann hardness game for Tseitin** (Beyersdorff–Kullmann arXiv 1310.7627 v2, §9.2, Lemma 9.6). Its
  atomic move is "choose e, keep one component of G − e", which is exactly our move. But the score is
  Prover–Delayer (Horton–Strahler / tree-like clause space), not depth, and the game ends at the one-point
  graph, not at a tree. This version of the report contains "XXX" placeholders; it is a draft.
* **"edge-treedepth" and "edge elimination tree"**: no source found defining an edge-deletion
  depth-to-forest parameter.

**Best candidate equivalence:** g_forest(G) = ed_{L(forests)}(L(G)), up to +1 caused by triangle
components. No literature value of this parameter was found.

---

## 2. Task 2: claims (A), (B), (C), (D) in the literature

### (A) The static picture

* **Upper bound: known in substance.**
  * Laitinen, Junttila, Niemelä, *Classifying and Propagating Parity Constraints*, CP 2012
    (arXiv 1406.4698), **Theorem 1**: if the variable/constraint incidence graph of an XOR system is a
    forest ("tree-like"), it is UP-deducible. That means UP derives ⊥ when the system is unsatisfiable and
    derives every implied literal otherwise, under any additional literals.
  * Gwynne & Kullmann, *On SAT representations of XOR constraints* (LATA 2014, arXiv 1309.3060),
    **Thm 4.6 + Lemma 7.1**: X0(F) (the direct encoding) is propagation-complete (PC) if F is acyclic.
  * For T(G,χ), the incidence graph is the subdivision of G. After fixing Q, it is the subdivision of
    G − Q. So any feedback edge set (size c) is a strong UP-backdoor, which gives sb_UP ≤ c.
* **Lower bound and exact equality: not found.** No paper found states sb_UP(T(G,χ)) = c for every χ.
  Likewise, wb_UP = dt_UP = c for even χ, and the "adversary realizes any parity vector" argument, are not
  stated. Gwynne–Kullmann note only that the input variables of a circuit form a weak UP-backdoor of
  Tseitin-translated circuits (arXiv 1406.7398, around l.377–391).

### (B) Odd charge: dt_UP = g_forest

* **Not found.**
* The no-propagation version is GTT Thm 10 (depth = lec), already in the report.
* UP-at-leaves decision depth is a "backdoor-tree depth" for the non-hereditary "base" UP. Szeider 2005
  treats UP-backdoor size and Samer–Szeider 2008 treat backdoor trees for hereditary classes; neither
  treats UP depth on Tseitin.
* Mählmann–Siebertz–Vigny 2021 and Dreier–Ordyniak–Szeider (backdoor depth) also split on components, as
  g_forest does, but use base classes such as Horn and 2CNF, not UP.
* Prover–Delayer games give size lower bounds for tree-like resolution (Pudlák–Impagliazzo 2000;
  Beyersdorff–Galesi–Lauria 2010, IPL 110). I found no Tseitin-specific UP-depth statement.

### (C) Bounds and ladder values

* **Not found.**
* For comparison, the vertex rank number of the open ladder P2 × Pn is known (Novotny–Ortiz–Narayan, IPL
  109 (2009) 193–198, quoted second-hand; see §7): ⌊log₂(n+1)⌋ + ⌊log₂(2(n+1)/3)⌋ + 1, which is also 2log₂n + O(1).
* Ortiz–Zemke–King–Narayan–Horňák (Involve 3(2) 2010) determine rank numbers of prisms. I could not
  access the formula.
* These are different parameters. Numerically, C1 for k = 1..32 versus the P2×Pk vertex rank gives
  2,3,4,5,6,6,7,7,8,8,… versus 2,3,4,4,5,5,6,6,6,6,…, so they are not equal.
* No edge-ranking formula for ladders or prisms was found. The edge ranking of a prism exceeds g_forest:
  (7, 9, 9) versus (5, 6, 6) for k = 4, 5, 6.

### (D) SAT/UNSAT twin asymmetry

* **Not found as stated.**
* Related results showing satisfiable Tseitin formulas are hard for other models:
  * Glinskih–Itsykson, MFCS 2017, and ToCS 2021 *On Tseitin formulas, read-once branching programs and
    treewidth*: 1-NBP size 2^{Ω(tw^δ)}.
  * ECCC TR19-178 (Itsykson, Riazanov, Sagunov, Smirnov), which improves this to 2^{Ω(tw)}.
  * *Separation between WalkSAT and DPLL*, Theoretical Computer Science 2026, doi S030439752600486X:
    random-branching DPLL with UP needs 2^{Ω(n)} on some satisfiable Tseitin family. **Not accessed (HTTP
    403); the content is known only from a search snippet.**
* These concern size, or OBDD/1-NBP representations. None compares UP decision depth, and none states
  c versus g_forest.

### Recent Tseitin literature, for completeness

* Itsykson–Smirnov, *Resolution is automatable on Tseitin formulas*, ECCC TR26-332 (Nov 2026). It covers
  size and treewidth only; no depth, UP or ranking.
* Itsykson et al., SAT 2022, *Tight bounds for Tseitin formulas*.
* Galesi–Itsykson–Riazanov–Sofronova, MFCS 2019.

None of these mentions UP depth or edge ranking.

---

## 3. Worked examples (brute force over the recursions in §1)

| G | c | g_forest | g_edgeless = χ'_r = td(L(G)) | dd(M(G)) − 1 |
|---|---|---|---|---|
| C3 | 1 | 1 | 3 | 1 |
| C5 | 1 | 1 | 4 | 1 |
| C8 | 1 | 1 | 4 | 1 |
| K4 | 3 | 3 | 5 | 3 |
| bowtie | 2 | 2 | 5 | 1 |
| star K1,5 | 0 | 0 | 5 | 0 |
| path, 8 vertices | 0 | 0 | 3 | 0 |
| theta (3 paths of length 2) | 2 | 2 | 5 | 2 |
| theta, subdivided | 2 | 2 | 5 | 2 |
| prism, 4 rungs | 5 | 5 | 7 | 4 |
| prism, 5 rungs | 6 | 6 | 9 | 5 |
| prism, 6 rungs | 7 | 6 | 9 | 5 |
| K3,3 | 4 | 4 | 7 | 4 |
| friendship F_n (n ≤ 4) | n | n | — | 1 |

* The prism values match C1 (min(k+1, 2+s(k)) = 5, 6, 6).
* χ'_r(C_n) = 1 + ⌈log₂ n⌉ agrees with the standard edge-ranking value for cycles.

**Side observations relevant to the report's own conjectures:**

* **C3 needs its bounded-degree hypothesis.** The friendship graph F_n has tw = 2 but g_forest = c = n. So
  "g_forest/c → 0 iff tw = o(c)" fails without bounded degree.
* **§9 step 2 needs bounded degree.** The proposed check "g_edgeless − g_forest ≤ ⌈log₂v⌉ + O(1)" fails for
  unbounded degree: stars give g_forest = 0 but g_edgeless = n. Edge ranking of trees is unbounded in Δ.

---

## 4. Task 3: complexity

* **Edge ranking** (= g_edgeless = Tseitin resolution depth):
  * NP-hard on general graphs: Lam & Yue, *Edge ranking of graphs is hard*, Discrete Appl. Math. 85
    (1998) 71–86, doi 10.1016/S0166-218X(98)00029-8. Only the title and citations were seen; full text
    was not accessed.
  * Polynomial on trees: de la Torre, Greenlaw, Schäffer, Algorithmica 13 (1995) 592–618, O(n³ log n).
  * Linear on trees: Lam & Yue, *Optimal edge ranking of trees in linear time*, Algorithmica 30 (2001)
    12–33 (SODA'98).
  * Equivalent to optimal tree search with edge queries: Mozes–Onak–Weimann SODA 2008; Onak–Parys FOCS
    2006.
  * Being td(L(G)), it is FPT in its own value via treedepth algorithms (e.g. Reidl et al. ICALP 2014),
    and it is polynomial when td(L(G)) is O(log n)-bounded only in that sense.
  * As a corollary, deciding "Tseitin resolution depth ≤ k" is NP-hard. This follows from Lam–Yue
    together with GTT Thm 10. I did not find it stated.
* **g_forest:** no complexity result found. What transfers, and what I can derive:
  * **FPT.** By the kernel observation (§1.5), g_forest depends only on a multigraph with O(c) edges. So
    g_forest is computable in 2^{O(c)}·poly time. Since c ≤ 2^{g_forest − 1}, it is FPT in g_forest
    itself, with a doubly exponential dependence. This is my derivation, not literature.
  * **Elimination distance machinery.** Agrawal et al. (SODA 2022, arXiv 2104.09950) and
    Jansen–de Kroon–Włodarczyk (STOC 2021) show that elimination distance to a hereditary class C is FPT
    whenever C-deletion is FPT. Applied to L(G) with C = claw-free block graphs, this would give an FPT
    +1-approximation. I did not verify the hypotheses for this class.
  * **NP-hardness** of g_forest does **not** follow from Lam–Yue. Their reduction targets edge rankings,
    whose base case is "edgeless", and g_forest ignores tree parts entirely. Status: open as far as I
    found.
  * **Polynomial cases.** g_forest is polynomial when c = O(log n). Trees are trivial (0). Unicyclic
    graphs give 1.
  * g_forest is monotone under subgraphs and invariant under subdivision, so it is monotone under
    topological minors. That suggests finite-obstruction questions, but I have not checked them.

---

## 5. Novelty bottom line

* (A) upper bound: folklore and published (LJN 2012 Thm 1; GK Lemma 7.1). Exact equality and the even-χ
  statements: not found.
* (B), (C), (D): not found.
* g_edgeless ≡ edge ranking ≡ td(L(G)), so Tseitin resolution depth = edge-ranking number. This follows
  immediately from GTT, but GTT do not state it. The report should cite it this way, together with the
  NP-hardness corollary.
* g_forest is best described as elimination distance of L(G) to line graphs of forests, up to +1. It is
  strictly between dd(M(G)) − 1 and χ'_r(G), and it differs from each.

This is a negative search result. See §6 for coverage and what I could not access.

---

## 6. Searches performed and access notes

**Full text read** (PDF downloaded and text extracted):
* GTT ECCC TR18-170
* Gwynne–Kullmann arXiv 1309.3060 and 1406.7398
* Laitinen–Junttila–Niemelä arXiv 1406.4698 and 1207.0988
* Beyersdorff–Kullmann arXiv 1310.7627
* DeVos–Kwon–Oum arXiv 1903.11988

**Abstract or snippet only:**
* Lam–Yue 1998 and 2001
* de la Torre et al. 1995
* Novotny–Ortiz–Narayan 2009
* Ortiz et al. 2010 (prism formula not seen)
* Glinskih–Itsykson
* ECCC TR19-178
* ECCC TR26-332
* Bougeret–Jansen–Sau
* Dekker–Jansen
* Agrawal et al.
* Jansen–de Kroon–Włodarczyk
* Mozes–Onak–Weimann
* TCS 2026 WalkSAT/DPLL (403)

**Queries, all with no hit for g_forest or claims (B)–(D):**
* GTT cops-robber Tseitin depth
* "Tseitin" + "edge ranking"
* tree-like resolution depth Tseitin + edge ranking / line graph / treedepth
* "Tseitin" "feedback edge set" unit propagation backdoor
* "Tseitin" "cyclomatic number" decision tree/backdoor/UP
* Tseitin DPLL UP decisions ladder
* edge ranking cycles/complete/ladder/prism/grid
* "edge-treedepth"
* edge-deletion elimination distance to forest / "feedback edge" depth
* "searcher deletes edges robber chooses component acyclic"
* bridge-depth
* matroid deletion depth
* Kullmann hardness Tseitin
* Prover–Delayer Tseitin
* Glinskih–Itsykson satisfiable Tseitin

Search tooling was general web search, not Google Scholar or DBLP full-text. Citation-graph coverage, in
particular papers citing GTT, is incomplete.

## 7. Citations

- N. Galesi, N. Talebanfard, J. Torán. *Cops-Robber games and the resolution of Tseitin formulas.* ECCC TR18-170; SAT 2018; ACM ToCT 2020. https://eccc.weizmann.ac.il/report/2018/170 (Def. 4, Def. 5, Thm 10, Prop. 12, Cor. 16, Cor. 20)
- T. Laitinen, T. Junttila, I. Niemelä. *Classifying and Propagating Parity Constraints.* CP 2012. https://arxiv.org/abs/1406.4698 (Thm 1)
- M. Gwynne, O. Kullmann. *On SAT representations of XOR constraints.* LATA 2014. https://arxiv.org/abs/1309.3060 (Thm 4.6, Lemma 7.1, Ex. 7.2–7.3)
- M. Gwynne, O. Kullmann. *A framework for good SAT translations, with applications to CNF representations of XOR constraints.* https://arxiv.org/abs/1406.7398
- O. Beyersdorff, O. Kullmann. *Hardness measures and resolution lower bounds* (report), arXiv 1310.7627 v2, §9.2, Lemmas 9.6–9.7; *Unified characterisations of resolution hardness measures*, SAT 2014. https://arxiv.org/abs/1310.7627
- M. DeVos, O. Kwon, S. Oum. *Branch-depth: Generalizing tree-depth of graphs.* European J. Combin. 2020. https://arxiv.org/abs/1903.11988 (§5.2)
- T. W. Lam, F. L. Yue. *Edge ranking of graphs is hard.* Discrete Appl. Math. 85 (1998) 71–86. https://doi.org/10.1016/S0166-218X(98)00029-8 (not accessed)
- T. W. Lam, F. L. Yue. *Optimal edge ranking of trees in linear time.* Algorithmica 30 (2001) 12–33. https://doi.org/10.1007/s004530010076
- P. de la Torre, R. Greenlaw, A. Schäffer. *Optimal edge ranking of trees in polynomial time.* Algorithmica 13 (1995) 592–618. https://doi.org/10.1007/BF01189071
- S. Mozes, K. Onak, O. Weimann. *Finding an optimal tree searching strategy in linear time.* SODA 2008. https://www.cs.haifa.ac.il/~oren/Publications/BST.pdf
- A. Giannopoulou, P. Hunter, D. Thilikos. *LIFO-search: a min–max theorem and a searching game for cycle-rank and tree-depth.* Discrete Appl. Math. 160 (2012).
- S. Novotny, J. Ortiz, D. Narayan. IPL 109 (2009) 193–198 (title as printed in the citing paper: "Minimal k-rankings and the rank number of P2 n"). The ladder formula is quoted second-hand from Richter–Leven–Tran–Ek–Jacob–Narayan (DMGT; https://www.dmgt.uz.zgora.pl/publish/article.php?doi=1739), which also credits Chang, Kuo and Lin. Not verified in the original.
- J. Ortiz, A. Zemke, H. King, D. Narayan, M. Horňák. *Minimal k-rankings for prism graphs.* Involve 3(2) (2010) 183–190. https://msp.org/involve/2010/3-2/p04.xhtml (formula not accessed)
- M. Bougeret, B. Jansen, I. Sau. *Bridge-depth characterizes which minor-closed structural parameterizations of vertex cover admit a polynomial kernel.* ICALP 2020; SIDMA 2022. https://arxiv.org/abs/2004.12865
- J. Bulian, A. Dawar. *Graph isomorphism parameterized by elimination distance to bounded degree*, Algorithmica 2016; *Fixed-parameter tractable distances to sparse graph classes*, Algorithmica 2017.
- B. Jansen, J. de Kroon, M. Włodarczyk. *Vertex deletion parameterized by elimination distance and even less.* STOC 2021. https://arxiv.org/abs/2103.09715
- A. Agrawal et al. *Deleting, eliminating and decomposing to hereditary classes are all FPT-equivalent.* SODA 2022. https://arxiv.org/abs/2104.09950
- J. Dekker, B. Jansen. *Kernelization for feedback vertex set via elimination distance to a forest.* https://arxiv.org/abs/2206.04387
- L. Glinskih, D. Itsykson. *Satisfiable Tseitin formulas are hard for nondeterministic read-once branching programs*, MFCS 2017; *On Tseitin formulas, read-once branching programs and treewidth*, ToCS 2021. https://eccc.weizmann.ac.il/report/2019/020/
- D. Itsykson, A. Riazanov, D. Sagunov, P. Smirnov. *Almost tight lower bounds on regular resolution refutations of Tseitin formulas for all constant-degree graphs.* ECCC TR19-178.
- D. Itsykson, P. Smirnov. *Resolution is automatable on Tseitin formulas.* ECCC TR26-332 (2026). https://eccc.weizmann.ac.il/report/2026/332/
- *Separation between WalkSAT and DPLL.* Theoretical Computer Science (2026). https://www.sciencedirect.com/science/article/abs/pii/S030439752600486X (not accessed; authors unverified)
- F. Harary. *A characterization of block-graphs.* Canad. Math. Bull. 6 (1963). H. Whitney, *Congruent graphs and the connectivity of graphs*, Amer. J. Math. 54 (1932).
