# Round 46 source digest: pseudo-similar vertices, pairs, edges; invariant rings

Librarian digest, 2026-12-23. **Nothing here is checked.** Scope: the round-45 localisation of
D-noH1 (members are non-regular, and their 2-card coincidences G − {x,y} ≅ G − {u,v} are not
induced by automorphisms; `notes/rounds/45.md`). This note extends `r35_repeated_card_sources.md`
(Line A), `card_maps_beyond_counts.md` §1.2, `options_combinatorial.md` O2,
`options_algebraic.md` O7, `algebraic_methods.md` A13–A14 and `groups_and_harmonic.md` S4/S12.
It does not repeat them.

Reading levels: **full** (whole text read), **part**, **abstract**, **secondary** (another
paper's account), **UNVERIFIED** (no source text read). "[derived]" marks my own reading.

New primary texts obtained this round (all from J. Lauri's university page,
`staff.um.edu.mt/jlau/research/`):
- **L93**: J. Lauri, *Vertex-deleted and edge-deleted subgraphs*, in R. Ellul-Micallef and
  S. Fiorini (eds.), *Collected Papers* (University of Malta quatercentenary, 1592–1992), Malta
  1992/93, pp. 495–524. **Full** (`UoM400.pdf`). This settles the venue flagged UNVERIFIED in
  `novelty_open_core_lemmas.md` row 5b.
- **L97**: J. Lauri, *Pseudosimilarity in graphs – a survey*, Ars Combin. 46 (1997) 77–95.
  **Full** (`SURV_ARS.ps`; the ps→text conversion drops some ligatures, but the statements are
  legible).
- **L03**: J. Lauri, *Constructing graphs with several pseudosimilar vertices or edges*,
  Discrete Math. 267 (2003) 197–211, doi:10.1016/S0012-365X(02)00615-5. **Full** for the
  preprint version (`gaeta.ps`, Combinatorics 2000, Gaeta). The journal text was not compared.
- **PT01**: M. Pouzet, N. M. Thiéry, *Invariants algébriques de graphes et reconstruction*,
  C. R. Acad. Sci. Paris Sér. I 333(9) (2001) 821–826, arXiv:0812.3079. **Full**.

Metadata verified via Crossref: Godsil and Kocay, JCTB 32(2) (1982) 146–155,
doi:10.1016/0095-8956(82)90030-2. The paper text was not reachable (403).

Not reachable (Cloudflare or 403): Godsil–Kocay 1982 text; Kimble–Schwenk–Stockmeyer 1981
(also the DTIC report ADA085746); Kocay 1988 (JCTB 44); Shuva 2015 (MUN thesis); Lauri–Scapellato
ch. 5 text beyond the CUP summary page.

---

## Q1. Structure theorems for pseudo-similar vertices, edges, pairs and k-sets

Definitions (L93 §6, L97 §2): u, v are **similar** if some automorphism maps u to v. They are
**removal-similar** if G − u ≅ G − v, and **pseudo-similar** if removal-similar but not similar.
Sets A, B are **interchange similar** if some automorphism α has α(A) = B and α(B) = A.

### 1.1 Lauri's dichotomy (L93 Thm 6.1 = L97 Thm 1). Full.
- **Statement.** Let u, v be pseudosimilar in G, and A = N(u) ∩ V(G − u − v),
  B = N(v) ∩ V(G − u − v). Then either A and B are similar but not interchange similar in
  G − u − v, or G − v contains a vertex pseudosimilar to u.
- **Proof idea (the paper's, 10 lines).** Take α : G − v → G − u.
  - If α(u) = v, then α restricted to G − u − v maps A onto B. Interchange similarity would make
    u and v similar.
  - Otherwise put w = α⁻¹(v) ≠ u. Then (G − v) − w ≅ (G − u) − v = (G − v) − u, so u and w are
    removal-similar in G − v.
  - If β ∈ Aut(G − v) had β(u) = w, then α∘β : G − v → G − u sends u to v: back to the first case.
- **Corollaries in the source.** Prins 1957 (similar vertices of a tree are interchange similar)
  plus induction gives Harary–Palmer 1966: removal-similar endvertices of a tree are similar.
  Kirkpatrick–Klawe–Corneil gives the same for end-cutvertices.
- **Bearing [derived].** The first branch is exactly the r36 "chirality" configuration
  (J = G − x − y, Aut(J) maps A to C, but no element interchanges them). The second branch is
  the r37 Claim 9 "pseudo-hole pair". So L93 Thm 6.1 is the classical source of the split used in
  r35 Claim 7 / r37 Theorem R, for the repeated-card part of D-noH1.
- **Lean: easy.** Use `restrictIso` from checked `pure_degree_class`, plus the swap-extension
  pattern of r45 `ext_pointed`. A statement-only encoding `LauriDichotomy` elaborates (see
  §5).

### 1.2 Godsil–Kocay: every pseudo-similar pair is a truncated cyclic symmetry
- **Statement** (L97 Thm 3 and L03 Thm 1; their wording; the JCTB text itself was not read).
  Let u, v be pseudosimilar in G. Then G is an induced subgraph of some graph H with an
  automorphism α such that:
  - α(G − v) = G − u and αᵗ(u) = v;
  - V(H) − V(G) = {x₁, …, x_r}, where x_i = α^{t+i}(u) and α(x_r) = u.
  - In the finite case H is finite (L97 §7 before Problem 6).
- **Converse (Herndon–Ellzey 1975).** Take H and α with αᵗ(u) = v and α^r(u) ≠ v for 1 ≤ r < t.
  Then u and v are removal-similar in H − {α(u), …, α^{t−1}(u)}. Source: Herndon and Ellzey,
  Tetrahedron 31 (1975) 99–107, via L97 ref. [20]; **secondary**.
- **Answer to "is every pseudo-similar pair produced by a known construction?"**
  - **Yes for one vertex pair**, up to the finite completion above: GK 1982, as L97 and L03
    state it. Also |V′| ≥ 6 (Kocay 1984b p. 185, already in `r35_repeated_card_sources.md` A1).
  - **Infinite H only, for k ≥ 3 mutually pseudosimilar vertices**: Kocay 1984b Thm 3.3
    (= L97 Thm 7). The finite version is open: L97 Problem 6, Kocay's Problems 3.4–3.5.
  - Godsil and Kocay, *Graphs with three mutually pseudosimilar vertices*, JCTB 35 (1983)
    240–246, treat k = 3 when the set carries no edges, using a Todd–Coxeter coset enumeration.
    **Secondary** (L97 §5).
  - L97 §5 records that in all known examples a mutually pseudosimilar set induces a complete or
    an empty graph (L97 Problem 7: is this forced?).
- **Q4.** Holds for digraphs ("Theorem 3 … carry over to digraphs", L97 §6). The proof is a
  partial-permutation orbit argument for any relational structure **[derived]**. It is not
  graph-specific.
- **Lean: hard.** Building H on `Fin (n + r)` with an automorphism needs the cyclic extension
  and a consistency check on adjacency. Not recommended; see §5 for the cheap consequence.

### 1.3 Every vertex can have a pseudo-similar mate (KSS 1981; L97 Thm 6 = L03 Thm 3). Full in L97.
- **Statement.** There exist graphs, with trivial automorphism group, in which every vertex has a
  pseudosimilar mate.
- **Proof.** Let Γ be a group of odd order with a GRR H; Imrich 1978 gives one for all but one
  group of order 27 (L97 Thm 4). Let G = H − r and α ∈ Aut(H) with α(r) = v. Then α⁻¹ maps
  {v, r} onto {r, α⁻¹r}. So G − v ≅ G − α⁻¹r, and Aut(G) = 1.
- **Bearing.** This is the mechanism of the round-44 near-miss "GRR of Z7⋊Z3 minus a vertex".
- **[derived]** In G = H − r the 2-card coincidences come from the regular action. For a, b ∈ G,
  G − {a, b} = H − {r, a, b}, and every γ ∈ Aut(H) with γ{r, a, b} ∋ r gives a 2-card
  coincidence. None of them is induced by Aut(G) = 1. This is the asymmetric-leaf picture of
  round 45 (`leaf_induced2_moved`), realised by a vertex-transitive parent H.
- L03 Question 1 (open as of 2003): if every vertex of G has a pseudosimilar mate, can G
  always be extended to a vertex-transitive graph by adding one vertex?
- **Q4.** Tournament analogue: Stockmeyer's tournaments (L97 §6). Not graph-specific.

### 1.4 Pseudo-similar edges
- **Definition.** e, f are pseudo-similar if G − e ≅ G − f (edge deletion) but no automorphism
  maps e to f (L97 §6).
- **Kimble 1981.** Graphs in which the proportion of edges with a pseudosimilar mate tends to 1
  (*Existence of graphs where almost every edge is pseudosimilar*, Proc. 4th Int. Conf. Graph
  Theory, Kalamazoo, Wiley 1981, 431–436). **Secondary** (L97 [24]).
  - L93 §7 gives a simpler construction: two directed n-cycles C₁, C₂, completely joined, with
    arcs replaced by gadgets and one cross edge deleted. Then Aut = 1, n² − 1 of the n² + 9n − 1
    edges have pseudosimilar mates. Full.
- **Lauri and Scapellato.** Every edge has a pseudosimilar mate in a family of Alspach–Xu Cayley
  graphs H_{3p}, whose automorphism group acts regularly on edges but not transitively on
  vertices (L03 Thm 4, Thm 5).
  - This answers L97 Problem 4 (note added in proof). The JCMCC 32 (2000) 149–160 paper is
    `jcmcc.ps` on the same page; I did not read it beyond its title.
  - The proof is the KSS construction on L(H), which is a GRR (L03 §3–4).
- **Andersen, Ding, Sabidussi and Vestergaard**, *Edge orbits and edge-deleted subgraphs*,
  Graphs Combin. 8 (1992) 31–44. **Secondary**, via L97 §6.
  - A graph with pseudosimilar edges has at least four edge orbits. Equivalently, exactly two
    edge-card classes rule out pseudosimilar edges.
  - The count can fall short of the orbit count for k ≥ 6 orbits; k = 4, 5 were open in 1997.
  - L97 Problem 8 asks the **vertex** analogue: for which k can a graph with exactly k vertex-card
    classes have pseudosimilar vertices?
- **Bearing.** Edge-pseudosimilarity is G − e (edge deletion), not G − {x, y} (2-vertex
  deletion). No source I read transfers between the two.

### 1.5 Pairs and k-sets of vertices: the gap
- **Not found.** I found no paper that studies "G − S ≅ G − T with S, T not Aut-equivalent" for
  |S| = |T| = 2 as its object. The nearest items:
  - A. J. Schwenk, *Removal-cospectral sets of vertices in a graph*, Congr. Numer. 24 (1979)
    849–860. Title via L97 [49]; cospectral, not isomorphic. Content **UNVERIFIED**.
  - Corneil–Kirkpatrick–Klawe, *Generalized notions of pseudo-similarity in graphs*, Congr.
    Numer. 28 (1980) 293–308. Title via L97 [7]. "k-pseudo-similarity" there deletes balls
    around u (KKC TR 81-3 §1, read in r35). It is not about vertex pairs. **UNVERIFIED** beyond
    that.
  - Shuva's 2015 MUN thesis (§2.3) speaks of "pseudo-similar couples". Definition
    **UNVERIFIED**.
- **What transfers [derived, Lean-compiled one-graph form].** The Kocay orbit argument works
  verbatim for a card map α : G − P → G − Q between complements of 2-sets.
  - α⁻¹ is a partial injection V∖Q → V∖P. When P ∩ Q = ∅, V splits into two open α⁻¹-paths,
    from the two points of P to the two points of Q, and a closed part C.
  - α restricted to C is an automorphism of G[C] (cf. Kocay 1984b, below Thm 3.1, for vertices).
  - If G[P] ≇ G[Q] (one edge, one non-edge: the leaf's "impure" coincidence), the two paths
    have **different lengths**. Equal lengths ℓ would make α^{−ℓ} carry P onto Q inside the
    domains, so G[P] ≅ G[Q].
  - Consequence (`PairDescent`, §5): deleting P, α⁻¹P, α⁻²P, … in turn ends, after some k ≥ 0
    steps, at an overlapping pair. Writing D for the union of the deleted pairs, there are a, b, c
    with {a, c} = Q, G.Adj a b and G − (D ∪ {a,b}) ≅ G − (D ∪ {a,c}). In other words, b and c
    are removal-similar in G − D − a and are told apart by their adjacency to a.
  - This is the pair analogue of L93 Thm 6.1, whose first branch is impossible when the pairs
    carry different adjacency.

### 1.6 Other relatives (L97 §6). Secondary unless stated.
- **Ellingham 1991** (JGT 15, 563–572): a Godsil–Kocay analogue for vertex-switching
  pseudosimilarity (G^u ≅ G^v, u ≁ v).
- **Thomassen 1987** (JCTB 43, 116–119): a locally finite infinite graph without isolated
  vertices is vertex-transitive iff all its vertex-deleted subgraphs are isomorphic.
- **Finite fact (L93 §7, full).** A regular graph has no pseudosimilar vertices: a card map
  G − u → G − v must send N(u) to the degree-drop set N(v), so it extends. Kocay 1984a Lemma 1.5
  is the near-regular form (`r35_repeated_card_sources.md` B1).
- **Large mutually pseudosimilar sets.**
  - Krishnamoorthy–Parthasarathy 1976; KSS: O(k²) vertices.
  - Lauri–Marino 1991 and Lauri 1992a: k = 4ᵗ endvertices on O(k^{3/2}) vertices, via AGL(1, 8)
    acting on a 4-set R with trivial setwise stabiliser (L93 §7, full).
  - These address extremal questions only. No bearing on the leaf.

---

## Q2. Pseudo-similarity and reconstruction

1. **Lauri's reformulation by complementary vertices** (L93 §8, Conjecture 8.1; full).
   - **Setup.** Let H ≇ G be a reconstruction of G and u ∈ V(G). Write H ≅ (G − u) + v and let
     K = G + v, so that K − u ≅ H and K − v = G.
   - **Definition.** u, v are **complementary** in K if, for every x ∈ V(K) − {u, v}, there is
     x′ ∈ V(K) − {u, v} with K − u − x ≅ K − v − x′.
   - **Statement.** RC is equivalent to: complementary vertices u, v satisfy K − u ≅ K − v.
   - **[derived]** "Complementary" is literally "K − u and K − v are hypomorphic", so this is a
     restatement. Its value is that it puts a hypomorphic pair inside **one** graph K as a family
     of 2-card coincidences K − {u, x} ≅ K − {v, x′}. Single-graph tools (1.1, 1.5) then apply
     to K.
   - The pair {u, x} is impure against {v, x′} exactly when G.Adj u x ≠ H-adjacency of the
     matched vertex.
   - **Lean: medium.** K lives on `Option (Fin n)` or `Fin (n+1)`; only plumbing.
2. **Krasikov's question** (L93 §8, L97 §6; Krasikov thesis, Tel-Aviv 1988; secondary). Is a
   graph with a "sufficiently large" set S of vertices, none pseudosimilar to another, reconstructible
   from {G − v : v ∈ S}?
   - Motivation: trees are reconstructible from endvertex-deleted subgraphs (Harary–Palmer 1966)
     and from end-cutvertex-deleted subgraphs (Krasikov). Neither kind of vertex can be
     pseudosimilar in a tree.
   - Open as stated. L97 Problem 9 asks for a short endvertex-reconstruction of trees via
     similarity properties alone.
3. **Krasikov 1991 and Lauri 1992b tree interchange theorems** (L93 Thms 8.1, 8.2; full
   statements; proofs not in L93).
   - T_{a,b}(A, B) ≅ T_{a,b}(B, A) with A ≇ B forces a ~ b.
   - The three-branch version: a, b, c are similar in T or in one of T_{a,b,c}(X, X, X).
   - Together with Conj. 8.1 they give endvertex-reconstruction of trees (Lauri 1992b,
     *Endvertex-deleted subgraphs*, Ars Combin. 36 (1993) 171–182).
   - This is the one place where a pseudosimilarity-type statement **is** a reconstruction
     mechanism, and it is tree-specific.
4. **Shuva 2015.** A. S. Shuva, *The graph reconstruction conjecture: some new results and
   observations*, MSc thesis, Memorial University of Newfoundland (research.library.mun.ca/8502).
   **Abstract only, via search snippets; Cloudflare blocked the PDF.**
   - Claimed main result: every **card-minimal** graph (the deck has no repeated card) with no
     "pseudo-similar couples of vertices" is reconstructible, and this condition is
     recognizable.
   - Also claimed: a characterization of card-equivalence by automorphism-equivalence, which
     yields Godsil–Kocay as a corollary.
   - **UNVERIFIED and unrefereed**; "couple" is undefined in what I saw.
   - **[derived]** A card-minimal graph has Aut(G) = 1, since φ(v) ≠ v would give a repeated card.
     If "couple" means a vertex pair, the hypothesis is that no two distinct pairs have isomorphic
     2-cards, so the result would be a case of Chinn 1971 and of checked `pure_degree_class`.
     Worth reading only if the definition turns out to be different.
5. **Stockmeyer.** Every vertex of the non-reconstructible tournaments has a pseudosimilar mate
   (L97 §6). Stockmeyer, *Tilting at windmills, or my quest for nonreconstructible graphs*, Congr.
   Numer. 63 (1988) 188–200 (secondary): no analogous way to build non-reconstructible graphs from
   KSS graphs.
6. **Edge cards** (Andersen–Ding–Vestergaard 1990 preprint, via L97 §6; secondary). A graph with
   exactly two edge-card classes is reconstructible from its two non-isomorphic edge cards.
7. **Ordered sets.** B. S. W. Schröder, *Reconstruction of the ranks of the nonextremal cards and
   of ordered sets with a minmax pair of pseudo-similar points*, Order (2024),
   doi:10.1007/s11083-024-09684-8, arXiv:2312.15135. **Abstract and introduction.**
   - Thm 1.3: ordered sets with a minmax pair of pseudo-similar points (l minimal, h maximal,
     P ∖ h ≅ P ∖ l) are reconstructible.
   - The poset analogue of "a counterexample cannot have pseudo-similarity of this special
     type". It has no graph analogue, because graph pseudosimilar vertices have equal degree.
8. **Kocay, *Hypomorphisms, orbits, and reconstruction*, JCTB 44 (1988) 187–200.** Still
   **UNVERIFIED** (403). It is the one paper expected to treat pseudosimilarity across a
   hypomorphic pair.
9. **L97's own verdict** (§6, full): "there does not seem to be much evidence of a direct
   relationship between the two problems". No theorem of the form "no pseudo-similar … ⇒
   reconstructible" for general graphs is known to me beyond items 3, 4 and 6.

---

## Q3. Invariant theory of graphs and reconstruction (extends `algebraic_methods.md` A13)

From PT01 (full):
- **Setting.** I_n = K[x_ij]^{S_n} (char K = 0), with orbit sums x^{m⊙} of multigraph monomials
  as a basis. R_n is the subalgebra generated by the x^{m⊙} where m has an isolated vertex: the
  "algebraically reconstructible" invariants. Elements of R_n are reconstructible (Kelly) and
  separate non-hypomorphic weighted graphs.
- **Pouzet's question** (Publ. Dép. Math. Lyon 14(2), 1977): is I_n = R_n?
  - **No.** dim R_{11,18} ≤ f_{11,18} < h_{11,18} = dim I_{11,18}. Here f_{n,d} counts the
    multigraphs with d edges and all components on ≤ n − 1 vertices (an upper bound for dim
    R_{n,d}), and h_{n,d} counts all multigraphs. So some multigraph invariant with **11
    vertices and 18 edges** is not in R_11.
  - The same count in the simple-graph quotient (x_ij² = 0) gives non-algebraically-reconstructible
    simple graphs with **13 vertices and 17 edges**, all of which are reconstructible (McKay 1997).
    No concrete example is known.
  - **Correction to our notes.** `algebraic_methods.md` A13 and `groups_and_harmonic.md` S12 say
    "false for 11 ≤ n ≤ 18". The primary says (n, d) = (11, 18); "n ≤ 19" is the range of the
    experiments. A later fixer should amend those lines.
- **Mnukhin 1992** (Acta Appl. Math. 29, 83–117), quoted by PT01. In the quotient Ī_n of I_n by
  (x_ij² − x_ij), one has R̄_n = Ī_n iff RC holds (at n).
  - **[derived]** This is formal. Ī_n is the algebra of functions on the finite set of unlabelled
    graphs, and R̄_n is the algebra of deck-functions (Kelly counts determine the deck). A
    subalgebra of functions on a finite set is everything iff it separates points.
  - No reconstruction content of its own.
- **Positive facts.**
  - Disconnected multigraphs are algebraically reconstructible (Kocay's product identity).
  - Closure under k·m and k·c − m.
  - Stars, octopuses and starred octopuses (all trees of diameter ≤ 4) are algebraically
    reconstructible (PT01 Thm 4.4).
  - Trees are conjectured algebraically reconstructible (PT01 Conj 4.1; checked computationally to
    n = 19 in the forest algebra).
  - β(R_n) ≤ n·β(I_{n−1}); I_4 = R_4.
  - For n ≥ 5, the simple-graph invariants do not generate I_n.
- **"Deck determines the ring in low degree."** [derived, elementary] A multigraph with d < n/2
  edges always has an isolated vertex, so R_{n,d} = I_{n,d} for d < n/2. I found no sharper
  statement in degree ≤ n − 1. For simple graphs the relevant statement is Kelly's lemma (counts of
  subgraphs on < n vertices), already in the library's vocabulary.
- **Pouzet's age algebra.** Already in `r35_repeated_card_sources.md` C3 (integral domain,
  arXiv:0704.1548). Nothing new.
- **Thiéry's thesis** (Lyon 1999) and SIGSAM Bull. 34 (2000) 9–20: no new statements read this
  round. Thm 14.3.7 (hypomorphic ⇔ agree on the generators of R_n) is in A13 already.
- **Q4.** The framework is identical for S_n acting on triples (3-uniform hypergraphs), where Kocay
  1987 gives non-reconstructible pairs. There R̄ ≠ Ī. Any separation argument has to use the
  pair structure. The dimension count is generic. **It cannot prove RC.**
- **Lean.** Stating I_n and R_n needs `MvPolynomial (Sym2 (Fin n))` with `MulAction` invariants.
  Every structural statement above is research-level or computational. **Not recommended.**

---

## Q4. Summary table: what fails for 3-uniform hypergraphs or tournaments

| Item | Graph-specific input? | Verdict |
|---|---|---|
| L93 Thm 6.1 (dichotomy) | none; any relational structure (for 3-graphs the interchange step also needs the link of uv) | universal; cannot prove RC |
| Godsil–Kocay completion | none (digraphs too, L97 §6) | universal |
| KSS, Lauri–Scapellato constructions | GRR existence (group theory) | constructions, not proofs |
| Pair descent (1.5, `PairDescent`) | impurity needs pairs that carry structure. 3-graphs have none on pairs, but the triple analogue descends the same way | universal in form |
| Lauri Conj 8.1 | none | reformulation |
| Krasikov / Lauri tree theorems | trees (Prins) | tree-specific, true and graph-specific |
| Pouzet–Thiéry / Mnukhin | none (same for S_n on triples) | dimension count; formal equivalence |

None of these items has a graph-specific step that bites on the D-noH1 leaf. Each must be
combined with deck data (the bit law, degree windows, T+/W3), which is where the checked classes
already sit.

---

## Q5. Candidate structural statements (all n), with source and Lean status

Only (A) has a compiled proof. Nothing is proposed (the brief forbids `desk.py propose`), and no
candidate has a checked consumer.

**(A) `PairDescent`: the pair-orbit descent for impure 2-card coincidences.**
- **Source.** L93 Thm 6.1 and Kocay 1984b Thm 3.1 (orbits of partial permutations), lifted from
  vertices to 2-sets [derived, §1.5].
- **Lean statement** (compiles, with a complete proof, locally):
  ```lean
  def PairDescent : Prop :=
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x y u v : Fin n), x ≠ y → u ≠ v →
      G.Adj x y → ¬ G.Adj u v →
      Nonempty (G.induce ({x, y}ᶜ : Set (Fin n)) ≃g G.induce ({u, v}ᶜ : Set (Fin n))) →
      ∃ (D : Finset (Fin n)) (a b c : Fin n), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        a ∉ D ∧ b ∉ D ∧ c ∉ D ∧ G.Adj a b ∧ ({a, c} : Set (Fin n)) = {u, v} ∧
        Nonempty (G.induce (((D : Set (Fin n)) ∪ {a, b})ᶜ) ≃g
          G.induce (((D : Set (Fin n)) ∪ {a, c})ᶜ))
  ```
- **Draft.** `lean/Recon/Scratch/r46_pseudosim/probe.lean` (archived as
  `notes/sketches/<D-noH1 id>/r46_pseudosim/probe.lean.txt`, with `compile.out`).
  - Run `cd lean && lake env lean Recon/Scratch/r46_pseudosim/probe.lean`: exit 0, no errors,
    two unreachable-tactic lint warnings.
  - `#print axioms pairDescent` gives `[propext, Classical.choice, Quot.sound]`.
  - Imports `Mathlib` only. No `Recon.*` is needed, so it would be a library lemma inside a
    proof file, not a root.
- **Pieces.**
  - `restrict_sub`: restricts an iso between induced subgraphs to a subset.
  - `pair_step` / `pair_step_gen`: one step relative to a deleted set D.
  - `descent_gen`: induction on |univ \ D|.
- **Use on the leaf.** The leaf's ¬P clause (`leaf_unmatched_coincidence`, r45) supplies impure
  coincidences in every degree class. `PairDescent` turns each one into a pointed removal-similar
  pair (b, c in G − D − a, with a ~ b and a ≁ c).
  - When D = ∅, this is a statement about 2-cards of a single 1-card G − a. That is the vocabulary
    of the checked pointed classes (T+, `pointed_pair_symmetric`).
  - **Gap.** For D ≠ ∅ the terminal data live in a (n − 2k − 1)-vertex graph that the deck does
    not see. No lemma connects them to the deck. So this is a normal form, **not** a reduction.
  - The next formal question would be a by-cases split "D = ∅ for some coincidence in each degree
    class" versus "deep only". I do not know if either side is a smaller class.
- **Mathlib needed.** Nothing new: `SimpleGraph.induce` (`Combinatorics/SimpleGraph/Maps.lean:312`),
  `RelIso.apply_symm_apply`, `Finset.card_lt_card`. The missing API (restricting an iso of
  induced subgraphs) is about 25 lines in the draft.

**(B) `LauriDichotomy`: L93 Thm 6.1 itself, for the repeated-card side of D-noH1.**
- **Source.** L93 Thm 6.1 = L97 Thm 1 (full text, §1.1).
- **Lean.** A statement-only `def LauriDichotomy : Prop` elaborates in the same probe (no proof attempted).
  Hypotheses: u ≠ v, `G.induce {v}ᶜ ≃g G.induce {u}ᶜ`, and no automorphism maps u to v.
  Conclusion: either
  - some automorphism γ of `G.induce {u,v}ᶜ` carries adjacency-to-u onto adjacency-to-v, and no δ
    does it in both directions; or
  - some w ≠ u, v has `G.induce {v,w}ᶜ ≃g G.induce {v,u}ᶜ` and no automorphism of
    `G.induce {v}ᶜ` sends u to w.
- **Expected proof.** About 100 lines, using checked `restrictIso` (in
  `L_…__pure_degree_class`) and a swap extension like r45 `ext_pointed`.
- **Consumer.** The r35 Claim 7 / r37 Theorem R split for repeated cards G − x ≅ G − y. Branch 1 is
  the chiral MDS case. Branch 2 is the pseudo-hole pair. This is a paper consumer only: no checked
  reduction uses it, and the repeated-card/distinct-card split of D-noH1 is itself unstated
  (`open_core.md` §1).
- **Mathlib needed.** Nothing new. `Equiv.extendSubtype` (`Logic/Equiv/Fintype.lean:133`) gives
  the "fill the card map to a permutation of `Fin n`" step if wanted.

**(C) `ComplementaryGlue`: Lauri's Conjecture 8.1 bridge from hypomorphic pairs to one graph.**
- **Source.** L93 §8 (full).
- **Statement (to formalise).** For G, H on `Fin n` with G − u ≅ H − v there is K on
  `Option (Fin n)` with K − none ≅ G and K − some u ≅ H. Moreover, `Recon.Hypomorphic G H` gives,
  for every x, an x′ with K − {some u, x} ≅ K − {none, x′}.
- **Use.** It moves the leaf's 2-card coincidence tools (A, B) from a single member to a
  hypothetical hypomorphic mate H. Impure pairs of K are those where G-adjacency to u differs from
  H-adjacency to v.
- **Caveat.** It is a reformulation. It removes no case of the conjecture.
- **Lean: medium**, for `Option` plumbing and the induced-subgraph isos; no new Mathlib. Only
  worth building if a consumer that uses A or B on K is stated first.

**Not proposed.**
- The Godsil–Kocay finite completion: hard in Lean and descriptive only.
- The Pouzet–Thiéry/Mnukhin algebra: formal or computational, not a leaf obligation.
- The ADSV edge-orbit counts: edge deletion, not 2-vertex deletion.

## Sources
- J. Lauri, Vertex-deleted and edge-deleted subgraphs (1992/93): http://staff.um.edu.mt/jlau/research/UoM400.pdf
- J. Lauri, Pseudosimilarity in graphs – a survey, Ars Combin. 46 (1997): http://staff.um.edu.mt/jlau/research/SURV_ARS.ps
- J. Lauri, Constructing graphs with several pseudosimilar vertices or edges (preprint of DM 267, 2003): http://staff.um.edu.mt/jlau/research/gaeta.ps
- Lauri's paper list: http://staff.um.edu.mt/jlau/research/research.html
- Pouzet and Thiéry, CRAS 2001, arXiv:0812.3079: https://arxiv.org/abs/0812.3079
- Godsil and Kocay 1982 metadata: https://api.crossref.org/works/10.1016/0095-8956(82)90030-2
- Ivanov, arXiv:2609.00394, reference list: https://arxiv.org/html/2609.00394v1
- Lauri and Scapellato, ch. 5 summary page: https://www.cambridge.org/core/product/identifier/CBO9781316669846A046/type/BOOK_PART
- Schröder, arXiv:2312.15135: https://arxiv.org/html/2312.15135
- Shuva 2015 record (abstract via search only): https://research.library.mun.ca/8502
