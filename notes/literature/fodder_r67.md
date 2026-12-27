# Round 67 fodder audit: do we have enough fields for RoomTarget66?

Librarian audit, 2026-12-27. Literature and derivations only. **Nothing here is checked, and
nothing is claimed for the leaf.** No `desk.py propose` was run.

**Target.** The H1-cyclic leaf (D line: `…__r__x__rest__r__r__r__r`; E line likewise). Leaf
graphs have diam G ≤ 2 and diam Gᶜ ≤ 2 (D2), and integral H1. Under H1 a card-aligned hypomorph
is K = TW G τ Q. Local compiles: `pm_cheap`, `hypo_rooted_copy`, `pin_tie`, `hub_cut`,
`RoomTarget66` with consumer.

**The two missing ideas** (r66 handoff §7):
- (1) a bound on s₀, the least s with `SpanBound G τ s`, or on the room;
- (2) Hadamard-type MG blocks, where (B^Q)² = kI kills every tie with ≤ 2 pins.

**Tags.**
- [text]: full text read this session.
- [abs]: abstract or search record only.
- [repo]: verified in an earlier repo note, which is named.
- UNVERIFIED: memory or a snippet only.
- **Derived**: my own paper argument, not refuter-checked.
- **Script**: one explicit computation.

Items already in `fields_menu.md`, `hom_counts_and_logic.md`, `structural_reductions.md` S9–S11
and `options_algebraic.md` O3 are cited by pointer and not re-argued.

## 0. Three derived facts that sort the survey

**F1. An admissible pair exists whenever τ is fixed-point-free.** Derived from compiled lemmas.
- Let p be the number of τ-orbits and r the Krylov dimension. Two bounds hold:
  - r ≤ p, because every A^k·1 is τ-invariant and the Krylov sequence stops at its first linear
    dependence;
  - D ≤ p, because degree is τ-invariant.
- Hence `spanBound_of_h1` and `treeSpan_of_h1` give s₀, t ≤ max(r, D) ≤ p.
- If Fix τ = ∅, then p = n/2 and `s₀ + t ≤ n` holds, so `hypo_rooted_copy` applies. Every
  rooted induced subgraph on ≤ n − max(r, D) vertices (at least n/2) occurs at the same root in K.
- With fixed points this fails as soon as max(r, D) > n/2. The leaf neither forbids nor forces
  fixed points; the clause `|Fix| ≤ |moved| ∧ ≥ 2 fixed` sits under a negation.
- **Caveat:** W9 (r62, n = 332, diam 11) is a non-cut Q tied on every rooted pattern in exactly
  this range n − max(r, D). Any argument that stays inside that range must consume D2.

**F2. In the leaf, locality gives no lower bound on s₀.** Derived.
- A connected rooted pattern on s vertices sees only the radius-(s − 1) ball. So s₀ ≥ 1 + (the
  least radius at which balls separate distinct orbits).
- Under D2 every ball of radius 2 is the whole graph, so this bound is vacuous.
- The spans for G and Gᶜ coincide. Rooted Möbius inversion, hom → inj → ind, stays within ≤ s
  vertices, and ind(P, Gᶜ) = ind(Pᶜ, G). So s₀(G) = s₀(Gᶜ).
- Consequence: in the leaf, a large s₀ is pure linear-algebraic degeneracy of the span. The
  threshold graphs T_m are the model: their ranks are 1, 2, 5, 7, 9, and their counts are
  piecewise polynomial in position (`r62/cheap/threshold_growth.log`). It is not a matter of
  distance. Every field whose leverage is locality is dead here (§4, d2).

**F3. Doubling stabilisation.** Derived.
- Let Span_s be the span of the rooted counts on ≤ s vertices.
- Products: Span_a · Span_b ⊆ Span_{a+b−1}, by `wedge_rh`.
- Shift: A · Span_s ⊆ Span_{s+1}, by attaching a pendant root.
- So if Span_{s+1} ⊆ Span_s and Span_{2s−1} ⊆ Span_s, then Span_s is a unital pointwise algebra
  closed under A. It contains every A^k·1 and every deg^m, hence (integral H1) every orbit
  indicator. So `SpanBound s` holds.
- This is a certificate only: a strict rank jump at every doubling until s₀. It gives no bound
  on s₀; T_m satisfies it with s₀ linear in m.

## 1. (a) ℓ-deck and (n − ℓ)-deck reconstruction

**a1. Kostochka–West ℓ-reconstruction programme.**
- (i) A. V. Kostochka, D. B. West, *On reconstruction of graphs from the multiset of subgraphs
  obtained by deleting ℓ vertices*, IEEE Trans. Inform. Theory 67(6) (2021) 3278–3286,
  arXiv:2004.05527 [repo text, `structural_reductions.md` S9].
- (ii) Statements.
  - Conj. 1.4: for every ℓ there is M_ℓ such that every graph on ≥ M_ℓ vertices is determined by
    its (n − ℓ)-deck.
  - Obs. 1.3: the k-deck determines the (k − 1)-deck.
  - Prop. 6.1: RC follows from ℓ-reconstruction of connected graphs plus (ℓ − 1)K₁.
- (iii) Mapping.
  - Our room question is the rooted, same-root, twist-restricted case with ℓ = s₀. It is
    *stronger data* than the ℓ-deck in a *smaller family*.
  - No result in the survey restricts to switchings, 2-lifts or twists.
  - Its "n ≥ f(ℓ)" theorems concern invariants (degree list, connectedness) or sparse classes.
- (iv) No lemma.
- (v) **Dead as a source** (the conjecture is open). Kept as the calibration frame.

**a2. Taylor (1990): degree sequences from the (n − ℓ)-deck.**
- (i) R. Taylor, *Reconstructing degree sequences from k-vertex-deleted subgraphs*, Discrete
  Math. (1990), doi:10.1016/0012-365X(90)90035-G, zbMATH 0694.05046 [abs: MaRDI record, no
  abstract].
- (ii) Via Kostochka–West [repo text]: the degree list is ℓ-reconstructible for n ≥ g(ℓ) ≈ eℓ.
  The exact g and the volume and pages are UNVERIFIED.
- (iii) The degrees of K equal those of G pointwise under card alignment, so these data are
  already tied for us.
- (iv) No lemma.
- (v) **Dead.**

**a3. Groenland–Johnston–Scott–Tan, and the sparse partial-deck results.**
- (i) Sources.
  - *Reconstruction from smaller cards*, Israel J. Math. (2025), doi:10.1007/s11856-025-2858-3,
    arXiv:2103.13359 [repo text, S10].
  - Groenland–Johnston–Kupavskii–Meeks–Scott–Tan, arXiv:2102.08679 (JCTB 2022, venue per search)
    [repo abs].
- (ii) Statements.
  - Thm 4: trees are determined by D_{n−r} when r < n/9 − (4/9)√(8n+5) − 1.
  - Thm 5: connectedness is recognizable from D_ℓ when ℓ ≥ 9n/10.
  - Thm 7: the degree sequence is recognizable from D_ℓ when ℓ ≥ √(2n log 2n).
- (iii) The tree method uses leaves and centres. The leaf has neither: D2, and no pendant
  structure.
- (iv) No lemma.
- (v) **Dead.**

**a4. Nýdl's counterexamples.**
- (i) Sources.
  - V. Nýdl, *Finite undirected graphs which are not reconstructible from their large cardinality
    subgraphs*, Discrete Math. 108 (1992) 373–377. Title verified via bibliographies; the
    statement via Kostochka–West [repo].
  - Precursor: Comment. Math. Univ. Carolin. 22 (1981) 281–287 [abs].
- (ii) For every q < 1 and n₀ there are non-isomorphic graphs on n > n₀ vertices with the same
  ⌊qn⌋-deck.
- (iii) Mapping.
  - Without structure, no argument can work with room Θ(n). Our W9 is the twist-family analogue
    at range n − max(r, D).
  - Whether Nýdl's pairs are twists G, G^Q is UNVERIFIED: the primary text was not read.
  - CFI-type twists over a base B tie only patterns with < |V(B)| vertices (Roberson, menu
    §1.2), i.e. ⌊n/c⌋-decks. That is far below our range n − s₀, so CFI pairs are not
    obstructions *in our range*.
- (iv) No lemma.
- (v) **Calibration only.**

**a5. Spinoza–West; Kostochka–Nahvi–West–Zirlin; Kostochka–Qu–Ritter–West.**
- (i) Sources.
  - J. Graph Theory (2019), doi:10.1002/jgt.22409 [repo, S11, statements via S9].
  - arXiv:1904.11901 (3-reconstruction of the degree list and connectedness for n ≥ 7) [repo].
  - arXiv:2307.10035 (trees with ≥ 6ℓ + 11 vertices) [repo abs].
  - arXiv:2511.23309 (caterpillars from the m-deck, m > n/2 + 1) [repo abs].
- (ii) As cited.
- (iii) Every one is either Δ ≤ 2, a tree or caterpillar, or an invariant. None touches dense D2
  graphs or twists.
- (iv) No lemma.
- (v) **Dead.**

**Answer to the key question of (a).** No result gives "a structured family is determined by the
(n − ℓ)-deck for n ≥ f(ℓ)" outside sparse classes, and nothing specialises to 2-lifts,
switchings or twists of a fixed graph. Searches for "k-deck" with switching, double cover or CFI
found nothing [abs].

## 2. (b) Signed graphs, weighing matrices, switching

**b1. Switching classes are determined by the signs on a cycle basis.**
- (i) T. Zaslavsky, *Signed graphs*, Discrete Appl. Math. 4 (1982) 47–74,
  doi:10.1016/0166-218X(82)90033-6. The theorem number is UNVERIFIED; `card_maps_beyond_counts.md`
  cites Lemma 4.1. Harary's balance theorem (1953) is the ancestor.
- (ii) Two signings of the same graph are switching equivalent iff they have the same balanced
  cycles, iff they agree on a cycle basis.
- (iii) This is `cut_iff_cycles_even` (compiled r64) and the `Gen` interface.
- (iv) It is already formal.
- (v) **Live as foundation; nothing new.**

**b2. McKee–Smyth: cyclotomic signed graphs (new here).**
- (i) J. McKee, C. Smyth, *Integer symmetric matrices having all their eigenvalues in the interval
  [−2, 2]*, J. Algebra 317 (2007) 260–290, doi:10.1016/j.jalgebra.2007.05.019, arXiv:0705.3599
  [text, ar5iv, Thm 1 and its remark].
- (ii) Statements.
  - Thm 1: every maximal connected cyclotomic signed graph is equivalent to the toral
    tessellation T_{2k} (k ≥ 3), to S₁₄, or to S₁₆ (a signed 4-cube). Every connected cyclotomic
    signed graph is contained in a maximal one as an induced subgraph.
  - The maximal ones satisfy A² = 4I.
  - Cor. 13: degree ≤ 4.
- (iii) Mapping (derived).
  - B² = 4I on a connected block means that the block is 4-regular with spectrum ±2. So it is
    cyclotomic, and it is a 4-regular induced subgraph of a maximal one, of maximum degree 4. Hence
    it is the whole maximal graph: **every connected signed MG block with B² = 4I is T_{2k}, S₁₄ or
    S₁₆**, up to switching and isomorphism.
  - T₈ is K₄,₄ (checked from the definition), so W7's block is T₈.
  - **Script** (`notes/literature/r67_fodder/t2k.py`, log `t2k.log`; exact GF(2) rank): in T_{2k} the 4-cycles span the whole
    cycle space for k = 4, and a subspace of **codimension 1** for k = 5,…,14.
  - **Derived:** if Q is even on every 4-cycle, then (B^Q)² = 4I is preserved. The 2-paths
    between two vertices at distance 2 pair into 4-cycles, so they keep a zero sign sum.
  - So T_{2k} (k ≥ 5) carries a non-cut Q that is invisible to every ≤ 2-pin tie *and* to every
    4-cycle pin. Its Q-odd cycles wind around the torus, with length ≥ about k.
  - **Obstruction (2) is therefore not only the K_{m,m}/Hadamard case:** at k = 4 it is a
    classified family that includes long-cycle-blind members.
  - K₄,₄ and S₁₆ have 4-cycle-generated cycle spaces (the cube's 4-cycles generate; standard), so
    there 3-pin ties suffice. The cost is 1 + 4·s₀, or 1 + 4·(local pin cost) + s₀ under §5 #1.
- (iv) Typed obligation, G-only: for a connected induced sub-block M′ of MG with B² = k·I whose
  4-cycles generate H₁(M′; 𝔽₂), every Q ⊆ E(M′) with the 3-pin ties on all 4-cycles of M′ is a
  cut on M′. This is the polygon form of `hub_cut` (r66 §5) specialised to 4-gons.
- (v) **Live as a calibration and test family**; it does not close T_{2k}.

**b3. Weighing matrices and signed (0,2)-graphs.**
- (i) Sources.
  - arXiv:2107.11556: signed graphs with two eigenvalues ±λ and degree ≤ 6 [abs].
  - Stanić on degree 5: citation UNVERIFIED.
  - Haemers–Topcu, arXiv:2301.01623 [abs].
- (ii) The two-eigenvalue signed graphs are regular and are classified only for small degree.
  There is no classification for general k.
- (iii) Every B^Q with (B^Q)² = kI is cospectral with B, so all signed walk data agree. This is
  the walk-blindness of `fields_menu.md` §9 (Wang's level-2 matrices) in block form.
- (iv) No lemma.
- (v) **Dead for transport.** k ≤ 6 offers finite case lists, which the rules forbid as proof
  routes.

**b4. Huang's signed hypercube.**
- (i) H. Huang, Ann. of Math. 190 (2019) 949–955, arXiv:1907.00847 (citation from memory; the
  A² = nI form was confirmed by search [abs]).
- (ii) Q_n has a signing with A² = nI.
- (iii) Uniqueness up to switching: none found [abs]. Q_n's 4-cycles generate its cycle space, so
  these blocks are visible to 3-pin ties.
- (iv) No lemma.
- (v) **Dead.**

**b5. 4 × 4 Hadamard switching classes.** Derived.
- Every normalised order-4 Hadamard matrix has core 2P − J with P a 3 × 3 permutation matrix.
  The row/column sign group (order 128) acts freely.
- So there are 6 switching classes, indexed by S₃, and 768 matrices in all.
- All of them share every statistic with ≤ 2 pins. The 4-cycle signs separate them.
- (iii) This explains W7 exactly: every non-cut Q on the K₄,₄ block moves to another of the 6
  classes.
- (v) **Calibration.**

**b6. Godsil–McKay switching, cospectral signings, Lovász-type determinacy.**
- GM switching and its rational-orthogonal form: `fields_menu.md` §9, dead.
- Hom counts from Eulerian patterns are switching-invariant (derived: each vertex contributes
  D^{deg}).
- A Lovász-type "Eulerian hom counts determine the switching class" would need patterns of order
  ≥ n. The weighted Lovász theorem (Cai–Govorov, ITCS 2020) is UNVERIFIED in content.
- (v) **Dead** (transport).

## 3. (c) Size of the rooted patterns needed (s₀, Krylov dimension, WL)

**c1. Lovász: rank of connection matrices = number of orbits.**
- (i) L. Lovász, *The rank of connection matrices and the dimension of graph algebras*, European J.
  Combin. 27 (2006) 962–970, doi:10.1016/j.ejc.2005.04.012, arXiv:math/0408232 [text].
- (ii) Statements.
  - Thm 2.2: for twin-free G, rk M(k, G) = the number of Aut(G)-orbits on V^k.
  - Lemma 2.5: the column space is exactly the Aut-invariant vectors.
- (iii) Mapping.
  - At k = 1 this is `SpanBound ∞`. Under H1 the Aut-orbits are the τ-orbits (Fact W2). The
    twin-free hypothesis is UNVERIFIED for leaf graphs; twins would be a separate case.
  - The proof gives **no size bound**. It uses idempotents of the finite-dimensional algebra,
    i.e. products of labelled graphs, and climbs to m = |V(G)| labels (Claims 4.1–4.4).
  - F3 is its truncated shadow.
- (iv) F3 as typed: `span_stab : H1 G τ → (∀ P, |P| ≤ 2s−1 → rh P ∈ Span_s) → SpanBound G τ s`.
- (v) **Dead for (1)**. F3 is cheap (`wedge_rh`, pendant shift, H1 annihilator) and low-leverage.

**c2. Colour-refinement depth lower bounds.**
- (i) Sources.
  - S. Kiefer, B. D. McKay, *The iteration number of colour refinement*, ICALP 2020, LIPIcs 168,
    73:1–73:19, arXiv:2005.10182 [abs]: CR needs n − 1 rounds on infinitely many graphs, and
    ≥ n − 2 rounds for every n ≥ 10.
  - A. Krebs, O. Verbitsky, LICS 2015, 689–700, arXiv:1407.3175 [abs]: (1 − o(1))n rounds.
  - Kiefer–de Mel, arXiv:2510.20802 [abs]: long-refinement graphs of degree ≤ 4 classified.
- (iii) Mapping.
  - Derived: a rooted tree on ≤ t vertices has depth ≤ t − 1, so TreeSpan t ≥ 1 + (CR rounds
    needed to split the orbits).
  - CR runs identically on G and Gᶜ (standard, UNVERIFIED citation), so dense D2 graphs with
    linear CR depth exist in principle. The long-refinement graphs are asymmetric, so they are not
    H1 witnesses.
  - Non-tree patterns can split orbits sooner, so this bounds `TreeSpan`, not `SpanBound`.
- (iv) No lemma (it is a lower bound).
- (v) **Calibration:** `TreeSpan` cannot be bounded generically. Only s₀ through non-tree
  patterns can be small.

**c3. Hom indistinguishability by width and depth.**
- (i) Sources.
  - Dvořák (JGT 2010) and Dell–Grohe–Rattan (ICALP 2018) [repo, `hom_counts_and_logic.md` S3–S4].
  - Grohe, *Counting bounded tree depth homomorphisms*, LICS 2020, arXiv:2003.08164 [abs].
  - Fluck–Seppelt–Spitzer, arXiv:2308.06044, and Adler–Fluck–Seppelt–Spitzer, arXiv:2505.01193
    [abs]: C^k_q ↔ width k and depth q.
  - Arvind–Fuhlbrück–Köbler–Verbitsky, arXiv:1811.04801 and arXiv:2002.04590 [abs]: k-WL
    invariance of (local) subgraph counts.
- (ii) Hom-indistinguishability over treedepth ≤ q is C_q-equivalence, and over width k and
  depth q it is C^k_q-equivalence.
- (iii) Mapping.
  - Derived: a rooted count of an s-vertex pattern is a C^{s}_{s−1} property of the root. So
    s₀ ≥ 1 + (the least q with C^{q+1}_q separating the orbits).
  - No result gives an *upper* bound in the coupled regime "width = depth + 1 = s" in terms of
    structure. The Pikhurko–Spencer–Verbitsky definability bound D(G) ≤ (n + 3)/2 is UNVERIFIED
    and concerns whole-graph definitions, not spans.
- (iv) No lemma.
- (v) **Dead** (separation side; sorting rule of `fields_menu.md` §0).

**c4. Main eigenvalues and Krylov dimension.**
- Hagos (LAA 2002), Rowlinson (2007), Cvetković–Fowler: #main eigenvalues = r ≤ #orbits [repo,
  `options_algebraic.md` O3].
- Compiled: `h1_dim_bound` (n ≤ #pairs + r + D). With F1: p ≤ r + D and max(r, D) ≤ p.
- (v) **Dead beyond F1.**

## 4. (d) Other fields, screened for (1) or (2)

- **d1. Filtered graph algebra.**
  - Freedman–Lovász–Schrijver, *Reflection positivity, rank connectivity, and homomorphism of
    graphs*, JAMS 20 (2007) 37–51 (UNVERIFIED pages) and Lovász (c1).
  - Our s₀ is the "linear degree" at which the orbit idempotents enter the size-filtered algebra.
    No result on that filtration was found.
  - Lemma: F3 only. **Low.**
- **d2. Locality fields** (shotgun assembly, ball decks, Benjamini–Schramm local statistics, random
  lifts):
  - Mossel–Ross, *Shotgun assembly of labeled graphs* (IEEE TNSE 2019, UNVERIFIED details).
  - Johnston–Kronenberg–Roberts–Scott on shotgun assembly of random graphs (UNVERIFIED).
  - Bilu–Linial 2-lifts (Combinatorica 2006, UNVERIFIED pages).
  - **Dead by F2.** Under D2 every 2-ball is the whole graph.
- **d3. Low structural complexity.**
  - Twin-width, rank-width and cographs, with threshold graphs as the extreme.
  - Conjecture (mine, UNVERIFIED): s₀ ≥ c·n forces threshold-like "polynomial" structure, which
    the leaf's impurity clauses might exclude.
  - No source and no first lemma. **Dead for now.**
- **d4. Internal: local pins and the polygon form** (r66 §5). This is not a new field.
  - `pat_word_tie` already charges each letter its own pattern size, plus one global + s₀.
  - So the multiplicative r·s₀ in `pin_tie` is an artefact of using full orbit indicators as pins.
  - A pin letter only has to agree with the orbit indicator on the vertices that can occur at its
    position.
  - **Live** (§5 #1).

## 5. Ranked shortlist (≤ 3)

**1. Local-pin transport combined with F1.**
- Obligation, typed. `pin_tie_local`: for a closed walk shape with exact or local pins, the letter
  at a local position t is a vector g_t ∈ Span_{c_t} that agrees with 1_{orbit(j_t)} on the
  candidate set C_t. C_t is the set of x with B[c_{t−1}, x] ≠ 0 ≠ B[x, c_{t+1}] for exactly
  pinned neighbours. The conclusion is the signed tie under 1 + f + Σ c_t + s₀ ≤ n.
- Feed it to `hub_cut`, giving the range a_j + a_k + 1 + 2·c + s₀ ≤ n.
- Lemma `admissible_of_free`: τ fixed-point-free ∧ integral H1 ⇒ SpanBound (max r D) ∧ TreeSpan
  (max r D) ∧ 2·max(r, D) ≤ n.
- Use: this turns obstruction (1) from "s₀ ≤ n/L" into "s₀ ≤ n − O(local)". It needs no bound on
  s₀ when Fix τ = ∅.
- Risk: the local cost c_t may itself equal s₀ on degenerate graphs. W9-type ties must still be
  broken by D2.
- Lean cost: medium (`pat_word_tie` is the template). The pieces are r ≤ p via Krylov
  stabilisation, about 150 lines, and D ≤ p, which is easy.

**2. Toral blocks (McKee–Smyth) as the precise form of obstruction (2).**
- Obligation (b2 iv): the 4-gon polygon cut for blocks whose 4-cycles generate.
- Then isolate the residual. On T_{2k} blocks (k ≥ 5) with a winding Q, show that a *non-walk*
  pattern from `hypo_rooted_copy` sees Q.
  - Q-odd cycles have length ≈ k ≤ n/4, inside the range n − s₀.
  - `rh_tie_of_even` says separation needs a Q-odd closed walk of length ≤ |F|.
- First step, G-only: compile "Q even on all 4-cycles of a B² = kI block ⇒ (B^Q)² = kI", the
  exact walk-blindness, so that the obstruction is formal rather than a sketch.

**3. A D2 consumer at half range.**
- Under F1 (Fix τ = ∅) the leaf has every rooted induced subgraph on ≥ n/2 vertices at the same
  root.
- Obligation: `D2 ∧ integral H1 ∧ RootedTie(n − max(r, D)) ⇒ Q is a cut`. This is Stage1Cut
  restricted to D2, and W9 (diam 11) shows that D2 must be used.
- No field supplies this. It is the twist-restricted, rooted, half-size ℓ-reconstruction problem
  (a1, a4). It is listed because it is the honest core statement once #1 removes the cost
  bookkeeping.

## 6. Verdict: enough fodder, or new fields?

**Enough fodder; no new field is needed, and none would supply the missing step.**
- For (1), no literature bounds the truncated rooted-hom span.
  - Lovász 2006 is untruncated.
  - The WL and treedepth theory bounds depth from below, not span size from above.
  - F2 shows that locality-based fields cannot apply under D2.
  - So the gap is **mathematical**, not an unavailable API.
- For (2), the signed-graph literature confirms and classifies the obstruction at k = 4 (b2). It
  adds the toral family, which the repo had not recorded, but it gives no transport.
- The productive moves are internal (shortlist #1 and #2). After them the residual is #3, a
  D2-specific rigidity statement that no surveyed field addresses.
- Recommendation: no further field sweeps on this leaf until #1 compiles.

## Sources opened or checked this session
- Lovász 2006 [text]: https://arxiv.org/abs/math/0408232
- McKee–Smyth 2007 [text]: https://arxiv.org/abs/0705.3599
- Taylor 1990 record: https://portal.mardi4nfdi.de/wiki/Publication:908942
- Kiefer–McKay: https://arxiv.org/abs/2005.10182; Kiefer–de Mel: https://arxiv.org/abs/2510.20802
- Krebs–Verbitsky: https://arxiv.org/abs/1407.3175
- Grohe 2020: https://arxiv.org/abs/2003.08164; Fluck–Seppelt–Spitzer: https://arxiv.org/abs/2308.06044,
  https://arxiv.org/abs/2505.01193
- Arvind et al.: https://arxiv.org/abs/1811.04801, https://arxiv.org/abs/2002.04590
- Signed two-eigenvalue graphs: https://arxiv.org/abs/2107.11556, https://arxiv.org/abs/2301.01623
- Huang-signing search records: https://arxiv.org/abs/1912.05406, https://arxiv.org/abs/2003.04926
- Nýdl 1981: https://dml.cz/handle/10338.dmlcz/106074
