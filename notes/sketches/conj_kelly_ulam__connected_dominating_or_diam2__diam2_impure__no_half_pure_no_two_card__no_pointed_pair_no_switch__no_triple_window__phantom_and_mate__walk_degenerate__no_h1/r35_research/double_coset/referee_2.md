# Referee report 2: r35b line C, Part II (`notebook.md` §5–§9)

Red-team referee, 2026-12-22. This is a paper review of a **sketch**. Nothing here is checked,
and a review that finds no false claim is not mathematical acceptance.

## What I did

- **Read:** CLAUDE.md §1–3, `r35_plan/research_brief.md`, all of `notebook.md` (Part I for
  context), `referee.md`, both Part II scripts, and the frozen leaf's Lean statement (read
  only).
- **Primary source:** I opened Kocay 1984 (doi:10.1017/S1446788700022023, publisher PDF,
  9 pages, text layer) and read it in full.
- **Re-ran the controls.** Their output is exactly what the notebook reports:
  - `check_halfswap.py`: |Aut K| = 3 (rotations only); `G iso H: False`; charpoly equal;
    matching polynomial equal; 103680 / 103680 spanning trees; 2 of 26 common cards.
  - `check_shadow_image_shrikhande.py`: |Aut| = 192, and every row of the §7 table matches.
    The m₇ values are 320 (adjacent), 280 (common neighbours adjacent) and 272 (common
    neighbours non-adjacent).
- **Added `referee2_check.py`.** It builds hand-made graphs only; there is no enumeration
  and no sampling.
  - *Part A* re-checks the half-swap pair with the repository's exact canonical form
    (`tools/search/small_graphs.canon`) instead of networkx VF2. It also uses a
    coefficient-list charpoly comparison, an independent matching recursion, and
    `nx.number_of_spanning_trees`.
  - *Part B* builds two members of Theorem 14's class and tests the leaf's first three
    conjuncts on them.
  - All output is quoted below.
- **Not run:** desk, gate, git or borg.

## Claim 11 (card-rigid at z ⇔ 𝒩_z = {N_J(z)}): correct

- (⇐): N = φ⁻¹(N_J(v)) lies in 𝒩_z, so N = N_J(z) and φ extends.
- (⇒): ψ|_{W−z} extends to some α with αz = v. Then ψ(N) = N_J(v) = α(N_J(z)) = ψ(N_J(z)),
  and ψ is injective.
- **Wording.** "Unique completion" means unique as a *subset* of W − z, not unique up to
  Aut(J − z) and not unique up to isomorphism (every completion is ≅ J by definition). A
  card can have a single Aut(J − z)-orbit of completions and still be non-rigid. The
  displayed formula is right; the slogan "every card has at least two completions" is right
  only in this subset sense.
- **Examples.** P_m with m ≥ 4 is card-rigid nowhere. At an end vertex the completions are
  {2} and {m}. At an interior vertex they number e(a)·e(b) ≥ 2, where e(1) = 1 and
  e(≥2) = 2. Consequently k·P_m is card-rigid nowhere: the completions inside the damaged
  copy already give two.
- Regular graphs are card-rigid everywhere: correct.

## Claim 12: correct

- (b) **The path.** Iterating φ from v cannot cycle, since v is not an image, so it ends at
  z, the only vertex without an image. φ(V′) = V′ follows.
- (b) **Adjacency on the path.** Adjacency transports (w_i, u) ↦ (w_{i+1}, pu) and
  (w_i, w_j) ↦ (w_{i+1}, w_{j+1}) for i, j < l. This gives N(w_i) ∩ V′ = pⁱD, and adjacency
  between w_i and w_j depends only on |i − j|.
- (b) **Extension conditions.** The only possible extension is φ̂.
  - The condition on (w_l, u) is p^{l+1}D = D.
  - The condition on (w_l, w_i) is l − i ∈ t ⇔ i + 1 ∈ t, that is, t = l + 1 − t.
  - The case l = 1 is fine: there the t-condition is vacuous.
- (c) |A| = |B| = |C| gives [z ∈ A] = [πz ∈ φ̂A], so φ̂_z{A, C} = {B, C}. If φ̂_z were in Γ,
  Claim 8 would detect the pair. The cycle description of φ̂_z (the closed path plus the
  cycles of p) gives the last sentence.
- The closing "I could not turn this into a contradiction" paragraph is honest.

## Claim 13 and Cor 13a: correct

- **Double count.** Kelly's double count holds verbatim for pair-coloured graphs with
  |U| < |W|.
- **Fibres.** Map Λ = {γ : {γ⁻¹A ∩ U, γ⁻¹C ∩ U} = {P, R}} → U′ by γ ↦ γU. This map is onto
  the counted U′ by h.e. Its fibre is a left coset of Γ_{U,{P,R}}: if γU = γ′U, then
  h = γ⁻¹γ′ stabilises U, and h⁻¹ maps the trace pair at γ to the trace pair at γ′. So
  |Λ| = |Γ_{U,{P,R}}| · s(Q). The factor does not depend on (A, C), so equal s(Q) gives
  equal |Λ|.
- **Cor 13a.** The right side is ≥ 1 via γ = id. Injectivity on Ω then forces γA = B,
  γC = C, or γA = C, γC = B.
- U = W − z is h.e. iff J is card-rigid at z: correct. On Ω, the map A′ ↦ A′ − z is
  injective by size.

## Theorem 14: proof correct; it meets the leaf; not literally a known theorem

**First part (coloured kK, k ≥ 3).**
- **h.e.** A component and a union of two components are h.e.: an induced K (connected,
  |K| vertices) or an induced 2K is a union of whole components, and Aut(K) ≀ S_k extends
  any isomorphism between them. Both are proper because k ≥ 3.
- **Constants.** In the U = K_i ∪ K_j count, the constant per counted pair depends only on
  (P, R). This includes the degenerate cases u = t̄ and t, u self-paired. So pair counts
  transfer.
- **What the counts give.**
  - u = t gives C(n_t, 2) + C(n_t̄, 2), hence n_t·n_t̄. Together with n_t + n_t̄ this
    determines {n_t, n_t̄}.
  - t ≠ u, ū gives n_t n_u + n_t̄ n_ū and n_t n_ū + n_t̄ n_u, hence
    (n_t − n_t̄)(n_u − n_ū).
- **Signs.** Write δ_c for the difference on class c. The known products force
  δ′ = σ·δ with one global sign σ. A single class with δ ≠ 0 is covered too. σ = +1 gives
  (B, C′) ~ (A, C) and σ = −1 gives (B, C′) ~ (C, A). Correct.
- Edge cases: K = K₁ (J empty) and empty A or C are fine.

**Second part (degree gap).**
- The two (|E| − δ)-edge cards of H are H − x′ and H − y′. One of them matches G − x, and
  the gap-degree vertex goes to the gap-degree vertex, so J ≅ H − x′ − y′ with the same ε.
- The W-cards can only match W-cards, so the marked decks agree.
- First part plus γ ∪ id or γ ∪ (x y) gives G ≅ H. Correct.
- As the notebook says, G − x ≅ G − y is never used.

**Does the class meet the leaf (G and Gᶜ connected, `edist ≤ 2` in both)? Yes.**

Structure forced by the three conjuncts (my argument, k ≥ 2):
- Two vertices in different components of J have a common neighbour only in {x, y}. So
  every vertex of W lies in A ∪ C.
- An A-only vertex in K_i and a C-only vertex in K_j force i = j. Also |A| = |C| with
  A ≠ C. Together, exactly one component K₁ is mixed and K₂, …, K_k ⊆ A ∩ C.
- Gᶜ: x and y have no common Gᶜ-neighbour, so ε = 0.

Two instances, built by hand (`referee2_check.py` Part B, k = 3, ε = 0, n = 17, δ = 13):
- **K = C₅, C₁ = {0,1,2}, A₁ = {2,3,4}.** Output: G and Gᶜ connected, diameter 2 and 2,
  gap holds, G − x ≅ G − y, x and y not twins.
- **K = co-P₅** (complement of the path 0-1-2-3-4), **C₁ = {0,2,3}, A₁ = {1,2,4} = g·C₁**
  with g: i ↦ 4 − i. Same output, and **K is card-rigid nowhere** (the script counts at
  least two completions in the damaged copy at every z). So J = 3·co-P₅ is in N5's
  "card-rigid nowhere" regime, it lies outside Theorem 8′, and n = 17 > 13 is outside
  McKay's range.

Caveats:
- In both instances x and y are **similar**, since Aut K = Z₂ swaps A₁ and C₁.
- I tested only the first three conjuncts of the leaf. The other negated clauses are not
  decided here. For the pair (x, y) of the co-P₅ instance, the `no_two_card` clause is not
  witnessed: Γ ≠ S_A·S_C, because S_A = S_C acts trivially on K₁, so g on K₁ is
  missing. Other pairs are unchecked.
- **The notebook's own N5 family k·P_m never meets the leaf in the hole-swapping case.**
  Aut(P_m) = Z₂ forces A-only = g(C-only) near the centre. A central trace vertex is then
  adjacent to every C-only and every A-only vertex, which breaks `Gᶜ.edist x · ≤ 2`. So
  co-P₅, not P_m, is the right witness for the scope remark.

**Known?**
- I did not find this statement in the literature. It is UNVERIFIED either way; I did not
  open Bondy's manual.
- The method is Kelly 1957 (disconnected graphs) run on 2-coloured graphs up to a global
  colour swap, after the degree gap has marked the cards.
- The obvious literature hooks do not apply:
  - Bondy 1969 needs a cut vertex, but G is 2-connected, since each of x and y meets every
    component in the leaf case.
  - Results about disconnected cards do not apply: in the leaf case every card of G is
    connected, because each W-vertex is adjacent to x or y and x, y share K₂.
- Within the leaf, K₂ ∪ … ∪ K_k is a non-trivial module. I know of no reconstruction
  theorem for graphs with a module that would cover this (UNVERIFIED).

## Claim 15 and the half-swap control: correct; one unproven general assertion, which is true

- **Block computation.**
  - X₂₂ symmetric handles the diagonal term.
  - X₁₂P_{g₂} = X₁₂ and P_{g₂}X₂₁ = X₂₁ handle the cross terms; these come from
    (1, g₂) ∈ Γ.
  - Cospectrality also needs r_{A′} = r_{C′} for H. That holds because H is in NF with
    b = (g₁, g₂⁻¹), and I checked the cross term R₁₂ directly.
- **b ∉ SaS ∪ Sa⁻¹S.** I checked this by hand. S = {1, σ}, where σ swaps the copies. So
  SaS = {(g,g), σ(g,g)} and Sa⁻¹S = {(g⁻¹,g⁻¹), σ(g⁻¹,g⁻¹)}, and neither contains
  (g, g⁻¹).
- **Independent re-check** (`referee2_check.py` Part A):
  - `canon(G) == canon(H): False`;
  - common cards (multiset intersection of canonical cards) 2 of 26, and these are the
    x- and y-cards;
  - charpoly coefficient lists equal, matching polynomials equal, trees 103680 / 103680.
  - The script's greedy common-card count is exact, because isomorphism is an equivalence
    relation.
- **Spanning trees: asserted, not argued.** §6.4/§7 assert that tree counts are blind to the
  half-swap *in general*. Claim 15 does not cover τ, because the Laplacian diagonal depends
  on A and C. The assertion is nevertheless true. A spanning tree of G restricts to a
  spanning forest of J. With ε = 0,
  τ = Σ_F Σ_{j₀} |T_{j₀}∩A||T_{j₀}∩C| ∏_{j≠j₀}(|T_j∩A| + |T_j∩C|), and the ε = 1 term is
  ∏(|T_j∩A| + |T_j∩C|). Every factor is symmetric in (A, C) on each forest tree, and every
  forest tree lies in one component. So τ(G) = τ(H) for any half-swap, even without
  g₂C₂ = A₂.
- **Unproven heuristics stated as findings:**
  - "the cards separate G from H **iff** both (K_i; A_i, C_i) are distinguished from their
    reversal by subgraph counts of total size < |W|";
  - "a half-swap pair with equal decks **would need** a Kelly-achiral, non-achiral
    component" (§6.4, repeated in §8).

  Neither is argued. The control has no degree gap (δ = 2, and J has degrees 1–5), so its
  cards are unmarked. In general a card at z ∈ K₁ may match a card at w ∈ K₂ through
  K₁ − z ≅ K₂ − w-type coincidences. Read these as conjectural explanations.

## Shrikhande shadow-image counts: reproduced; one non-sequitur

- The table, the vertex-case span claim and the 6-vertex Kelly pattern all check by hand.
  - **Span claim.** I, A_J, 𝟙 and P₇ have values 320 / 280 / 272, so the span is
    4-dimensional.
  - **6-vertex pattern.** The pendants force c, c′ ∈ U. All 5 remaining edges must be
    present, so the count is 1 for "common neighbours adjacent" and 0 otherwise, with
    |Q| = 6 ≤ n − 1.
  - Walks of length ≤ 6 and the matching sums together realise the full 2-point shadow,
    since A^ℓ ∈ span{I, A, 𝟙} and m(J − u − v) takes 3 distinct values. So 10 of 12 is the
    true limit of 2-point data for C = edge.
- **Non-sequitur.** "The reason is structural: … dimension 4 …, while Γ has 12 symmetrised
  orbitals" does not explain the separation count. Four real functionals can separate 12
  classes. The dimension bound shows only that 2-point data cannot **linearly span** the 12
  orbital indicators. The 10 / 12 figure is a computed fact, not a consequence of
  dimension.

## The sharpened missing statement (§8)

- **Statement.** Connected K, A₁ ∈ Aut(K)·C₁, the ordered-coloured decks of (K; A₁, C₁)
  and (K; C₁, A₁) are equal ⇒ some automorphism exchanges A₁ and C₁.
- **Well-formed.** It is well-formed and true for |K| ≤ 2, so there is no n = 2-type
  degeneracy.
- **Failure direction: correct.** Let K be a failure and J = 2K with the same data. The
  cards at z ∈ K₁ of G and the cards at πz ∈ K₂ of H match through φ_z⁻¹, and vice versa
  with the global swap. So G and H have equal decks. A {x, y}-preserving isomorphism would
  give an exchanging automorphism of K; I checked all four cases of Aut K ≀ S₂ × swap. So
  G ≇ H once x and y are recognisable.
- **Not established: the claimed equivalence.**
  - (i) The converse, statement ⇒ "the k = 2 gap case is reconstructible", rests on the two
    unproven heuristics above. §9 item 2 itself lists it as future work, so §8 should not
    present it as *the* stopping point of N5.
  - (ii) The statement is implied by Part I's gap-class statement only for those (K, A₁)
    whose half-swap graph has the degree gap. The gap roughly needs
    2|A₁| + ε ≥ Δ(K) + 4, or 2|A₁| + ε ≤ (minimum J-degree) − 2. Padding by extra
    components inside A ∩ C would create a gap, but it destroys deck equality: the padded
    cards then compare (K; A, C) ⊔ (K; A, C) with (K; A, C) ⊔ (K; C, A).
  - (iii) So a failure of the statement is **not** a counterexample to the vertex
    reconstruction conjecture in general. "It follows from reconstruction of coloured
    graphs" is correct. It does not follow from vertex RC, and it may be strictly stronger
    than what the leaf needs.
- **Literature.** I know of no published "Kelly-achiral ⇒ achiral" statement for coloured
  graphs against their colour reversal (UNVERIFIED; Weinstein 1975 remains unread, as the
  notebook says).
- **§9 item 1.** "Aut(K) of odd order has no exchanging automorphism" is right: an odd-order
  γ that exchanges A ≠ C gives γ^{|γ|}A = C. "The pair (A₁, C₁) is exactly a pair-orbit
  datum" in Kocay's sense is loose. Kocay's pair-orbits are orbits of the partial
  permutations P on pairs of *vertices*; (A₁, C₁) is a pair of vertex *subsets* under
  Aut(K).

## Kocay 1984b against the paper

Every item the notebook lists in §6.1 matches the text:
- Def 2.2;
- Thm 3.1 and its proof, including the quoted "since p_i is one-to-one, and only u_i has no
  image under p_i";
- the paragraph after 3.1, where p_i|V′ ∈ Aut X[V′];
- the remark that Y is always infinite, made finite only by adjoining relators, with
  caveats when X[U] has edges;
- the pair-orbit remark before §4;
- Example 4.1: a path of length l ≥ 1, G = ⟨p⟩, K = 1, and "|V′| ≥ 6 (see [4] or [11])".

Thm 3.1's proof uses only injectivity, as the notebook says. Claim 12(b) gives its own
proof, so the citation is not load-bearing.

## Bottom line

I found no false mathematical claim in Part II. Concrete defects:
1. The §6.4 "iff" and "would need a Kelly-achiral non-achiral component" are unproven. The
   sharpened missing statement is a failure-direction obstruction, not an equivalent form
   of the k = 2 gap case, and its failure is not a vertex-RC counterexample without
   recognisability.
2. The §7 dimension argument explains non-generation (linear span), not the 10 / 12
   separation.
3. Tree-count blindness is asserted in general but only controlled. It is true, by the
   forest formula above.
4. The scope remark's witness family k·P_m cannot meet the leaf (hole-swapping). J = 3·co-P₅
   does meet the leaf's first three conjuncts with J card-rigid nowhere (n = 17), though
   with x and y similar.
