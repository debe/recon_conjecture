# Referee report: r35b line C, double-coset detection (`notebook.md`)

Red-team referee, 2026-12-22. This is a paper review of a **sketch**. Nothing here is
checked, and a review that finds no flaw is not mathematical acceptance.

Scope: CLAUDE.md §1–3, `r35_plan/research_brief.md`, `notebook.md`, and both control
scripts. I re-ran both scripts and got the output the notebook reports:
- `check_schur_c6.py`: `rA==rC True`, `formula True`, and matching rows 1/11/35/32/4, the
  same on both sides.
- `check_shrikhande.py`: walk counts equal up to ℓ = 11, common-neighbour pairs
  non-adjacent and adjacent, `cospectral: True`, `pm: 272 280`.

I added one hand-named control, `referee_check_holt.py`: the Holt graph, built from its
standard Z9×Z3 description and checked by computing all of its automorphisms. It is not
an enumeration. There was no graph enumeration or sampling. I did not run desk, gate, git
or borg.

## Verdict per claim

**Claim 1 (hole-swapping dichotomy): correct.**
- (a) θ|_W ∈ Aut(J), and θ(N_{G−x}(y)) = N_{G−y}(x) gives θC = A. The converse is
  immediate.
- (b) Every card map is θ∘s with s ∈ Aut(G−x), so a hole-swapping map exists iff
  θ⁻¹(x) ∈ Aut(G−x)·y.

**Claim 2 (classification, SaS versus Sa⁻¹S): correct.**
- Fixing case: γC = C and γaC = bC. This holds iff γ ∈ S and b ∈ γaS, so b ∈ SaS.
  Conversely, b = s₁as₂ works with γ = s₁.
- Exchange case: γaC = C and γC = bC. This holds iff γ ∈ Sa⁻¹ ∩ bS, so b ∈ Sa⁻¹S.
  Conversely, b = s₁a⁻¹s₂ works with γ = s₁a⁻¹.
- The only symmetric-adjacency input is that the bit ε of the pair xy survives the
  exchange. In a digraph the in- and out-neighbourhoods would swap harmlessly; only the
  x–y arc reverses. So the tournament remark is right: the two classes differ only in the
  arc xy.
- Caveat paragraph: correct. A map that moves {x, y} pulls the pair back to a second pair
  {x′, y′}. If α ∈ Aut(G) sent {x, y} to {x′, y′}, then ψα would preserve the pair, which
  contradicts b ∉ SaS ∪ Sa⁻¹S.

**Claim 3 (pair-anchored Kelly counts): correct.**
- The cancellation uses that H − x and G − x are equal, not just isomorphic. The rest is
  Kelly's lemma with |Q| ≤ n − 1.
- Wording slip: "The deck enters here and only here" is false for the notebook as a
  whole. Claims 5, 6 and 7 use T1, T2, Kelly for matchings, and the degree sequence.

**Claim 4 (|A ∩ C| is invariant; non-twinness transfers): correct.**
- With |U| = 1, G[{x, y, u}] has ε + [u∈A] + [u∈C] edges. Graphs on 3 vertices are
  determined by their edge count, and ε is common to G and H in NF. This needs n − 1 ≥ 3,
  that is n ≥ 4, which is stated.
- If B = C, then |A ∩ C| = d = |A|, so A = C.
- "Deck invariant" here means invariant relative to the fixed NF labelling (J, C, ε) on
  both sides. That is exactly what is assumed; by the Claim 2 caveat it is not an invariant
  of G alone.
- Cor 4a holds: for |Ω| = 3, transitivity on Ω gives transitivity on 2-subsets, which are
  the complements of points. Cor 4b holds.

**Claim 5 (spectral shadow): correct.**
- Schur complement, with the order x, y, W: the off-diagonal entries are
  −ε − 1_Aᵀ R 1_C and −ε − 1_Cᵀ R 1_A. These are equal because R = (λ − A_J)⁻¹ is
  symmetric, which is the symmetric-adjacency step.
- r_A = r_C because P_aᵀ R P_a = R.
- Since φ(J) ≠ 0, the squares agree in ℝ((λ⁻¹)). The coefficients are non-negative (ε ≥ 0
  and walk counts), so the minus root forces both series to vanish.
- The control confirms the factorisation exactly (sympy) on C6.
- The spectral-projection reformulation is right (Vandermonde over distinct μ).
- Cor 5a is right, and the notebook itself notes a²C = C. This forces a ∈ Sa⁻¹S, so the
  class contains only similar pairs.
- Hecke reading: the formula w_{μ,i} = |P_μ P_i 1_C|² is right but not proved in the
  notebook. Over a Gelfand pair, an S-fixed vector of the isotypic component ρ_i^{m_i} has
  the form e ⊗ c, which gives ⟨w, gw⟩ = |w|² ω_i(g).
- Remark 5c is right in substance. Words containing the all-ones matrix factor into terms
  that are constant on Ω, and the sign selection still works for t ≥ 0.

Citation:
- T1 is W. T. Tutte, *All the king's horses. A guide to reconstruction*, in J. A. Bondy and
  U. S. R. Murty (eds.), *Graph Theory and Related Topics* (Proc. Waterloo 1977), Academic
  Press, New York, 1979, pp. 15–33.
- The notebook gives only the short title. Its reading level is honest: the statement was
  read in Thatte 2005 Cor 5.2, and Tutte's own text was not read. The full reference
  should be copied from `algebraic_methods.md` A3.
- Escape (ii) says "the characteristic polynomial is not deck-determined for tournaments".
  For tournaments this rests only on the repository's own n = 5 computation
  (`algebraic_methods.md` line 31), not on literature. For 3-graphs it rests on
  Cooper–Okur, which is secondary here. The notebook states it as fact; it should carry
  that reading level.

**Example E / Shrikhande control: correct, and reproduced.**
- Cay(ℤ4², {±(1,0), ±(0,1), ±(1,1)}) is the Shrikhande graph, srg(16,6,2,2).
- (2,0) and (1,2) are both non-neighbours of (0,0). Their common-neighbour pairs are
  {(1,0),(3,0)}, which is non-adjacent (antipodal on the neighbour hexagon), and
  {(0,1),(1,1)}, which is adjacent. So no automorphism maps one pair to the other.
- Cospectrality is exact, not only numerical. In an SRG, (A^ℓ)_{uv} depends only on
  whether u = v, u ~ v or u ≁ v, so q_{A,C} = q_{B,C} and Claim 5's formula gives
  φ(G) = φ(H).
- The script's `allclose` agrees. Perfect matchings: 272 versus 280. The pendant edges are
  forced, so these are m₇ of the two 14-vertex graphs J − c − c₁ and J − c − c₂.
- n = 18 is even, so non-hypomorphy needs T2 (perfect matchings, Tutte 1979, secondary
  here) or Theorem 8′. Both are stated.
- Note: in E, x and y are **similar** in G. The map u ↦ (2,0) − u swaps (0,0) and (2,0).
  So E tests the shadow, not a pseudo-similar pair.
- Unverified side remark: "End_Γ(ℂW) has dimension 4". My count of stabiliser orbits
  (1 + 6 + 6 + 3) is consistent with it, but I did not compute the group.

**Claim 6 (matching shadow): correct.**
- The split by the edges at x and y is exhaustive and disjoint. The single-edge sums are
  constant on Ω.
- m_j(G) = m_j(H) holds by Kelly when 2j ≤ n − 1 and by T2 when 2j = n.

**Claim 7 (the degree gap forces NF and marks the cards): correct for graphs.**
- Each step checks:
  - Exactly two vertices have degree δ in H.
  - The cards with |E| − δ edges are the two copies of F.
  - Deleting a vertex lowers every other degree by at most 1, so in a card the only
    vertices with degree in {δ−1, δ} are the surviving hole or holes.
  - ρ(y′) = y and the bit x′y′ equals ε, then ψ(x) = y and ψ|_W ∈ Γ with ψB = C.
- Remark 7d is correct. The "Consequence" (an exact reduction to marked cards) is correct
  in both directions:
  - the W-cards can only match W-cards, since their edge counts differ;
  - marked isomorphisms and card isomorphisms correspond;
  - by 7(c), every isomorphism G → H preserves {x, y}.
- Escape-analysis slip: "For 3-graphs the step holds" is true only of "the card at v has
  |E| − deg v edges". The marking argument also uses "deleting one vertex lowers each
  degree by ≤ 1". That fails for 3-graphs, where the drop is a codegree of up to n − 2. So
  3-graphs already escape Claim 7 as written; a wider gap would repair it. This does not
  affect the graph argument.

**Claim 8: correct.**
- Since |A − z| = d − [z∈A] and |B − v| = d − [v∈B] with |A| = |B| = d, we get
  [z∈A] = [v∈B], so γA = B. The exchange case is the same. Then apply Claim 2.

**Theorem 8′: correct, but hypothesis (i) is idle. The theorem is a recognisable-neighbourhood
lemma, not a result about repeated cards.**
- Definition of card-rigid at z: every isomorphism φ : J − z → J − v, for v ∈ V(J), extends
  to an automorphism α with α(z) = v. Equivalently φ(N_J(z)) = N_J(v).
- For r-regular J this holds, because in J − z the vertices of degree r − 1 are exactly
  N_J(z). This is correct.
- The proof is correct: Claim 7(a), then G − z matched to some H − v with v ∈ W, then 7(b),
  then (iii), then Claim 8.

The concrete weakness is that the same conclusion holds **without (i)** and without NF,
Claim 2 or Claim 8. The direct argument:
1. Let X = {x, y} be the two vertices of degree δ, with the gap, and let H be a hypomorph.
   Its two degree-δ vertices X′ and its gap are forced by the degree sequence.
2. Match the card G − x with a degree-δ card of H. The unique gap-degree vertex goes to the
   unique gap-degree vertex, so J ≅ J′ := H − X′. Fix τ : J′ → J.
3. Match G − z with H − v for v ∉ X′. The card map θ sends X to X′ by card degrees.
4. τθ|_{J−z} extends by card-rigidity, so θ(N_J(z)) = N_{J′}(v).
5. For h ∈ X: z ~ h iff deg_{G−z}(h) = δ − 1 iff v ~ θh.
6. So θ ∪ {z ↦ v} is an isomorphism G → H.

Consequences:
- The repeated card G − x ≅ G − y plays no role. Theorem 8′ is the Kelly regular-graph
  mechanism, the same as Kocay 1984a Lemma 1.5: the deleted vertex's neighbourhood can be
  read off its card, which the notebook itself calls the model.
- It says nothing about the case where the double coset is actually at stake, namely J
  card-rigid nowhere (N5).
- It should not be presented as coverage of the repeated-card problem.

Nonempty and non-trivial:
- Example E is in the class, but there x and y are similar.
- The class also contains a pseudo-similar non-twin instance. Take J to be the Holt graph
  (27 vertices, 4-regular), put a pendant x at v and a pendant y at u for an edge uv.
- `referee_check_holt.py` computes |Aut| = 54, a single vertex orbit, a single edge orbit,
  and no automorphism that reverses an edge. So G − x ≅ G − y, x and y are not similar
  (any automorphism of G preserves {x, y} and would have to swap u and v), and the degree
  gap holds (degrees 1 against 4 and 5).

Known?
- Kocay 1984a's setting, per the digest (B1, `card_maps_beyond_counts.md` §1.1), is
  different. There G is near-regular with two non-adjacent low vertices, and G = Γ − uv.
  So 8′ is not literally Kocay's theorem.
- The underlying principle is folklore. Where it is stated, for example in Bondy's manual,
  is UNVERIFIED: I did not open it.

**Claim 9: (a) correct but tautological; (b) a gap; (c) correct.**
- (a): a D1 element determines the Γ-orbit of (z, {A, C}), because adding z back is forced
  by sizes. That is the symmetrised double coset by definition. The Mackey sentence is
  decoration.
- (b): "D2 = D1 at z **iff** J is card-rigid at z". Only "if" is argued. "Only if" needs, for
  a non-extending φ, a colouring pair from Ω that φ identifies but Γ does not. No such pair
  is produced, and none need exist among Ω-colourings.
- The conclusion "no property of the pair (Γ, S) alone can decide detection" is unsupported
  as a statement. No two J with the same (Γ, S, Ω) action and different detection are
  given. Keep it as a heuristic.
- The transposition of Kocay's edge-orbit criterion is correct: {C, a^jC} lies in the
  ⟨a⟩-orbit of {C, aC} iff j ≡ ±1. The reading of Kocay's Thms 2.3/3.1 is secondary.

**Claim 10: correct.**
- N1: aC ≠ C, since aC = C would force bC = C and b ∈ S.
- N2 and N3 follow from Claims 5 and 6.
- In N4, preserving {x, y} forces v ∈ W.
- In N5, non-extension of φ_z is equivalent to φ_z(N_J(z)) ≠ N_J(v).
- The McKay remark is right: |V(J)| ≤ 11.

**§2.9 descent: correct.**
- The open path y → θy → … → θ^l y = x of the partial injection θ shortens by one at each
  deletion of θ⁻¹(x).
- The descent preserves neither non-twinness nor any link to H, and the notebook says the
  second.

## Escape analysis

- **Tournaments.** The analysis is correct at three named steps:
  - Claim 2: the xy arc reverses under the exchange.
  - Claim 5: M is not symmetric. T1's failure for tournaments is a repository computation
    only.
  - Claim 7: the score of the hole cannot be read from its card.
- A further point, in the notebook's favour: in NF, |B| = |C| = |A| even for tournaments.
  So Claim 8 would go through there, and Claim 2 is the true tournament escape for the
  double-coset question.
- **3-uniform hypergraphs.** The named steps are correct: D in Claim 2, T1 in Claim 5, and
  the link problem in Claim 8. The analysis is incomplete because Claim 7's marking already
  fails, as noted under Claim 7.

## Missing statement

It is correct and honest.
- Under the gap, it is exactly the marked-card criterion of Claim 7, quantified over all
  (J, C, ε, A ≠ C, B ∈ Ω). The twin case A = C is covered by Claim 4.
- The notebook itself says it is the reconstruction conjecture for the gap class. It is a
  restatement, not a reduction to something smaller.
- The gapless case is honestly declared to have no route.
- No hypothesis of the frozen leaf is used, and the notebook says so.
- In view of the Theorem 8′ remark, the live part is precisely the gap class with J
  card-rigid nowhere, which N5 already isolates.

## Bottom line

I found no false claim. The concrete defects:
1. Theorem 8′'s hypothesis (i) is idle. The theorem is a standard recognisable-neighbourhood
   argument and covers nothing specific to repeated cards.
2. Claim 9(b)'s "only if" is not proved, and the "no (Γ, S) property decides" conclusion is
   unsupported.
3. The 3-graph escape is misplaced: Claim 7's marking already fails there.
4. Reading levels: "charpoly not deck-determined for tournaments" rests on a repository
   computation; the Tutte citation is incomplete in the notebook; the Hecke weight formula
   is unproved.
5. Example E is a similar-pair example. The Holt construction above gives a pseudo-similar
   member of 8′'s class.
