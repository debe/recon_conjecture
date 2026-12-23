# Referee report: r38_marked/orbitals/notebook.md

Status: a review of a **sketch**. Nothing here is checked. No claim below became a result
because of this review; "correct" means only "I found no failing inference".

## What I did

- I read the notebook in full, `r38_marked/brief.md`, CLAUDE.md §1–3, r35
  `double_coset/notebook.md` (Claims 3, 4, 5, 7, 8, Theorem 8′, Claims 9, 10 (N1–N5), 13,
  Cor 13a, Theorem 14), and `r38_marked/residual/notebook.md` (Example X, Part I, and Part II
  §6 items 4–5 and Cor MK1) together with its `referee.md` on Example X.
- I re-ran all four scripts. The outputs match the notebook word for word:
  - `check_example_x.py` for the three choices of C in the notebook. All three gave
    |Γ| = 320 by exhaustive automorphism enumeration, with no generated-subgroup caveat;
    S-orbits on W equal the equitable cells; the tree-polynomial reach is 4; the profiles
    separate the suborbits; and (J; C) is card-rigid at 10, 8 and 6 vertices while J is
    card-rigid at none.
  - `check_example_m.py`: (J; C) is card-rigid at {1, 2, 4} and J at {1, 2}; 1 of 5 cards
    match.
  - `check_reach.py`: the seven reach values; for the two-gadget graph, 25 discrete cells and
    reach 6.
  - `check_two_gadget.py`: 0 of 25 cards match.
- No enumeration or sampling. No desk, gate, git or borg commands were run.

## Verdicts by item

### O1: correct

The size argument also covers the degenerate case: A − z = C − z would force A = C, which
is excluded.

### O2 (a)–(d): correct

I checked each direction.
- In (a) the converse holds. If b = τaρ with τ ∈ 𝒦_C(z, v) and ρ ∈ 𝒦_C(b⁻¹v, a⁻¹z), then
  τA = τaρC = bC = B.
- In (b), σ⁻¹ ∈ 𝒦_C(b⁻¹v, z), as written in (d).
- (c) follows because σ = b⁻¹τa, ρ = τa and σ = b⁻¹τ are products with elements of Γ.

Remark on wording only: (b) does not itself use symmetric adjacency. What does is the
unordered pair, which comes from r35 Claim 2.

### O3: (a)–(c) correct; (d) correct in content, but the notebook's justification is incomplete

- **(a): correct.** In the fix case τ ∈ 𝒦_C(z, πz). In the swap case σ = b⁻¹τ ∈ 𝒦_C(z, b⁻¹πz).
  Rigidity is needed at the single vertex z and for all targets v, which the definition
  supplies. The hypothesis does not depend on A, B or π, so the conclusion holds for every B.
- **(b): correct.** Both cases check out, including the degenerate case B ∩ U = C ∩ U, where
  the pair is a singleton and f(B ∩ U) = A ∩ U′ = C ∩ U′. In case 2:
  - a⁻¹f maps C ∩ U to a⁻¹(A ∩ U′) = C ∩ a⁻¹U′;
  - s(B ∩ U) = a⁻¹C ∩ sU gives B ∩ U = s⁻¹a⁻¹C ∩ U;
  - injectivity on U then gives B = s⁻¹a⁻¹C.
  U = W − z is C-h.e. exactly when (J; C) is card-rigid at z, and A′ ↦ A′ − z is injective on
  d-sets.
- **(c): correct.** For u ∈ C − z, deg_{J−z}(u) lies in deg(C) iff u ≁ z, because there are
  no consecutive values. θ preserves card degrees and colours, so θ(N(z) − z) = N(v), and the
  extension τ lies in Γ by the criterion τN(z) = N(v).
- **Is O3(a) weaker than r35?** Yes, as a hypothesis. "J card-rigid at z" (Theorem 8′(iii),
  and the first clause of N5) implies "(J; C) card-rigid at z", because 𝒦_C(z, v) ⊆ 𝒦(z, v).
  The implication is strict:
  - Example M at vertex 4;
  - Example X, where J is card-rigid nowhere but (J; C) is card-rigid at 10 vertices
    (reproduced).

  It is *not* weaker than r35 Claim 8 itself. Claim 8's hypothesis is that one card map
  extends, and O3(a) is a sufficient condition for that hypothesis; its proof is Claim 8.
  It is also stronger than the sibling's "marked-card-rigid at z" (residual Part II §6
  items 2 and 4), which depends on A, B and π.

  So the chain is: J card-rigid ⇒ (J; C) card-rigid ⇒ marked-card-rigid. O3(a) is the
  middle link, and it is the strongest of the three that is a property of (J; C) alone.
- **(d): two steps are missing.**
  - *Inclusion N5′ ⊆ N5.* For the h.e. clause the notebook gives no argument. A one-line one
    exists. Let U be h.e. in r35's sense, and let U separate Ω. Let f : (J[U]; C ∩ U) →
    (J[U′]; C ∩ U′). Then f = γ|_U with γ ∈ Γ, so γC ∩ U′ = C ∩ U′. U′ = γU also separates Ω,
    because Ω is Γ-invariant. Hence γC = C and γ ∈ S, so U is C-h.e. and separating.
  - *Strictness.* The notebook claims it, yet §5 item 7 says "h.e. sets not examined", so it
    is unsupported as written. It is true for Example X, by the following argument:
    - Let U ⊊ W meet a copy Pᵢ of P₄ in a non-empty proper subset T. Every such T has an
      isomorphism P₄[T] → P₄[T′] that is neither the identity nor the reversal on T.
      Examples: a point goes to a point outside its {p, 3 − p} orbit, an edge {0,1} goes to
      {1,2}, and {0,1,2} goes to itself by 0 ↔ 2.
    - Since Pᵢ is a module, this map extended by the identity is an isomorphism
      J[U] → J[U′].
    - Any automorphism agreeing with it maps Pᵢ to Pᵢ, so it acts on Pᵢ as the identity or
      the reversal. That is a contradiction, so the map does not extend.
    - Hence every h.e. set of C₅[P₄] is a union of whole copies.
    - By the sibling's output ("trace off copy i injective on Ω: False" for all i), no proper
      union of copies separates Ω.

    So Example X lies in N5 \ N5′, and the strictness claim holds, but only with this added
    argument.

### O4, Example M: correct, reproduced

- Γ = ⟨(12), (34)⟩ and S = 1.
- τ = (13)(24), with τA = B, τC = C and τ ∉ Γ.
- σ = b⁻¹τa = (13)(24), which I computed by hand.
- Only 1 of 5 cards match, so this is a single-card mixing example, not an equal-deck pair.
  The notebook says exactly that.

The **fusion form is correct**. Under "J − z ≅ J − v ⇒ v ∈ Γz", the deck splits by Γ-orbits.
The number of cards in Γz of class 𝒯 is |Γz|·|X ∩ 𝒯|/|X|, and z's membership is recovered
from the set sizes.

### O6 (Theorem H): correct, all of (a)–(d)

- **(a)** The swap count equals t_Q + t_Q̄ when Q ≇ Q̄, and t_Q = τ_Q/2 when Q ≅ Q̄; the
  degenerate pair P ∩ U = R ∩ U forces Q ≅ Q̄. Kelly's double count, (|W| − q)·s = Σ_z s(card z)
  for q ≤ |W| − 1, needs only the iso-invariance of the swap count in each marked card.
- **(b)**
  - Grouping pairs (U, U′) by their union gives t_Q t_Q′ = Σ_R c^R_{Q,Q′} t_R, with
    |R| ≤ |Q| + |Q′|.
  - Re-indexing R ↦ R̄ is a bijection on classes, and c^{R̄}_{Q̄,Q̄′} = c^R_{Q,Q′}. Together
    these give t_Q̄ t_Q̄′ = Σ_R c^R t_R̄.
  - Hence t_Q t_Q′ + t_Q̄ t_Q̄′ = Σ_R c^R τ_R. This is deck-determined when
    |Q| + |Q′| ≤ |W| − 1.
  - The identity δ_Q δ_Q′ = 2(t_Q t_Q′ + t_Q̄ t_Q̄′) − τ_Q τ_Q′ checks by expansion.
- **(c)** Since 2k₀ ≤ |W| − 1, the δ-vectors indexed by Q with |Q| ≤ k₀ have equal outer
  products, and xxᵀ = yyᵀ ⇒ y = ±x. ε is global, and it is arbitrary when δ = 0.
- **(d)** Divide by δ_{Q₀}(P, R) ≠ 0, using δ_{Q₀}(P′, R′) = εδ_{Q₀}(P, R) from (c); this needs
  q₀ ≤ k₀.
- **Application.**
  - (J; C, A) ≅ (J; A*, C) via a⁻¹.
  - (J; gC, C) ≅ (J; hC, C) iff h ∈ SgS, because isomorphisms J → J are automorphisms.
  - No group and no symmetric adjacency are used, as claimed.
- **Lean advice for the proposed candidate.**
  - State it for arbitrary P, R, P′, R′ : Finset V, with the existential ε outside the
    ∀ Q.
  - Count **labelled induced coloured embeddings** Fin q ↪ V instead of subsets up to
    isomorphism. They are |Aut Q|·t_Q, and Aut Q = Aut Q̄, so the sign argument is unchanged.
  - The product formula then becomes "sum over identification patterns of Fin q ⊔ Fin q′".
    It needs no isomorphism classes, and colour exchange acts on it on the nose.
  - Kelly's identity becomes Σ_z emb(Q, card z) = (n − q)·emb(Q, J).

### O7 Proposition W: (a) and (c) correct; (b) correct, but the scope remark is overstated

- **(a), (c)**
  - P_aΦ_C = Φ_A, and s(a⁻¹) = ⟨Φ_C, Φ′_A⟩ because P_a is orthogonal.
  - Pairs with root images equal and union U have size ≤ i + j − 1, and their count is a
    function of the ordered class of (J[U]; A ∩ U, C ∩ U).
  - Then apply O6(a) for i + j ≤ |W|, and O6(c) for i + j − 1 ≤ k₀.
- **(b)**
  - A_J^ℓ 1_C is a rooted-tree hom count, hence a combination of exact-marking induced
    embedding counts of no larger size: through quotients, then supergraphs, then summing
    over marks.
  - s(g⁻¹) = s(g) holds by symmetry of A_J and P_g A_J = A_J P_g. So the walk identity holds
    for ℓ ≤ |W| − 2.
  - The Vandermonde step is right in both cases. In the simple-spectrum case, P_g fixes 𝟙,
    so it acts by +1 on any eigenline not orthogonal to 𝟙, and c_{μ₀} = 0.
- **Gap, in scope only.** §1 says "Tutte 1979 is no longer needed for r35 Claim 5", and §5
  item 5 says "r35 Claim 5 follows from Kelly's lemma alone". Both overstate. r35 Claim 5 is
  stated under NF with φ(G) = φ(H), without the degree gap. O7(b) needs equal **marked**
  decks, which r35 obtains only under the gap (Claim 7; r35 itself says "Without the gap I
  have no argument"). O7(b) replaces Claim 5 inside MDS/the gap class only.

### O8 Theorem G: correct, (a)–(f)

- **(a)** This is O7(c) with i = 1, j = k ≤ k₀.
- **(b)** It follows immediately from (a).
- **(c)** All three bullets follow from 1_B − 1_{a^εC} ∈ (ℝ^W)^S when S is normal, and from the
  profile definition otherwise. The standing hypothesis (ℝ^W)^S ⊆ 𝒦₁^{(k₀)}(C) is stated.
- **(d)** Take u = 1_Θ, u′ = 1_Θ′ with 2i − 1 ≤ k₀.
- **(e)** S preserves the cells; and 𝔉_k ⊆ 𝒦₁^{(k)}.
- **(f)** Self-paired [a] gives A* = sA, and the S-fixed u′ absorb s.
  - Both [a] and [b] must be assumed self-paired. From [a] alone, O6(b) gives δ_Q(B, C) = 0
    only for |Q| ≤ k₀. So "every B" with K = |W| − 1 needs all classes self-paired, as in C_m.
  - The equality of the least q₀ on both sides holds by O6(b) with Q = Q′, for |Q| ≤ k₀.
- **Wording.** §5 item 4 writes "S normal (Γ regular on Ω)". It should read "Γ/S regular on
  Ω", as O8(c) itself says.

### Example X under O3 and O8: correct; "Example X is closed" is a correct sketch-level consequence, but it is not new

`check_example_x.py` computes exactly what is needed.
- **Γ.** It finds the full Aut(J) by exhaustive isomorphism enumeration: 320.
- **S-orbits.** It finds S, and that the S-orbits on W are the 16 equitable cells.
- **Tree polynomials.** It computes a spanning set of tree polynomials of size ≤ k. It omits
  the products 1_C ∘ Φ with |Φ| = k, which can only *under*-count the span, so this is the
  conservative direction. dim = 16 at k = 4.
  - Since 𝔉₄ ⊆ 𝒦₁^{(4)}(C) ⊆ (ℝ^W)^S, which has dimension 16, we get 𝔉₄ = (ℝ^W)^S.
  - Hence "𝔉₄ separates the suborbits" is exactly "distinct S-orbits on Ω have distinct
    profiles over S-orbits on W". That gives 40 = 40, and 4 ≤ k₀ = 9.
- **Rigidity.** `rigid()` enumerates **all** coloured card isomorphisms and checks
  extension; the degree and colour pre-filters are sound. So O3(a) applies at 10 vertices.

Both criteria hold for all three choices of C.

The closure of G(A, C, 0) also needs r35 Claim 7 (Consequence), with the gap δ = 6 and
W-degrees 9–12. That comes from the sibling's `check_c5p4.py`; `check_example_x.py` does not
compute G, the gap or the diameters. With it, "G(A, C, 0) is reconstructible" is a correct
sketch-level consequence.

**Citation error.** Lines 259 ("the sibling's claims do not close it") and 403 ("left open
there") are stale. The sibling's Part II, Corollary MK1 (residual notebook lines 596–609),
already decides Example X by a structural argument. The orbitals line gives a second,
independent route that is easier to check. It does not close an open instance.

### O9 Theorem D: correct; (a) cites the wrong source

- **(a)** Correct.
  - Every off-diagonal pair lies in one of the two classes, and A and B lie in different ones
    with |C ∩ A| = |C ∩ B|. So TᵀT = (d − λ)I + λ𝟙𝟙ᵀ is positive definite.
  - The cited r35 Claim 4 is a statement about G and H decks under NF. In the MDS setting the
    right source is O6(a) with a one-vertex Q carrying both colours.
- **(b)** Correct. c_μ ≥ 0 because TᵀP_μT is positive semidefinite on U₀.
- **(c)** Correct. |Ω| ≥ 4 because |Ω| ≤ 3 has one class (r35 Cor 4a), so the multiplicity
  is ≥ 3.
- **Dimension count.** Correct: real 1, complex m², quaternionic m(2m − 1), with no solution
  for a contribution of 2 from one constituent.
- **(d)** Correct. With two self-paired classes, Ω − {C} = S·A ⊔ S·B.
- **Gelfand Remark.** Correct.
  - Symmetric elements of a commutative End_Γ(ℝ^Ω) are real combinations of the E_i,
    including on complex-type constituents.
  - T injective gives Σ_μ c_{μ,i} > 0 for every i.
  - The symmetrised-orbital indicator is a combination of the E_i, so A ∈ [b].

### O10: (a), (b), (e) correct; (c) and (d) as flagged

- **(a)** Correct. Both inclusions hold, with "coarsest" used for 𝔉(C) ⊇ Func(𝒬_C).
- **(c)** The phrase "do not separate once |C| ≥ 2" rests on r35 §7, which I did not verify.
- **(d)** Dell–Grohe–Rattan is cited at abstract level, and the notebook says so.

### §4 sanity tests, O11 table, §5 stopping point: correct

- The equivalence of the "missing statement" with MDS holds. For ε = −1,
  (J; {a⁻¹C, C}) ≅ (J; {C, aC}) via a, so the deck hypothesis transfers and [a⁻¹] = [a].
- The half-swap remark after O8 is a remark, not a claim. It is consistent with
  P_a + P_{a⁻¹} = P_b + P_{b⁻¹}.

## Summary

I found no false step. All claims are correct as paper arguments, with these
qualifications:
1. **O3(d) is incomplete.**
   - The inclusion N5′ ⊆ N5 needs the argument that an h.e. separating set is a C-h.e.
     separating set.
   - Strictness was asserted although h.e. sets were not examined.
   - I supply both arguments above. Example X is in N5 \ N5′.
2. **O7(b) is overstated in §1 and §5.** It replaces r35 Claim 5 only under equal marked decks,
   that is, in the gap class.
3. **Example X is mis-cited as open.** The sibling's Cor MK1 already decides it.
4. **O9(a) cites r35 Claim 4.** It should cite O6(a).

O6 is sound and group-free. It is a reasonable Lean candidate, and I recommend stating it
with labelled embedding counts. A review with no flaw found is a development handoff, not
acceptance.
