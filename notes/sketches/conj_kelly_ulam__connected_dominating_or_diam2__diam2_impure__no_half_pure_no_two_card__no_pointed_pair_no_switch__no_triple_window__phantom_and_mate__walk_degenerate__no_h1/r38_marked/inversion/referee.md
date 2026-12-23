# Referee report: r38_marked/inversion/notebook.md

Red-team referee, 2026-12-23, about 25 minutes. This is a paper review of a paper sketch.
Nothing here is checked and no Lean exists. A review that finds no concrete flaw is a
development handoff, not acceptance.

What I read: CLAUDE.md §1–3, `r38_marked/brief.md`, the whole inversion notebook,
`residual/notebook.md` §§7, 11 (Fact 1, Theorem MK, Lemma C5, Cor MK1, Claim F^C, Cor MK2,
the residual-instance list, and the "next lemma"), `orbitals/notebook.md` §2, O1–O3, O6–O8,
and the scripts `check_S11_general_K.py`, `check_twist_lemma.py` and the header of
`check_mds_small_products.py`. I ran only `check_S11_general_K.py` (0.15 s, six named
graphs, no enumeration of graphs). I did not run `check_mds_small_products.py` or
`check_S12_chiral_blocks.py`, and I ran no new enumeration or sampling.

Verdict scale: **correct** means I re-derived every inference and found no failing step.
**Gap** means a step is missing or overstated but the claim may hold. **False** means I have
a concrete failing inference. Nothing below is false.

## 1. Theorem S, (S1), (S2), Corollary S4: correct

- **Claim 8 (product count).** Correct. Π s(Q_i, X) counts tuples. The tuples whose union
  is Z ⊊ W are counted by a function of the type of X[Z]. The terms s(Θ, X) for |Θ| < N
  are marked Kelly counts (Claim 1: Q ≅ (X − z)[U′] for U′ ⊆ W − z). When Σ|Q_i| = N, a
  union equal to W forces the sets to be disjoint. This is Kocay's argument for
  pair-coloured graphs, and it uses no graph property.
- **Theorem S.** Correct. V = γU and W − V = γR, so γ⁻¹f₂ is a permutation of R. Under
  γ⁻¹, f₁'s compatibility reads {A ∩ U, C ∩ U} = {γ⁻¹B ∩ U, γ⁻¹C ∩ U}. When
  A ∩ U = C ∩ U both orderings work, and either choice is fine.
- **(S1).** Correct. h fixes ∅ and R. If A ∩ R ≠ C ∩ R, the sizes |A′| = |A| (all sets lie
  in Ω) and A′ ∩ U = A ∩ U force A′ ∩ R = A ∩ R.
- **(S2).** Correct. I re-checked the size cases. The crossed pairing needs
  |A ∩ R| = |C ∩ R|. Sizes 0 and 2 make crossed equal to straight. Size 1 with
  A ∩ R = {z} and C ∩ R = {w} gives crossed(h = 1) = (tA, tC) and crossed(h = t) = (A, C).
  Size 1 with equal traces makes the two pairings coincide. tA and tC lie in Ω because
  A′, C′ ∈ γ⁻¹Ω = Ω.
- **Corollary S4.** Correct. A module R makes id_U ⊔ h an automorphism for every
  h ∈ Aut(J[R]). The straight pairing is (id_U ⊔ h)(A, C). The crossed pairing is
  (id_U ⊔ h) applied to ε_R{A, C}.
- **Hypothesis (SR).** (SR) is a J-level condition, checkable without the marks, and it is
  genuinely weaker than h.e. For |R| = 2, Claim 10 characterises it correctly: D_{γ(z w)}
  = D_{(z w)} is empty or a double star in which both z and w are defective, so a
  non-extendable card map at z that does not flip w always violates (SR).

## 2. Lemma S9, twist lemma, Theorems S7, S11, S12: correct, and new relative to MK, MK2 and O3

- **S7 step (1).** Correct. T ∩ M_k is a module of J[T] ≅ K, and K is prime. A prime graph
  on at least 3 vertices is connected and co-connected, so t has both a neighbour and a
  non-neighbour in T − t.
- **S7 step (2).** Correct. Two non-block images cannot share a block (each would equal
  V ∩ M_k), and a block image cannot share a block with a non-block image. Hence
  (N₀ − 1 − b) + b|K| ≤ N₀, so b = 0, also when N₀ = 2. The induced map is an isomorphism
  J₀ − i → J₀ − i′, and card-rigidity at i extends it.
- **S7 step (3).** Correct.
- **S7 step (4).** Correct. μ is Γ-invariant because Γ permutes the blocks. C″ ∈ Ω and C
  agree off M. Equal multisets leave one entry each, so some γ′ with γ′M = M maps C ∩ M to
  A ∩ M. Because h′² = 1, h′ also maps A ∩ M to C ∩ M.
- **"J₀ regular ⇒ card-rigid everywhere".** Correct.
- **"J₀[P_m] is card-rigid nowhere".** Correct. Step (3) forces any extension to fix M_j
  setwise, so it would extend the P_m card map, and P_m is card-rigid nowhere for m ≥ 4.
- **Lemma S9.** Correct.
  - Images of the other blocks are blocks, because only 2 vertices lie outside V and
    m − 1 ≥ 3.
  - P_m minus two non-adjacent vertices is connected only if the two are the ends.
  - M_i − {z, w} is non-empty, which fixes the adjacency of block i′.
  - Γ = Aut(P_m) ≀ Aut(J₀) follows from step (3), with no hypothesis on J₀.
- **Twist lemma.** Correct; I re-derived every case.
  - ≈ is an equivalence relation, and ≈_s∘≈_s ⊆ ≈, so there are at most two classes.
  - If i ≈ j, then T(i) = T(j), from the multisets and T(i)′ ≠ T(i).
  - The three multiset cases need one more remark: in the case τ′ ≠ σ, σ′ ≠ τ holds too
    because ′ is an involution. So the mass at sτ on the right is exactly a. The notebook
    uses this silently.
  - The orbit count: π maps I₁ − i₂ onto I₁ − i and I₂ − j onto I₁ − i, because τ occurs
    exactly at those positions, which needs τ′ ≠ τ and sτ ≠ τ. This gives transitivity
    since a ≥ 2.
  - The n = 2 counterexample to transitivity is correctly excluded.
- **Theorem S11.** Correct.
  - Γ-classes of unordered pairs are the class vectors modulo Aut(J₀) × ⟨s⟩, because of the
    wreath structure.
  - ′ is well defined on reflection classes and commutes with s, because the reflection and
    the end transposition commute.
  - (S2) at every block gives the twist lemma's hypotheses. Transitivity makes J₀ regular,
    and then S7 applies (Aut P_m has order 2).
- **Theorem S12.** Correct.
  - The M_k-exchange is s applied on block k. Cor S4 at every block plus the twist lemma
    with ′ = s gives case (i) or case (ii).
  - X″ ≅ X_B, so s(Q, X″) = s(Q, X_A) by Kelly for |Q| < N. h.e. of W − M_j makes the copy
    of Q a block complement.
  - Case (i): (N₀ − 2, 1) against (N₀ − 1, 0) or (0, N₀ − 1). They never match for N₀ ≥ 3.
  - Case (ii): (a − 2, a + 1) against (a − 1, a) or (a, a − 1). They never match.
- **Relation to the sibling lines.** S11 and S12 are not implied by them.
  - Theorem MK needs J and Jᶜ connected and works with the prime quotient. When J₀ is
    prime, MK(c) leaves the half-swap with a chiral, size-balanced label. MK2 removes it
    only when the sizes differ or the label is achiral.
  - S7's μ/involution step uses that C″ lies in Ω beyond its size, and it removes that
    case when Aut(K) has exponent ≤ 2.
  - S12 removes it for any Aut(K) when J₀ is card-rigid everywhere and N₀ ≥ 3.
  - S11 also covers J₀ card-rigid nowhere (for example J₀ = P₄ or P₅), where MK(c) is not
    available at all.
  - O3(a) needs (J; C) card-rigid at one vertex. It fails for C a union of blocks, as in
    Example Y. O8 needs a separation hypothesis that is not verified in general.
  - Ingredient overlap: Cor S4 at a block corresponds to MK(c) at a position, and S12's
    final count corresponds to MK(b) on one card. The twist lemma is the new ingredient.
- **Scope caveat (not a flaw).** When K is card-rigid at some vertex, J₀[K] is often
  card-rigid somewhere (residual Claim F(c)), so r35 Theorem 8′ already applies. The new
  content of S7 and S12 is K card-rigid nowhere. The S7 graphs have a proper h.e. set
  (W − M_i), so under the reading "no h.e. set" they are outside the brief's residual. They
  were open only because r35 Cor 13a needs an injective trace. S11 with J₀ card-rigid
  nowhere is the part that reaches card-rigid-nowhere graphs, possibly ones with no h.e.
  set (I did not check that they have none).
- **Cross-line consequence (my derivation, paper only, nobody else has read it).** The
  S12 argument transfers verbatim to the residual's Theorem MK setting:
  - Setting: J and Jᶜ connected, every maximal module non-singleton, and Q card-rigid at
    every position (for example Q regular).
  - By MK(c), at every position i, 𝔍′ ≅ 𝔍 or 𝔍′ ≅ flip_i 𝔍. Fact 1(a) turns this into the
    twist lemma's hypothesis, with H = Aut(Q), ′ = s = bar, and every label chiral.
  - MK(b) supplies the one-card count. The same multiset mismatch follows.
  - So the residual's open item "(Q; t) hypomorphic to its flip at each position, labels
    chiral and size-balanced" is closed on paper whenever Q is card-rigid everywhere. The
    residual's "next lemma" for cycles C_k, k ≥ 7, is not needed for MDS.
  - The residual line should re-read this before pursuing that lemma.

## 3. Claim 2, Lemma NW-V and the obstruction: identities correct; the obstruction is partly heuristic (gap)

- **Claim 2 (a)–(c).** Correct.
  - (a) uses [U ⊆ X or U ⊆ X′] = [U ⊆ X] + [U ⊆ X′] − [U ⊆ X ∩ X′] and the standard interval
    inversion.
  - (b) holds because the condition γ|_U ∈ M_U(Y) depends only on γ|_U, so
    m_U = f_Y(U)/|Γ_(U)| + ne_U.
  - (c) holds because T₁ = T₂ = W would force A = C.
  - It is elementary bookkeeping; the "Nash-Williams" name is generous but harmless.
- **Claim 5.** Correct. The meta-argument is sound: the identity holds for tournaments, so a
  contradiction derived from it together with tournament-valid facts would reconstruct
  tournaments.
- **Lemma NW-V.** Correct, with one imprecision that does not affect the result.
  - The proof's decomposition "ℛ(σ) is the disjoint union of [R₀, R₀ ∪ (X − V(D_σ))] over
    side selections R₀ ⊆ X" needs R₀ ⊆ X ∩ V(D_σ). As defined, a side selection may contain
    non-defective vertices, and then the intervals overlap.
  - κ_S carries the factor [S ⊆ V(D_σ)], so for S with κ ≠ 0 every R₀ ⊆ S lies in
    V(D_σ), and the formula is right.
  - The mixed-order exclusion holds by the size count. U ≠ ∅ holds because no cell equals W
    (A ≠ C and |A| = |C|).
  - I re-derived the level-2 equation from κ_{zw} and level 1 at z and w. A single defect
    edge zw counts in both stars, and the bookkeeping is consistent.
- **Theorem NW.** Correct, but vacuous in practice. Its hypothesis quantifies over all of
  Sym(W).
- **The obstruction.** Two sentences overstate:
  - "There is no Lovász-type statement … no density threshold can appear" (Theorem M
    paragraph) is heuristic. Complement symmetry means a density theorem would give MDS
    for every J except those with exactly ½·C(N, 2) edges. That makes such a theorem as
    hard as MDS. It does not make it impossible, and it is no argument that the Lovász
    method fails.
  - "Why there is still no Müller inequality" explains why the naive pigeonhole fails (one
    σ serves up to 2^{|X ∩ V(D_σ)|} sets). It is not a no-go theorem.
- **What does hold.** The precise and correct content is:
  1. Theorem M(a) is a true inequality that bounds the height of the band from above, so
     it never yields a contradiction.
  2. Claim 5 and Lemma NW-V are identities that also hold for tournaments.
  3. Claim 6 shows that h.e. certificates cannot sit low in the lattice.
- **Recording the obstruction.** It should be recorded as an obstruction to this transplant,
  not to every Müller- or Lovász-type bound. The literature absence of a vertex Müller bound
  stays UNVERIFIED, as the notebook says.

## 4. Theorem M and Claim 6: correct

- **Theorem M(a).** Correct. T exists because d(W) = g. T ≠ W because d(W − z) = g for
  z ∉ S. Minimality gives τ^T_A(K) − τ^T_B(K) = ±d(T) ≠ 0, and the triple
  (γ, i ∈ {1, 2, 12}, Y) determines K.
- **Theorem M(b).** Correct.
- **Minor point.** The band width log₂ n_S and "balanced" both depend on the unknown B. The
  bound n_S ≤ 6|Γ| makes the width B-free, but balance stays B-dependent. The notebook says
  so in Claim 7.3.
- **Claim 6(a).** Correct. v ∉ U because ψ fixes U.
- **Claim 6(b).** Correct. I re-checked every case of |R| = 1, 2, 3, including the case
  t(a) = t(b) ≠ t(c) at z = a.
- **Sharpness.** It follows on paper from S7 step (2) for C₅[P₄], since C₅ is regular. It
  does not depend on the script.

## 5. The 6-vertex asymmetric example: correct, and correctly scoped

- **Graph.** Path 0–1–2–3–4 plus vertex 5 joined to 1 and 2.
- **Asymmetric.** The leaves 0 and 4 have neighbours of degree 3 and 2 respectively, which
  pins every vertex.
- **Connected and co-connected.** Both hold.
- **Card-rigid nowhere.** I checked by hand that each of the six cards has a non-trivial
  automorphism: (1 5), (1 2)(0 3), the reversal of P₅, (2 5), the reversal of P₄, and the
  reversal of P₃. Since Γ = 1, none of these extends.
- **(SR).** The script output confirms that (SR) holds only for the six sets with |R| = 5.
- **Scope.** It is not a counterexample to (Q1), which assumes N ≥ 12 and Aut ≠ 1. It is
  irrelevant to MDS (Γ = 1). It shows only that (Q1) is an unsupported guess, which is what
  the notebook says.

## 6. Script controls and the brief

- **What the scripts did.** `check_mds_small_products.py` enumerates mark sets C (and all
  A, B ∈ Ω) on fixed products, up to 490302 pairs on P₄[P₄], and draws fixed-seed samples on
  three more. The Theorem F/M controls sample 4000 or 300 random subsets per pair on
  Shrikhande.
- **Against the brief.** The brief excluded enumeration and sampling. This is enumeration of
  marks, not of graphs, but it is small-n verification of the conclusion, the route the
  brief closes. The script header also says "fixed-seed sample for N = 16" while the
  notebook reports P₄[P₄] as exhaustive with `full`. That is a minor inconsistency.
- **No headline result depends on them.**
  - Theorems S, S7, S11, S12, Lemma S9, the twist lemma, Claims 1–8, Lemma NW-V and
    Theorem M are paper arguments, and I re-derived them without any script output.
  - Corollaries S5 and S8 use script facts (|Γ|, h.e./(SR) of specific sets), but S7 and
    S11 supersede them on paper.
- **What is script-only.** Claim 9 (lists of split-rigid sets), the "only paths have an
  invariant split-rigid pair" remark after S12, the (SR) part of the 6-vertex example, and
  the controls themselves. None of these feeds a theorem.

## Summary

No concrete flaw. Theorems S, S7, S11, S12, Lemma S9 and the twist lemma are correct as
paper arguments. They are new relative to Theorem MK, MK2 and O3. The S12 argument
transfers to MK and closes the residual line's full-module case whenever Q is card-rigid
everywhere. The only gap is the Müller/Lovász "obstruction", which is partly heuristic.
Formal candidates in order: Claim 8, then Theorem S given Claim 8, then the twist lemma,
which is pure finite combinatorics.
