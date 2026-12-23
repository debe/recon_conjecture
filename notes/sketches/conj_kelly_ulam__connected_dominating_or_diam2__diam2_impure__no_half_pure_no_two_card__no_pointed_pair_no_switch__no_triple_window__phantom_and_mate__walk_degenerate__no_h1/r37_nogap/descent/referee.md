# Referee report: r37_nogap/descent/notebook.md

Status: **sketch review**. This report is not a result, nothing in it is checked, and it does
not close any part of the frozen leaf. I read CLAUDE.md sections 1-3, `r37_nogap/brief.md`,
the whole notebook and the four scripts. I read the leaf's Lean statement through
`desk.py status` and checked the two conjuncts that Claim 13 uses symbol by symbol. From round
35 I re-read Lemma T, Corollary 10a and the twin analysis (`open_pair_orbits/notebook.md`
sections 6 and 10, and its referee_2), and the NF definition and Claims 1, 3 and 4
(`double_coset/notebook.md`). I could not open the Kirkpatrick-Klawe-Corneil report, so
Claim 14 is checked only against the digest (`notes/literature/r35_repeated_card_sources.md`
A4). I ran no enumeration and no sampling.

**Controls reproduced.** I re-ran all four scripts, and their output matches section 5 word
for word:
- pendant tower, n = 25: the J-pairs are {c1,c2}, {c1,c4}, {c3,c4}. Families III and IV have
  twins and a different deck (WL-hash), and I and II are isomorphic to G;
- diam-2 tower, n = 30: G and its complement have diameter 2, |Aut G| = |Aut F| = |Aut J| = 1,
  and there are no twins. The pair (a0, b5) has a unique 2-card with trivial automorphism
  group;
- card-rigid check: in both towers the only removal-similar pair is {c1, c3}, and (ii) has
  no violation;
- spectral check: in the pendant tower all 23 eigenvalues are simple. In the diam-2 tower 2
  of the 9 eigenvalues in the support are multiple. The Desnanot-Jacobi squares hold
  exactly.

The scripts' isomorphism tests are exact: networkx VF2, after an invariant prefilter.

## Verdicts by claim

**Claim 1 (tower): correct.**
- p restricted to V' is an automorphism of X, and N(c_i) ∩ V' = p^{i-1} C_0 for i = 1..L,
  because θ is defined on c_1..c_{L-1}.
- Adjacency on the cycle depends only on j - i. D need not be symmetric under k -> L - k,
  and the notebook does not claim that it is.
- (a), (b) and (c) are correct. In (c) the three complements {c_{L-1},c_L}, {c_1,c_L},
  {c_1,c_2} are distinct when L >= 3.
- The remark on C_n is correct: a reflection gives L = 2 and a rotation gives L = n.

**Claim 2 (depth): correct, but it has no content.**
- (a) and (b) hold by definition: depth is a function of the multiset of card types, so it is
  a deck invariant by construction. It is "strictly decreasing" only in the sense that the
  max runs over repeated cards.
- (c) holds by the chain G_{j+1} ⊃ G_j, j = 1..L-1, which gives depth >= (L-1) + depth(G_1).
- (d) is correct: F' - θ⁻¹x ≅ F' - y forces θ⁻¹x = y, a non-trivial automorphism produces two
  isomorphic cards, and Stab_Γ(C) extends to Aut(F') by fixing y.
- Depth bounds L but carries no information about H beyond the deck.

**Claim 3 (obstruction; D1/D2/D3): correct as a meta-remark, not a theorem.**
- The observation is right for the naive scheme. P(k-1) applied to a card of G gives nothing,
  because H has the same cards.
- But "in the step the only graphs on n - 1 vertices are the cards" is a property of that
  scheme, not a fact. An induction could apply P(k-1) to auxiliary graphs built from G and H.
  Claim 3 therefore excludes only Kelly-type steps.
- The split into D1, D2, D3 is sound. With (a'', y'') normalised by Aut(F), D1+D2+D3 give
  N' = σ-image of N.
- D3 as worded ("agrees with θ up to automorphisms that extend to F") amounts to
  q ∈ π·Stab_{Aut(F-a)}(N_F(a)). That is (R) for the actual q, so "D3 under (R)" is
  tautological in families I and II.
- The indexing is inconsistent. Claim 3 calls the base "l = 1", while Proposition 11 and the
  Outcome put the base at L = 2. The l of Claim 3 appears to be depth ≈ L - 1. Cosmetic.

**Claim 4: correct.**
- (b): Σ_{z∈Z} deg_𝒥 z = 2e_ZZ + e_Z0, and s = e_ZZ + e_Z0 + e_00, with s a Kelly count
  (n - 2 < n).
- (c): θ maps N_𝒥(x) onto N_𝒥(y).
- The remark on the switch is correct.

**Claim 5: correct.**
- (a): if e_ZZ(H) = 0, then e_00(G) = e_ZZ(G) + e_00(H) >= 1. For m = 2, e_00 = 0 iff
  s = 2j_F - 1.
- (b): the bit comes from the edge count, which needs n >= 3. The notebook fixes n >= 4 in
  section 2, and this is what excludes the n = 2 failure (K2 vs 2K1 would otherwise satisfy
  Theorem 10's hypotheses vacuously).
- (c): the orbit correspondence holds, i_a = θ restricted to F - a gives M_a = A, and
  Γ·A = Γ·C iff a ~ y in F.
- (d) is correct.
- (e) is correct: Desnanot-Jacobi with symmetric minors, then the matching bound
  m·j_F <= Σ m_T j_T over square-compatible T. In the pendant control every card containing
  J is square-compatible with F, so (e) adds nothing beyond e_00 = 0 there. That is fine, and
  it is not claimed otherwise.

**Claim 6: correct.**
- 𝓜_J(F) = Γ·C, and G(A', C') ≅ G(gA', C).
- "J occurs once" does imply j_F = 1 and e_00 = 0.
- The inheritance of round 35's Claims 3-6 is valid, because they assume only NF plus equal
  decks (double_coset section 2.0 and Claim 3).

**Claim 7: correct.**
- (b): there are four J-pairs in H among three. Within each group the pairs differ, so
  {x', u} = {y'', q u'}, and x' ≠ y'' forces y'' = u and a'' = u'.
- (c): the transports check out, including G(s'C, A) ≅ G(s'⁻¹A, C).
- (d): typed 𝒥-degrees force (2,2,1,1) with 3 edges. The only simple realisation is P4 with
  the F-vertices in the middle. A by-product the notebook does not state: (H2) with L >= 4
  forces m = 2.

**Claim 8: correct.**
- (a) and (b) are correct; the twin case uses only H - a - y ≅ H - x' - y.
- (c) is correct. I checked the F - y half explicitly: if s'(a) = π(y), then s'⁻¹π is a
  hole-swapping map F - a -> F - y.
- The sentence "no hypomorph of G_L is hole-swapping" refers to the F-pair (x', y''). It
  needs the fact that (x, y) itself is not hole-swapping. That fact does follow: σ ∈ Aut(F)
  with σa = y would permute 𝒴_J(F) = {a, y}, so σ restricted to F - a would be a
  hole-swapping map, which is excluded.

**Theorem 9: correct under its stated hypotheses.**
- The hypotheses: a ≠ y, (H2), (R); in case (ii) also n >= 8 and twin-free.
- Family I gives H = G, and family II gives H ≅ G via θ⁻¹ (θ⁻¹ restricted to J is π⁻¹).
  Families III and IV give twins, which Claim 8(b) excludes when L >= 4 and Lemma T
  (r35: G twin-free ⇒ H twin-free, n >= 8) excludes when L = 3.
- The weakening by Corollary 10a ("no twin pair of degree d") is valid in the leaf class:
  twin F-vertices have degree d.
- The theorem is non-vacuous: both controls satisfy it. It genuinely uses the repeated card,
  which supplies y'' and q.
- No hypothesis is derived inside the leaf.

**Theorem 9': correct.**
- The twin-case count is right. In H there are j_F - 1 non-F vertices of 𝒥-degree 2. In G
  there are |(𝒴 - y) ∩ θ(𝒴 - a)| of them, and the two sets have equal size, so equality forces
  θ(𝒴 - a) = 𝒴 - y.

**Theorem 9'': correct under its stated hypotheses**, with one definitional gap.
- The gap: eps_u = d - deg_F(u) must lie in {0, 1}, and d must be named. Pairs with eps_u
  outside {0, 1} simply produce no hypomorph, and the statement should say so.
- (a): if a'' = y'', then q restricted to F - y'' is an automorphism, and (ii) gives twins.
  Otherwise q = π'·s with s fixing N_F(a''). Neither step uses D1, J-pair counts or (H2).
- (b) follows by (i) and Lemma T.
- Non-vacuous: both controls satisfy (i) and (ii) (reproduced).
- Leaf check: with (ii), the leaf's two-card conjunct at pairs {x, v} costs nothing, because
  {y, θv} is always a second copy of F - v. So the leaf neither excludes (ii) nor yields it.

**Theorem 10: correct (given T1).**
- The Schur complement formula holds, and r_A = r_C = r_A' = r_C' because every one-vertex
  extension is ≅ F.
- (eps + q')² = (eps + q)² together with non-negative series in λ⁻¹ gives q' = q.
- Distinct poles give equal w_μ and equal mixed products. With one-dimensional eigenspaces
  the sign vectors determine the sets, and both cases C' = C and C' = A close.
- n >= 4 is needed for the edge count and for T1 (see Claim 5(b)).
- Non-vacuous only via the pendant control (outside the leaf). (S) fails in the diam-2
  control.

**Proposition 11: correct under (M).**
- (a): Aut(G_{L-2}) restricted to V' is S_[0,L-3], and conjugation by p gives S_[1,L-2].
- (b): both halves of (R) reduce to |S_[0,L-2]| = |S_[0,L-3]|.
- (c): stabilisation propagates by p-conjugation, and k_0 <= log2|B_0|. So (R) holds for
  L >= 3 + log2|Aut(X)_{C_0}|, and for every L >= 3 when p normalises B_0.
- (d): the double cosets are right. They are classes modulo isomorphisms that fix the c_i
  and both new vertices.
- The "Meaning" paragraph's claim "the base has the largest twist" holds for the index bound.
  The notebook does not prove it; the proof is short. Indices are non-increasing, because
  S_[1,k]·S_[2,k+1] ⊆ S_[2,k] gives [S_[1,k] : S_[1,k+1]] <= [S_[1,k-1] : S_[1,k]].
- Caveat: (M) is an extra hypothesis, and "(R)" settles families I and II only. The twin
  families still need Claim 8(b) or Lemma T.

**Claim 12: gap**, in its last sentence. "Straight" iff
s ∈ S_[0,L-3] ∩ S_[-1,L-4]·B_{L-2} is correct, and so is "H ≅ G fixing the c_i" iff
s ∈ S_[-1,L-3]·S_[0,L-2]. The two sets are equal *if* (R) holds. The "only if" is asserted
without proof, and as group theory it is not automatic. In the L = 3 analogue in S_3 (p a
3-cycle, B_0 = <(12)>), B_0 ∩ B_{-1}B_1 = {e} = (B_{-1} ∩ B_0)(B_0 ∩ B_1) while B_0 ≠ B_1. That
is outside Claim 12's range (L >= 4) and is only an illustration; no tower realising it was
built.

**Claim 13: correct.**
- (a) is the right reading of the hole-swapping count conjunct. The second set has m·|O|
  elements, all of them ordered J-pairs, so (i) is s < m|O|, i.e.
  e_ZZ > m(j_F - |O|) + e_00. A G-degree change under Aut(J) is a change of 1_A + 1_C.
- The restriction "with j_F = 1" in (a) is unnecessary: a single orbit gives j_F = |O|, so
  the conclusion holds on the whole class of Claim 6.
- (b) is correct: a unique and rigid 2-card satisfies the factorisation with h = g⁻¹.
- The n = 30 tower is outside the leaf by this conjunct: the script lists one copy at (a0, b5)
  and |Aut| = 1.

**Claim 14 (Kirkpatrick-Klawe-Corneil): not verifiable here; consistent with the digest.**
- The digest's Prop 3.1 (rooted trees hung on a path) matches item 1.
- The notebook's readings of Thm 3.7, Thm 3.8 ("no three") and Thm 5.1 remain UNVERIFIED by
  this referee.
- Item 2, "only {c1,c2}, {cL,c1}, {cL-1,cL} are J-pairs", is true under (H2) but is stated
  without it. In general other consecutive pairs can be J-pairs.
- The journal series is UNVERIFIED. JCTB 34 (1983) is the more likely one, but I did not
  check it.

**Sanity tests: correct at the named step, with a looseness.**
- The step that uses symmetric adjacency is the one bit in Claim 5(b),(d), fixed by deg = e(G) - e(card).
- "Claims 1-4 hold for any relational structure" is loose. Claim 1's "|i - j| ∈ D" uses
  symmetry; for digraphs D becomes a signed set.
- The tournament escape is plausible: the out-degree of the deleted vertex is not read from
  its card, so the arc x'y'' is free. The notebook correctly marks it UNVERIFIED that
  Stockmeyer's tournaments are tight or repeated, so the escape is described, not tested.
- The hypergraph escape (n - 2 free triples, one linear condition) is fine.

## Can the leaf supply the hypotheses?

None of (H2), e_00 = 0, (R), (S), (i), (ii), (M) or twin-freeness follows from the leaf by
any argument in the notebook or that I found. The leaf's negated conjuncts remove rigid
configurations rather than supply them:
- Claim 13(b) excludes unique rigid 2-cards.
- Claim 13(a) forces, for hole-swapping pairs in Claim 6's class, an automorphism of J that
  moves 1_A + 1_C. That is the opposite of (R) at the base.
- (ii) is compatible with the two-card conjunct for trivial reasons (see Theorem 9'').

No control inside the leaf exists, so each theorem's relevance to the leaf is undecided.
Nothing in the notebook is misreported as checked, and no Lean was claimed.

## Missing statements

**MS1: correctly stated, and open** as far as I know (UNVERIFIED against the literature).
- It is implied by RC.
- Claim 4(b) gives only e_ZZ - e_00.

**MS2: correctly quantified**, with two imprecisions in its gloss.
- "Under (H2) equivalent to reconstructibility" also needs a card map with a ≠ y, since
  Claim 7 assumes it.
- "Proved here under (R)" is overstated. Under (R), G(tA, A) = G(A, A) and G(tC, C) = G(C, C)
  are twin graphs, and excluding them needs (H2) with L >= 4 (Claim 8(b)), or twin-free G
  with n >= 8 (Lemma T). The same applies to "under (M) it fails to be automatic only for
  L <= k_0 + 2".
- "Proved under (S)" is correct: Theorem 10's argument applies to all three forms directly,
  given T1.
- MS2 is open: it contains round 35's double-coset problem.

**MS3: two errors in the statement.**
- It is missing the binder d: N_(u,v) depends on d through eps_u.
- "Exactly reconstructibility" holds in one direction only. MS3 implies reconstructibility of
  the twin-free class with n >= 8. The converse gives MS3 only on twin-free instances with
  n >= 8, while MS3 also quantifies over small n and twin instances.
- The last sentence ("needs a copy of F - y away from both F-vertices") assumes m = 2.
- MS3 is open: it is a non-trivial subclass of RC.

## Summary

There are no false claims and no failing inference in Claims 1-11 or 13, or in Theorems 9,
9' and 9'' (given Lemma T) and 10 (given T1). The problems are:
- one gap: Claim 12, "exactly when";
- statement errors: in MS3 (binder d; "exactly"), the MS2 gloss ((R) overstated; a ≠ y) and
  Claim 14 item 2;
- one cosmetic issue: Claim 3's index.

The theorems are non-vacuous only outside the leaf.
