# Referee report: r36 line `odd_order` (`notebook.md`)

Red-team referee, 2026-12-22. This is a paper review of a **sketch**. Nothing in the notebook or
here is checked. Finding no false claim is a development handoff, not mathematical acceptance.

## What I did

- **Read:** CLAUDE.md §1–3, `r36_chirality/brief.md`, all of `notebook.md`, r35
  `double_coset/notebook.md` §2.0–2 (Claims 1–4, 7, 8) and §5–9, and r35 `referee_2.md`. I also
  read the frozen leaf's Lean statement, read only, with `desk.py status`. Its first conjuncts
  are `G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`. It has no
  degree-gap clause.
- **Re-ran the named controls, unchanged.** No enumeration and no sampling.
  - `check_controls.py`
    - Part A: 4 of 4 cards match; |Aut| = 1; 0 exchanging automorphisms; multiplicities 4, 6
      and 2+2.
    - Part B: K″ has 16 vertices, 30 edges and |Aut| = 12 (all even on the d_i). K has 19
      vertices, |Aut| = 3 and is connected. 3 of 19 cards match, namely c0↔c1 and c2↔c2. There
      are 5 card classes of multiplicity 3 with trivial group, the d3 class (multiplicity 1,
      group 3), and the c-class with group of order 2.
    - Part C: 8 of 8 cards match; |Aut| = 1; every multiplicity is even for k = 1..7.
  - `check_delta.py`: 28 connected types, 60 pairs, 0 mismatches, 56 pairs with a non-zero
    right side.

  All of this matches the notebook.
- **By hand:** Claim 7's tournament and its two 5-vertex extensions, and the spider remark in §4.
- **Not run:** gate, git, borg, other desk commands, agents.

## Priority 1: Corollary 11b and the remark after it

**Verdict: correct. I found no failing inference.** Line by line, with W = V(J),
A = N(x) ∩ W, C = N(y) ∩ W and ε = [x ~ y]:

1. **Common neighbours of cross pairs.** Take u, v in different components of J. They are
   distinct and non-adjacent, and dist_G ≤ 2. So they have a common neighbour w. If w were in
   W it would join the two components. So w ∈ {x, y}. This uses only G.edist ≤ 2 on
   cross-component pairs.
2. **W ⊆ A ∪ C.** Pair any u with some v in another component; one exists because J is
   disconnected.
3. **A − C and C − A meet only one component.** Suppose a ∈ A − C and c ∈ C − A lie in
   different components. Their common neighbour can be neither x (since c ∉ A) nor y (since
   a ∉ C). So they lie in the same component.
4. **|A − C| = |C − A|.** We have deg x = |A| + ε and deg y = |C| + ε with the same ε, so this
   needs **deg x = deg y**, and nothing else.
   - If A ≠ C, both differences are non-empty, so all of D = A Δ C lies in one component K₁.
     By step 2 every other component lies in A ∩ C.
   - If A = C, then A = C = W.
5. **Flips change nothing.** Exchanging the classes on any set F of components gives P: the
   pure components are unaffected, and flipping only K₁ is the global exchange.
6. **Every pair-coloured P\* with the marked deck of P is a flip of P.** This is Kelly's
   component count for pair-coloured graphs. Downward induction on connected types is valid,
   because every component has fewer than |W| vertices.
7. **Degree-gap reduction.** This is r35 Claim 7 in the referee's form, and I re-derived it.
   - In H − x′ the only vertex with degree in {δ−1, δ} is y′, and the same holds in G − x. So a
     card map sends y′ to y. That gives H − x′ − y′ ≅ J with the same ε.
   - W-cards match only W-cards, and every map between them preserves {x, y}. So the marked
     decks are equal.
   - A pair-coloured isomorphism lifts by id or by (x y). The second uses that xy is
     unordered.

**Exact hypotheses.**
- **The structural lemma** (steps 1–4: all but one component inside N(x) ∩ N(y)) needs:
  - J disconnected;
  - deg x = deg y;
  - dist_G ≤ 2 on cross-component pairs.

  It needs **no degree gap, no hole-swapping and no repeated card**.
- **Reconstructibility** additionally needs the **degree gap**, to mark the cards. It does not
  need G − x ≅ G − y.

**More than two components.** Yes, the proof treats every k ≥ 2: exactly one mixed component.
But for k ≥ 3, Theorem 11 already gives reconstructibility in the gap class without any
diameter hypothesis. So 11b's new content is the case **k = 2**.

**Inside the leaf** the structure is sharper. Gᶜ.edist(x, y) ≤ 2 together with W ⊆ A ∪ C
forces ε = 0, since x and y have no common Gᶜ-neighbour in W. Gᶜ connected forces A ≠ C. So
there is exactly one mixed component.

**Remark ("the half-swap case is empty").** This is correct, with one wording fix.
- If K₂ is the pure component, A₂ = C₂ = V(K₂), and G(A₁ ⊔ C₂, C₁ ⊔ A₂) equals G literally.
- If the swap is applied on the mixed component instead, the result is G with the labels x
  and y exchanged. It is isomorphic to G, not equal.

Consequences:
- **No failure of CS can produce a graph in the leaf.** A half-swap counterexample needs both
  components chiral, but in the leaf one component is pure and hence achiral. This holds with
  or without the gap. Gᶜ also has diameter ≤ 2, so the complement version (11a) is empty too.
- **CS adds nothing to the leaf.** The two-component gap case in the leaf is already handled
  on paper by 11b, without CS.
- **CS is not a special case of the remaining question.** On connected J the remaining
  question compares (J; {A, C}) with (J; {B, C}). CS compares X with X̄, which are the same
  pair-coloured object.

So round-35 CS is irrelevant to the leaf. Its only consumers are gap-class graphs of diameter
≥ 3 (or with complement of diameter ≥ 3), which lie outside the leaf.

**What remains of the leaf's repeated-card case.** Fix G in the leaf and x ≠ y with
G − x ≅ G − y. Then deg x = deg y = δ.

- **(R1) Pairs with no degree gap.** Some w ∉ {x, y} has degree in {δ − 1, δ, δ + 1}. Nothing in
  r35 or r36 marks the cards here, so this is untouched. It is the bulk of the case.
- **(R2) Gap pairs with J and Jᶜ both connected.** The open statement is the r35 Claim 7
  marked-deck statement:

  > equal marked decks of (J; {A, C}) and (J; {B, C}) with B ∈ Aut(J)·C ⇒ some γ ∈ Aut(J)
  > maps {A, C} to {B, C}.

  Two parts are already covered on paper (r35, not CS):
  - J card-rigid at some z;
  - J with an h.e. set as in r35 Cor 13a.

  What remains is J card-rigid nowhere (N5) without such a set.
- **Gap pairs with J or Jᶜ disconnected** are covered on paper by 11b, 11a and 11. This is a
  sketch, not checked.

The notebook's sentence "inside the leaf and the gap class what remains is J and its
complement both connected" is accurate. It does not claim (R1).

## Other items

**Claim 1, Cor 1a–1c: correct.**
- Kelly's double count holds for ordered-coloured structures, and s(Q, X̄) = s(Q̄, X). Chiral
  types pair off.
- 1a: a U that meets D has an odd group, so it is chiral by Fact O.
- 1b: s(F, K − D) = 0 because |V − D| ≤ n − 2.
- 1c: Γ-orbits have odd size.
- Remark: Kelly-achiral already gives |A| = |C| when n ≥ 2, from the one-vertex types. So the
  hypothesis |A| = |C| is redundant except at n = 1.

**Theorem 1d: correct.**
- If K is card-rigid at z, then Aut(K − z) = Γ_z, which has odd order, and removal-similar
  implies similar. So K − z has odd multiplicity.
- The Claim 4 clause is fine.
- Sanity check: an achiral (K; A, C) with A ≠ C must have every odd-group card type at even
  multiplicity. I checked this independently. If z lies in a ⟨σ⟩-orbit of odd length, a power
  of σ gives an involution of K − z.

**Theorem 2 and Cor 2a: correct.**
- Every tournament automorphism has odd order, so 1a applies to all R.
- C(n, k) ≡ C(n − d, k) for k < n gives (1+x)ⁿ + xⁿ = (1+x)^{n−d} over F₂. Unique
  factorisation then gives d = n, and Lucas gives n = 2^k.
- 2a: D = V gives gA = V − gC = C, which contradicts odd order.
- The edge cases n = 1 and n = 2 are consistent. At n = 2, ({1→2}; {1}, {2}) is Kelly-achiral
  and chiral.
- Whether this result is in the literature: UNVERIFIED, as the notebook says.

**Claim 7: verified by hand.**
- The arcs 1→2, 1→3, 2→3, 2→4, 3→4, 4→1 form a tournament with scores 2, 2, 1, 1.
- The four cards are A>C>A, cyc(C,C,A), cyc(C,A,A) and C>A>C. A 2+1-coloured 3-cycle is
  unique up to isomorphism, so the reversed multiset is the same.
- Aut(T) is trivial: 1↔2 and 3↔4 reverse the arcs 1→2 and 3→4.
- The extensions have score sequence (3, 2, 2, 2, 1) in both cases:
  - out(v₀) = A: the score-1 vertex 4 beats the score-3 vertex 1;
  - out(v₀) = C: the score-3 vertex 2 beats the score-1 vertex 3.

  So the two extensions are not isomorphic. Their decks are equal because the classes are
  complementary.
- The ordering i < j matches the rule "odd part of j − i ≡ 1 mod 4". The citation itself stays
  UNVERIFIED.

**Claim 3: correct.**
- Class sizes force the a-card to pair with the c-card, and that pairing is exactly
  A′ ∈ Aut(K′)·C′.
- On K′, extending by a ↔ c needs ac unordered.
- Scope: the pointed-pair form needs K − a − c connected, not K. The text says "in K′ + a + c",
  which is acceptable.

**Claim 4 and Claim 9: correct.**
- Kocay's coloured product identity: the only n-vertex Z is Y.
- In Claim 9 the induction and the triangular inversion are sound.

**Claim 5 and Example 6: correct.**
- The composites ψ⁻¹g, gp⁻¹, hg⁻¹ and eg all check.
- (0 1 3) is even and fixes 2. (0 1)(2 3) is an automorphism of K − c₂ because d₂ carries no
  pendant there.
- The sentence "in this family a failure of CS is … a pointed-graph reconstruction failure" is
  heuristic; read it as such.

**Claim 8: correct.** One overstatement: N1 needs only |A| = |C|, which Kelly-achirality
already gives. So it is not a "use of the orbit hypothesis".

**Theorem 10.**
- **(a) is false as stated at |J| = 2.** Concrete case: J = 2K₁ on {u, v}, A = {u}, C = {v}.
  - P\* = (K₂; {{u}, {v}}) has the same marked deck: two cards, each one vertex in exactly
    one class. But P\* is neither P nor P′.
  - So "its underlying graph has the deck of J, so it is disconnected" needs |J| ≥ 3.
  - This is harmless for 10a and 11b, where the gap reduction gives J\* ≅ J directly.
  - Fix: add |J| ≥ 3, or assume the underlying graph of P\* is J.
- **(b) is correct** (multiset comparison).
- **(c) is correct.** I checked:
  - the T-orbit computation, including singleton orbits;
  - E1 and E2;
  - both sub-cases n₁ = n₂ (X₁ ≅ X₂ and X₁ ≅ X̄₂);
  - the use of E1 at Q ≅ X₁ when n₁ < n₂;
  - the converse via card maps.

**Cor 10a: correct, and it does close r35 `referee_2` defect (i).** One step is unwritten.
- Outcome item 3 asserts the forward direction "a counterexample ⇒ one component satisfies
  the orbit hypothesis". This is what CS ⇒ reconstructible needs, and the proof of 10a does
  not give it.
- The step is true. In the gap class, a δ-card match G − x ≅ G′ − x (or G′ − y) gives
  γ ∈ Aut(J) with γ(C₁ ⊔ C₂) = C₁ ⊔ A₂ (or A₁ ⊔ C₂).
  - If γ preserves the components, we get A₂ ∈ Aut(K₂)·C₂ (or A₁ ∈ Aut(K₁)·C₁).
  - If γ swaps K₁ ≅ K₂, composing its two halves gives the same conclusion.
- Write it out before quoting the "iff".
- r35 referee defects (ii) and (iii) are untouched:
  - (ii) CS is implied only where the half-swap has the gap;
  - (iii) a CS failure is no vertex-RC counterexample without recognisability.

  The notebook does not claim otherwise.

**Cor 10b: conclusion correct, justification has a hole at n_i = 1.**
- (K₁; {v}, ∅) is chiral and Kelly-achiral with |A| ≠ |C|, so Cor 1b does not apply.
- The conclusion survives. The other component would need |A_j| ≠ |C_j| too, hence n_j = 1, so
  n = 4. There the gap fails, since u has degree 1 ∈ {δ − 1, δ}.

**Theorem 11: correct.**
- The decomposition s = (σ + δ)/2 holds, and the mixed terms cancel over bar-orbits of T.
- A flip gives E1′ and E2′.
- The maximal-size argument uses the third component exactly where it is needed:
  m + m′ ≤ n_i + n_j < |J|.
- In the downward induction, paired X_i ≅ Q and X_j ≅ Q̄ satisfy δ_j = −δ_i.
- Cor 11a (complements) is correct.

**Claim 12: correct.**
- (M, σ, fixed set) ↔ (U, involution) is a bijection, and fixed points avoid D in the
  exchanging case.
- A group, or a coset closed under inversion, has as many elements of order ≤ 2 as its size,
  mod 2.
- For k < n the count is even by Claim 1; at k = n it is 1. The tournament specialisation gives
  Theorem 2.
- No consequence is claimed beyond the identity.

**Minor.** In Claim 7, "for graphs that statement follows from reconstruction of coloured
graphs" is conditional on an unproven coloured RC. That conjecture fails at n = 2 in its naive
form. The phrase is not load-bearing.

## Bottom line

I found no false claim that anything depends on. Concrete defects:

1. **Theorem 10(a) is false at |J| = 2** (counterexample above). It is not used in 10a or 11b.
2. **The forward "orbit hypothesis" half of the Outcome-3 "iff" is unwritten.** It is true by
   the δ-card argument.
3. **Cor 10b's parenthetical is false for one-vertex components.** The conclusion survives.
4. **11b wording.** "The half-swap graph is G" holds up to x ↔ y. 11b adds nothing beyond
   Theorem 11 for k ≥ 3.
5. **N1 attributes to the orbit hypothesis** what Kelly-achirality already gives.

Priority-1 finding: CS has no consumer inside the leaf. The leaf's repeated-card remainder is
(R1) gap-free pairs and (R2) the N5 marked-deck statement for gap pairs with J and Jᶜ
connected.
