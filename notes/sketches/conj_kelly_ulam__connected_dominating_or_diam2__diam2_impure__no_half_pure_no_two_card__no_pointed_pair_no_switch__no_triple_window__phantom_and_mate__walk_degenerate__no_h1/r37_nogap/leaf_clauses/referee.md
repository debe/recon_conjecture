# Referee report: r37_nogap/leaf_clauses/notebook.md

Status: **sketch review**. Nothing in this report is checked. It closes no part of the frozen
leaf and does not accept anything mathematically. It is a development handoff.

What I read:
- CLAUDE.md sections 1-3, `r37_nogap/brief.md`, and the whole notebook.
- The three scripts.
- The leaf statement `lean/Recon/Statements/S_<leaf>.lean`, full text. I split it at
  ` ∧ ¬ ` and checked the clause order N1..N13 against the notebook's labels: they match.
- `r37_nogap/descent/notebook.md` sections 2, Claims 4-6, and its `referee.md`.

I did not re-read the round-35 and round-36 notebooks that Claims 11, 14 and 15 cite (round
36 Lemma 1 and Corollary 8a, round 35 Claim 1a), and I did not check those citations. I ran
no enumeration and no sampling.

**Controls reproduced.** I re-ran `check_free_witness.py`, `check_pair_clauses.py` and
`check_r1a_shapes.py`. All three print `ALL CHECKS PASS`, and the numbers match the notebook:
- chiral3: 4 card maps, |Γ| = 48, |Γ_A| = |Γ_C| = 4, U holds, H2 fails (3 filtered exotic
  pairs), Δ = 1;
- mirror3: 6 card maps, 2 extending, U, U3 and H2 hold, 3 attachments;
- chiral5: 1 card map, l = 3, |Γ| = 4, 3 copies of J, Δ = 1. Twelve shape graphs: one mixed
  graph is G, ten differ in the degree multiset, and one pure-A graph differs only in the
  cards with 0 or 1 J-vertices.

I added one extra check on the same three graphs. **None of them lies in the leaf**: their
G-diameters are 4, 3 and 5, and each has a vertex of degree 1. So every control sits outside
the class. Claims 14(6) and 15 are therefore non-vacuous only outside the leaf.

## Priority 1: clause readings at a repeated non-twin pair, checked against the Lean text

- **N2 (Claim 6): correct.** The body's second conjunct is exactly U. U forces a_θ = y
  (Claim 1(e)), so t = θ|_J ∈ Γ and tC = A. The third conjunct quantifies `∀ g ∃ h`, with h
  fixing C (the `G.Adj v (h x)` part) and gh fixing A. At g = t this gives hA = C and hC = C,
  so A = C. At (y, x) with g = t⁻¹ it gives the same. No gap.
- **N5 (Claim 8): correct.** In the Lean, the two degree conjuncts say
  deg v − [u ~ v] ∉ {deg u − 1, deg u}. At (x, y) and (y, x) this fails because deg x = deg y.
  At (x, a_θ) and (y, b_θ) the left side is d − ε (Claim 1(b)). I checked the residual case:
  at (a_θ, x) the window is open exactly when [a ~ x] ≠ ε. See the Outcome section below.
- **N11 (Claim 10(b)): correct.** N11 is `∀ w … ∀ f g … ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x, a f x + b g x = 0`.
  To refute it, take w_k = A^k 1, f = e_x − e_y and g = 1_A − 1_C.
  - f is orthogonal to the walks because x and y start equally many walks of every length.
    This is Claim 2(c). I re-derived W = W_F + e_u² c_u, c_u = det(I − tA_F)/det(I − tA_G)
    and f_u = c_u e_u. All are correct.
  - f is orthogonal to the degree classes because deg x = deg y.
  - g is orthogonal to the walks because Σ_{N(x)} w_k = w_{k+1}(x). When ε = 1, the extra
    terms w_k(y) and w_k(x) cancel.
  - g is orthogonal to the degree classes because N(x) and N(y) have the same G-degree
    multiset. This is Claim 2(a); I checked the induction a_k − a_{k−1} = a′_k − a′_{k−1}.
    After removing y and x when ε = 1, A and C have equal multisets.
  - At the vertex x, f = 1 and g = 0, so a = 0. Then b = 0, because g ≠ 0 when A ≠ C.
  - So the leaf conjunct ¬N11 is implied by any non-twin repeated pair.
- **N1, N3, N12 and N4/N7 with a non-extending map (Claim 4): correct.**
  - Clash pair: v₁ ∈ N ∖ N′, and v₂ ∈ N′ ∖ N at the same F-level (Claim 2(a)).
  - N1: (u, v₁, u′, θv₁) violates the body at every w with deg w = deg u.
  - N3: for j = deg_F v₁, (v₁, u′, θv₁) and (v₂, u′, θv₂) kill both disjuncts.
  - N12: δ = 1_{N′} − 1_N passes every hypothesis, checked against the Lean text.
    - The forced w is the walk count of F at y ≠ u, and 0 at u for k ≥ 1.
    - The level set `{z | G.Adj y z ∧ z ≠ x}` equals deg_F y for y ≠ u.
    - At u, δ(u) = 0, which also meets the `¬G.Adj u u → δ u ∈ {0,1}` case.
    - The walk sums vanish by Claim 2(b).
  - N3(u′) and N12(u′) follow from θ⁻¹. Claim 4(iii) writes this only for u, but it is
    immediate.
  - Corollaries 4a and 4b: correct. In N7, u′ is bound outside, and the notebook notes this.
- **N6 (Claims 7(a), 7(b)): correct.** The last conjunct says Γ preserves G-degrees, which is
  1_A + 1_C invariance. Together with tC = A it gives tA = C, so κ extends and swaps x and y.
- **N13 (Claim 10(c)): correct.** Antisymmetry on e_x − e_y forces τx = y. A third z ∈ R
  would force τx = z as well.
- **N6 ⟹ N9 and N8 ⟹ N9 (Claim 7(c), 7(d)): correct.**
  - (c): I redid the swap-injection count. I also redid Σdeg² = 2(|B∩C| − |A∩C|), using that
    g ∈ Γ preserves deg_J and |A| = |B|. The last conjunct then gives
    |A∩B| + |B∩C| = |A| + |A∩C|, so B = A.
  - (d), written in outline: the counts of third points are functions of the pointed type of
    (K − p₁, p₂). The window holds for swapped triples (I checked both bit cases). The kill
    clause then finishes as in (c). The outline is correct.
- **Slip in the short answer (item 2): "¬N9 contains ¬N2 at the pair, Claim 7".** Claim 7
  proves N6 ⟹ N9 and N8 ⟹ N9, not N2 ⟹ N9. At the pair the implication holds only
  vacuously, because N2(x, y) is false (Claim 6).

## Claim-by-claim verdicts

| Claim | Verdict | Note |
|---|---|---|
| 1 | correct | (d): I re-derived the degree formula deg p_{i+1} = deg p_i − c_{l−i} + c_{i+1} |
| 2 | correct | see N11 above |
| 3 | correct | R1b trichotomy: Aut F fixes y because O_a is an orbit; θ = tg extends iff t²C = C under Γ_A = Γ_C |
| 4, 4a, 4b | correct | see priority 1 |
| 5 | correct | the count \|R\|·\|Aut F\|/\|Aut G\| comes from the free action; "x ∈ E iff count 1" holds with ψ = id |
| 6, 7, 8 | correct | see priority 1 |
| 9 | correct | \|P_K(x,y)\| = \|R_K\|·\|Aut(F)·y\| gives \|R_K\| = \|R\| |
| 10 | correct | |
| 11 | correct | Kelly's lemma at n − 2; the bit comes from e(H) − e(H − y′) |
| 12 | correct | |
| 13 | correct, no content | |
| 14 | correct as far as it goes | (b): Σ\|c_d\| = n − 2 and each set contains {x,y}. The step "exactly as in round 36 Lemma 1" rests on a citation I did not check |
| 15 | correct | the control has a gap, see priority 4 |
| 16 | (a)-(c) correct; (d) **gap** | see priority 2 |
| 17 | (a), (c) correct; (b) **false at a = b** | see priority 3 |
| 18 | (a), (b), (d) correct; (c) **wrong map** | duplicates descent Claims 4-5; see priority 3 |

## Priority 2: Claim 16, the meaning of N9

- **(a), (b), (c): correct.**
  - The pointed-type classes P_G(r_i, s_i) partition Q_G. The sets P_K(r_i, s_i) are disjoint
    inside Q_K, so equal sums force the same pointed-type census. Then the identity
    j·#{cards in 𝓛} = #{typed pairs} gives the J-card multiset. The converse is the product
    formula.
  - (c): the second key equals (Σdeg² − deg w² + deg w − Σ_card deg²)/2, which comes from the
    card. So a hypomorph satisfies all three hypotheses.
  - Consequence worth recording: **in a leaf graph, any pair (u, v) with S_G(u, v) = V makes
    G non-reconstructible.** This is the leaf's own ¬N9(u, v).
- **(d): gap.** The claim says ¬N9(x, y) means "some K ≇ G of one of the three shapes has the
  keys and the two end cards of G". The hypothesis of N9 is the whole J-card multiset
  {F, F, G − a, G − b}. That requires exactly 3 copies and exactly 2 F-cards, which a shape
  graph need not have.
  - Direction ⟹ is fine: the third hypothesis replaces Kelly's lemma in the proof of 15(b),
    and e(K) = e(G) comes from the keys.
  - Direction ⟸ fails as worded. Fix: write "the J-cards F, F, G − a, G − b".

## Priority 3: Claims 11, 14, 17, 18, and descent Claim 5

- **Claim 17(b): false in an edge case.** The formula deg a = deg_J a + c + [a ∈ τ₀(N_J(a))] is
  wrong when a = b and c = 1, a case that (a) explicitly allows.
  - Then A = τ₀(N_J(a)) ∪ {a}, so [a ∈ A] = 1, while τ₀(N_J(a)) ⊆ J − a. So deg a = deg_J a + 2c.
  - Claim 1(d) with l = 2 confirms this: deg a = d + c − ε = deg_J a + 2c.
  - The condition deg_J a = deg_J b is automatic, because J − a ≅ J − b.
- **Claim 18(c): wrong map.** "G = H(y, a_θ, θ|)" should read σ = θ⁻¹|_{F−y}.
  - θ restricted to F − y lands in V ∖ {y, b}, not in F − a_θ.
  - With σ = θ⁻¹| I re-derived N_H(x) = θ(N_F(a)) ∪ ε·y = N(x).
- **Claim 18(b): the generality of β_m is spurious.** For every m ∈ M_F,
  deg_F m = e(F) − e(J) = d − ε. So β_m = ε, and "deg_F m = deg_F m′ ∈ {d − 1, d}" is
  automatic. This is harmless.
- **Claim 18 is the descent line's invariant.**
  - Δ = e_R − e_out equals descent Claim 4(b)'s e_ZZ − e_00 = m·j_F(J) − s(J, G). Every copy
    vertex lies in S, so e_00 = e_out. Also s = (|R|μ + Σ_{S∖R} j)/2, so the two formulas
    agree term by term.
  - 18(b) is descent Claim 5(a), (b), (d) in F-coordinates (m = y″, m′ = a″, σ⁻¹ = q).
  - Remark (2) is descent 5(c).
  - The only new content is that Δ ≥ 1 suffices rather than e_00(G) = 0. That is one line
    from descent 5(a)'s own proof.
  - The notebook does not cite the descent line.
- **Claims 11 and 14: correct**, apart from the unchecked round-36 citation in 14.
  - 11(c) holds because U gives Q = P = {(x,y), (y,x)}.
  - 14(a) is correct without a repeated card, because the multiset of cards with a J-vertex
    is a deck invariant.

## Priority 4: Claim 15 and the 14-vertex control

- **Claim 15: correct.**
  - (a): R = {x, y} comes from counting copies through each vertex. A ∉ Γ·C because θ is the
    unique card map and it does not exchange.
  - (b): the two copy sets through x′ and y′ are 2-subsets of a 3-set, so they meet.
  - (c): all four transports check out. In the (a, a) case, deg_F a = d − ε gives the bit,
    and θ carries J_a to J and C_a to A.
  - (d), (e), (f): correct. The exactly-one shape is an isomorphism invariant because
    Aut F = 1 makes ρ and ψ unique.
- **The control reproduces, but it does not test the leaf.** chiral5 has diameter 5 and a
  vertex of degree 1. The sentence "(e) is the first deck invariant that separates this shape;
  the invariants before it do not" is relative to the script's own list:
  - the list never tests the two-walk keys;
  - in the separating case, the cards with 0 J-vertices also differ.

## Outcome and missing statements

**"No contradiction; clause reading cannot make R1 empty" is argued, not proved.** What is
proved on paper is narrower: the listed instances at the pair are false in every graph
(Claims 4, 6, 7(b), 8 and 10). The global sentence has three concrete defects:
1. **"¬N9 and ¬N10 are satisfied by every graph with a non-isomorphic hypomorph" is
   unjustified for ¬N10.** ¬N10 needs a D satisfying three things, and none of them follows
   from hypomorphism for D = G △ σ(H):
   - the per-edge witness clause (y₁, w₁ with degree conditions and G − {w, y₁} ≅ G − {y, w₁});
   - the level balance of D;
   - the ≤ 4-vertex counts.

   Claim 13 proves nothing here. The statement holds for ¬N9 (Claim 16(c)) only.
2. **The list of "what is left" omits live instances.** It leaves out:
   - ¬N5(a_θ, x) when [a_θ ~ x] ≠ ε (the window is open; see Claim 8);
   - ¬N1 at degrees other than d;
   - ¬N3 and ¬N12 at vertices in E and at every vertex other than x and y;
   - ¬N2, ¬N6, ¬N8 and ¬N9 at other pairs;
   - the three metric conjuncts, which are never used.

   A contradiction could come from any of these together with an R1 pair. The notebook does
   not exclude that.
3. **No leaf graph with an R1 pair is exhibited.** All controls have diameter 3-5. So even
   the non-vacuity of the readings inside the leaf is open.

**Missing statements:**
- **M1: correctly stated, but it is not an obligation to pursue.** M1 is exactly N9(x, y)
  restricted to R1 pairs. The hypothesis "|R| cards isomorphic to F" is redundant: Claim 9(c)
  derives it from the J-slice. By Claim 16 it is strictly stronger than reconstructibility of
  G, so proving it would close R1 ∩ leaf trivially. Nothing suggests it is true.
- **M2: correctly stated.** Claim 14 covers it under H2.
- **M3a (Δ ≤ 0): correctly stated.**
- **M3b: ill-posed in general.** "The orbit pair (m, m′) of G" is well defined only when
  every copy of J inside R_G gives the same unordered pair of Aut(F)-orbits. This holds when
  e_R(G) = 1, as under U and in the minimal R1a case. When e_R ≥ 2, the pair depends on which
  copy {x′, y′} is chosen. The correct form is "some copy inside R_H has an orbit pair that
  occurs for some copy inside R_G".

## Concrete flaws (exact locations)

1. Outcome, the ¬N10 sentence: unproved (defect 1 above).
2. Outcome, the "what is left" list: omits ¬N5(a, x) and the other instances (defect 2 above).
3. Claim 17(b), degree of a: false when a = b and c = 1.
4. Claim 18(c): σ = θ| has the wrong domain and codomain; it should be θ⁻¹|.
5. Claim 16(d): the ⟸ direction is missing the exact J-card multiset.
6. M3b: ill-posed when e_R(G) ≥ 2.
7. Short answer, item 2: "contains ¬N2 … Claim 7" is vacuous and misattributed.
8. Claim 18 duplicates descent Claims 4(b) and 5 without citing them.

No flaw refutes a ledger step. All of this is paper review of a sketch.
