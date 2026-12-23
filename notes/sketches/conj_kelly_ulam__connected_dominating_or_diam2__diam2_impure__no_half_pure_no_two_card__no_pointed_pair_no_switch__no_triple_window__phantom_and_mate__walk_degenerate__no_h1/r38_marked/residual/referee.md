# Referee report: r38_marked/residual/notebook.md

Status: **sketch review**. This is a red-team referee report on a paper notebook. Nothing in
it is checked, and nothing here makes any step refuted. No Lean exists for these claims; the
Lean-first rule is suspended for round 38 by the brief.

Read: `CLAUDE.md` §1–3, `r38_marked/brief.md`, the leaf record (`desk.py status`, Lean
statement and dead ends), the notebook in full, `check_c5p4.py` in full, `r35_research/
double_coset/notebook.md` §2.0, Claims 1, 2, 7, 8, Theorem 8′, Claims 9–13, Cor 13a and N1–N5,
and the headings of `r36_chirality/relevance/notebook.md` near Lemma 2 and Theorem 7. Those
two are used only in the notebook's §5 continuation, which makes no claim.

Reproduced: `python3 check_c5p4.py`, which runs in 0.2 s. Its output matches the block quoted
in the notebook line by line. One extra computation on the same explicit graph (no
enumeration, no sampling) is described under Example X.

## Verdicts

| Item | Verdict |
|---|---|
| Claim A (a)–(f), Remark A1 | correct |
| Claim B | correct |
| Cor B1 | gap (missing hypotheses) |
| Cor B2 | main statement correct; the "in particular" clause about each side is a gap |
| Claim C | correct; consequence bullet 3 is imprecise (unused) |
| Claim E, Cor E1, Cor E2 | correct |
| Lemma F0 | correct |
| Claim F, Cor F1, the (★) example | correct |
| Example X | reproduced; one fact needs a paper argument the notebook omits; leaf membership not decidable |
| RMS | literally vacuous: (R3) has a missing binder; the split's prose overclaims |

## Claim A

(a) and (b) are correct. They follow from deg_G(w) = deg_J(w) + f(w) with f ∈ {0, 1, 2}: the
J-degree δ − 1 is excluded, δ forces f = 2, δ + 1 forces f ≥ 1, δ − 2 forces f = 0 and δ − 3
forces f ≤ 1.

(c) is correct. In J − z the vertices of W⁺ have card degree ≥ δ − 1 and the vertices of W⁻
have card degree ≤ δ − 2, so the split is read from card degrees. Equal edge counts give
deg z = deg v. The threshold δ = d + ε is the same for G and H, so (c) serves both.

(d) is correct. For z ∈ W⁻ we have W⁺ − z = W⁺, and intersecting the marks with W⁺ commutes
with φ.

(e) is correct. a ∈ Γ preserves the side and both side-degrees and maps C onto A. Subtracting
A ∩ C gives the equal counts.

(f) is correct. I re-derived all six conditions pair by pair: {x,y}, {x,w}, {y,w} and {w,w′},
each in G and in Gᶜ. The common neighbour is x when both ends are in A and y when both are in
C, with the analogous rule in the complement. "Common J-non-neighbour" in (3′) must mean a
vertex u ∉ {w, w′}. That is implicit and harmless. Diameter ≤ 2 for G and for Gᶜ also gives
the leaf's two connectivity conjuncts.

Remark A1 is correct. The card-degree ranges [min R − 1, max R] of distinct maximal runs are
disjoint.

## Claim B

The claim is correct. I checked every step.

- **Fix and flip types.** A − z ≠ C − z, because two distinct d-sets differ in at least two
  points. So φ is of exactly one of the two types. The G-type of w goes to the H-type of φw,
  up to τ.
- **Card shift.** κ^card = κ − [w ~ z]·s_z, with s_v = s_z.
- **M_G = τM_G.** This follows from A(e).
- **M_H = M_G.** π preserves (side, deg⁺, deg⁻) through the edge counts inside W^± of the card.
  It preserves f through |A − u| + |C − u| = |B − πu| + |C − πu|. This fixes the counts of
  types AC and 0 for each value. A(e), applied to A and to B, splits the f = 1 count equally
  between "A only" and "C only".
- **κ_H(v) = τκ_G(z).** This follows from the size count.
- **Telescoping.** n ↦ Σ n_t(e_t − e_{t−1}) is multiplication by (1 − X) on finitely supported
  sequences along each s_z-line, so it is injective. τ commutes with the shift, so
  n′_{τκ} = n_κ.
- **Recognition.** N_J(z) = {w ≠ z : κ^card(w) ∈ K} exactly when z is not interlaced. Then
  N_J(v) ⊆ φ(N_J(z)), and the two sets have the same size. So φ̂ ∈ Γ, and φ̂{A, C} = {B, C} by
  the size count.

**Three types versus four.** The refinement is right in both directions. Same 4-type implies
same f, so "4-type interlaced" implies "3-type interlaced". The four-type statement is
therefore the stronger one, and its only extra input is A(e), used for both τ-invariance and
the split of the f = 1 class. The three-type version uses π but no repeated card, as the
notebook says.

**"J regular ⇒ card-rigid everywhere" is correct.** Take any isomorphism φ : J − z → J − v. In
J − z, N(z) is the set of vertices of degree r − 1, and in J − v, N(v) is too. So φN(z) = N(v).
This is also r35 Theorem 8′. In Claim B's terms, κ(w) = κ(u) + s_z forces
deg_J(w) = deg_J(u) + 1, which is impossible when J is regular.

**Cor B1: gap (missing hypotheses).** It is stated "under the gap and A ∈ Ω" and concludes that
J is "marked-card-rigid at z". That term is not defined in §2. The proof goes through Claim B,
which uses B ∈ Ω and the whole MDS hypothesis (π and every φ_u) at the step M_H = M_G. A single
marked card map does not give M_H = M_G. Repair: state B1 under the hypotheses of Claim B. The
five listed cases are each correct sufficient conditions for "z is not typed-interlaced".

**Cor B2: gap in the "in particular" clause.** The main statement is correct. The clause
"each side that contains a vertex has two consecutive J-degrees" does not follow. For
z ∈ W^s, the witnesses w, u share a side s′, and the conditions are
deg^s(w) = deg^s(u) + 1 and deg^{s̄}(w) = deg^{s̄}(u). Nothing forces s′ = s. If every z ∈ W⁺
is witnessed by a pair in W⁻, then W⁺ need not contain two consecutive degrees. What does
follow is that some side has two consecutive J-degrees, and that for each z the side of its
witness pair does. The last clause, that no vertex is adjacent only to vertices of minimal
degree in their (side, type) class, is correct.

**Wording in short answer 1.** The notebook attributes the typed interlacing to CRN. CRN alone
gives only plain degree interlacing at every vertex: the unmarked version of the recognition
argument, which needs no marks. The side and 4-type form needs the hypothesis of a
counterexample to MDS (Claim B).

## Claim C

The equivalence "card-rigid at z ⟺ (1) and (2)" is correct in both directions. In (⟸), g⁻¹φ is
an automorphism of J − z, and g⁻¹φ ∪ (z ↦ z) ∈ Γ. In (⟹), the extension of an automorphism of
J − z fixes z, and the extension of a card map sends z to v.

Bullets 1, 2 and 4 are correct:
- regular ⇒ card-rigid;
- all vertices removal-similar ⇒ equal edge counts on the cards ⇒ J regular;
- a non-detected pair needs Γ ≠ 1 and at least two symmetrised orbitals off the diagonal.

Bullet 3 is imprecise. "The path lies in one side" is correct by A(c). "Along a marked map the
4-type is constant up to the flip" is not. φ̂ carries the G-type of w_i to the H-type of
w_{i+1}, not to the G-type of w_{i+1}. Only C-membership propagates along the path in the fix
case (r35 Claim 12(c)); in the flip case A and C alternate. Nothing downstream uses this.

## Claim E and its corollaries

Claim E is correct. ψ = γ⁻¹φ̂ is the identity off M, so it maps M onto M. On M − z it is the card
map γ⁻¹φ, and it keeps the outside attachments. Both B′ and C′ lie in Ω because B ∈ Ω, so
(ii) forces (B′, C′) = (A, C).

One wording point. For M = {z}, (i) is rigidity for *marked* card maps only, which is weaker
than card-rigidity. So the special case slightly strengthens the "card-rigid" form of r35
Claim 8; it is not identical to it.

The inclusion of Cor 13a is correct: an h.e. U = W − M gives (i) at every z ∈ M.

Cor E1 is correct. For z ∉ U we have deg v = deg z, so v ∉ U, and Remark A1 gives φ(U) = U.
U ⊊ W provides a z ∈ M. Cor E2 is a restatement and is correct.

## Lemma F0, Claim F, Cor F1 (Gallai and the isomorphic-module exclusion)

Lemma F0 is correct. I is a module of Q. If I is all of [k], a vertex p ∉ X in M_i makes i
adjacent to all other parts or to none, so [k] − {i} is a non-trivial module of Q.

**Gallai.** The notebook uses only the existence part: if J and Jᶜ are connected, the
maximal proper modules partition W and the quotient is prime. This is the standard statement.
The source was not opened, and it is flagged as such. That is acceptable, but the citation
stays UNVERIFIED in this repository. Uniqueness for J − z and J − v comes from F0, applied to
𝒫_z and 𝒫_v. Both are partitions into non-empty modules with prime quotient Q and k ≥ 4.

Claim F is correct. I checked each step:
- **The singleton case.** If v's part were {v}, J − v would be covered by k − 1 proper
  modules, and so it would have at most k − 1 maximal proper modules.
- **Placing φ(M_i − z).** It cannot be a full part M_j with j ≠ i, i′, by (★). It cannot be M_i
  when i ≠ i′, by size. So it is M_{i′} − v.
- **The q-cycle.** Following it from i′ gives J[M_{i′}] ≅ J[M_i].
- **(b).** γ maps W − M_i onto W − M_{i′} and acts as λ on M_i. It preserves adjacency because
  q ∈ Aut(Q).
- **(c), both directions.** In (⟸), φ̂ = γ(λ′ ∪ id) also at z, because γλ⁻¹v = v. In (⟹), a card
  map of J[M_i], extended by the identity, is a card map of J because M_i is a module.
- **The minimal-size sentence.** A card of J[M_i] has m − 1 vertices. Such a part would be a
  smaller non-singleton part, unless m = 2.

Cor F1 is correct. Mutual twins induce K_m or mK_1, which are regular and hence card-rigid.

The (★) example is correct. The parts are {z,t}, {2}, {3} and {4}, with Q = P_4. J − z = P_4, and
its reversal sends 4 to t ∈ M_i, so it does not even preserve W − M_i.

## Example X (C_5[P_4])

Reproduced, with output identical to the notebook:

| Check | Result |
|---|---|
| J connected, Jᶜ connected | yes, yes |
| J-degrees | 9, 10 |
| explicit non-extending card automorphism at all 20 vertices, so J is CRN | yes |
| ⟨generators⟩ | 320 |
| \|Ω\| | 80 |
| symmetrised orbitals off the diagonal | 29 |
| trace off each copy injective on Ω | no, for all five copies |
| δ = deg x = deg y | 6 |
| W-degrees in G | 9–12 (gap holds) |
| diam G ≤ 2, diam Gᶜ ≤ 2 | yes, yes |
| typed-interlaced vertices | 20 of 20 |

The pair is hole-swapping: A = rot·C with rot ∈ Γ, so A ∈ Ω (r35 Claim 1(a)). The pair is
non-twin because A ≠ C.

**Faithfulness caveat.** The script prints the order of the *generated* subgroup, which is only
a lower bound for |Aut(J)|. The values |Ω| = 80 and 29 are correct only if
⟨gens⟩ = Aut(J). Equality does hold, by an argument the notebook does not write out:
- C_5 is prime, so by Lemma F0 the five copies are the maximal proper modules;
- every automorphism therefore permutes the copies, as an element of Aut(C_5) of order 10,
  and acts within copies through Aut(P_4) = ℤ_2;
- so |Aut(J)| ≤ 2⁵·10 = 320.

Sabidussi's wreath-product criterion gives the same bound, since P_4 is connected and
co-connected. The sentence "Γ = ℤ_2 ≀ D_5" should cite this argument.

The type checker `interlaced` encodes the notebook's κ and s_z faithfully. W⁻ = ∅ here, so only
the + coordinate shifts. Interlacing is checked in G only, as the notebook says.

**Leaf membership: not decidable from what was computed.** The script checks only the leaf's
first three conjuncts. I ran one extra computation on this explicit G (no enumeration). The
span of the walk vectors and the degree-class indicators has rank 11, so integral H1 has rank
11 ≥ 2, and the walk_degenerate conjunct ("H1 is not of rank ≤ 1") holds. The remaining
negated conjuncts are not evaluated: the no_h1 involution, phantom_and_mate, no_triple_window,
no_pointed_pair_no_switch, no_half_pure_no_two_card and the rest. Two more points:
- X is not shown to lie in the brief's residual case, because h.e. sets are not examined.
- No B with the MDS hypothesis is exhibited. So "survives every criterion" means only that
  the hypotheses of Claim B, Cor E1, Claim E(ii) for M = a copy, and Cor F1 fail. Claim E for
  other choices of M was not tested.

## RMS and the split

**(R3) is literally unsatisfiable, so RMS as written is vacuous.** This is a concrete flaw: a
missing binder. The "in particular" clause reads "for every union U of degree-run classes, Γ →
Aut(J[U]) is not onto or X ↦ X ∩ U is not injective on Ω". Take U = W, the union of all runs.
Then Γ → Aut(J) is onto, and X ↦ X ∩ W is injective, so the clause fails for every (J, C, A,
B). Repair: quantify over ∅ ≠ U ⊊ W, as in Cor E1. The main clause of (R3) carries M ⊊ W and is
fine.

**Should be stated.** CRN is not listed among (R0)–(R5). It does follow from (R3) with
M = {z} under the MDS hypothesis: the trace off {z} is injective on Ω, so some marked card map
at z fails to extend. The notebook should say so. The leaf's negated conjuncts are dropped.
That makes RMS stronger than the leaf needs, not weaker, and it covers only the gap
sub-case, as stated. (R5) is redundant, since the MDS hypothesis gives equal decks, but it is
harmless.

**The split.** Prime versus non-prime is exhaustive, but two of its descriptions overclaim.
- *RMS-module.* "The discrepancy is confined to one maximal module at a time (Cor E2)" assumes
  (★) for some non-singleton part. When every non-singleton part fails (★), Claim F gives no
  localisation at all. This can happen only when the minimum non-singleton size is 2, J has a
  singleton part, and every larger part also has an isomorphic-card part. That sub-case needs
  its own line in the split.
- *RMS-prime.* "The only handles are Claim B and Cor E1" omits Claim E for non-run sets M.

## Silent assumptions, by step

1. Cor B1 uses the MDS hypothesis (π) and B ∈ Ω without stating them.
2. Cor B2's "in particular" assumes the witness pair of z ∈ W^s lies in W^s.
3. RMS (R3) assumes U ⊊ W without saying so; as written, RMS is vacuous.
4. The RMS-module description assumes (★) holds for some part.
5. Example X assumes ⟨gens⟩ = Aut(J). This is true by F0, but the script does not show it.

No circularity found. Claim B uses r35 Claim 8 only for the final size count, and Claim E
reproves it. No step is a statement probe reported as a proof. The core claims A, B, E, F0 and
F stand as sketches.
