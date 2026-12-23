# Referee report: r37_nogap/profile_marking/notebook.md

Status: **sketch review**. This is a red-team referee report written in about 25 minutes. A
referee who finds no flaw has not accepted anything mathematically. Nothing here is checked.

## What I read and re-ran

- `CLAUDE.md` sections 1-3, `docs/lean-first.md`, `r37_nogap/brief.md`, and the notebook in
  full.
- The leaf's Lean statement (`desk.py status <leaf>`), read by hand.
- The frozen statement `S_…__pointed_pair_symmetric` (status **checked**) and the outline of its
  checked proof (`L_…pointed_pair_symmetric.lean`, `hex` at line 200, `hsq` at line 284,
  `hkey` at line 306).
- The Lean draft. The Scratch copy is byte-identical to `r37_profile_sep.lean.txt`.
- Compilation: `cd lean && lake env lean Recon/Scratch/<leaf>/r37_profile_sep.lean` exited 0.
  There were 8 warnings, all deprecations (`dif_pos`, `dif_neg`, `push_neg`,
  `Set.mem_setOf_eq`). `normalForm`, `intClass`, `intClass2` and
  `pointedPairSymmetric_of_intClass` depend only on `[propext, Classical.choice, Quot.sound]`.
  This is a local compile, not a gate verdict.
- The notebook's own controls: `check_classes.py` on TW8, CH11 and E10e, `check_example.py`
  and `check_wrong_coset.py`. They reproduce what the notebook reports.
- One extra fact on the notebook's own explicit graphs: the diameters of G and of its
  complement. No enumeration and no sampling.

I did not open r35 Theorem 10, r35 Claims 1-3 and 8, or r35 Prop 8. I used them as cited.

## Verdicts

### Priority 1: (W1), the four hole rules, and Theorem N

- **Claim 1** (pointed 2-deck): **correct**. Φ is a bijection on ordered pairs, and (a) and
  (b) follow by counting.
- **Claim 2** (colours): **correct, given r35 Theorem 10**. I checked the shadow set
  Δ = {(0,0,0,0), (0,1,0,0), (0,0,1,0), (0,1,1,1)}. Two qualifying types differ by an element of
  Δ − Δ. The β-coordinate is constant on a colour, which gives (e).
- **Claim 3** (soundness of the rules):
  - **Degree rule: correct.** deg_H(x′) = d is read from the edge count of the card.
  - **Walk-triangle rule (Theorem Q(a)): correct for n ≥ 4.** I checked the identities
    Σ_{t≠v}(deg² − deg²_{G−v}) = 2s(v) − deg v and ι_{G−w}(v) = ι(v) − (β, β·deg w + c, β·c).
    t(G) comes from Kelly's lemma with |V(H)| = 3 < n.
  - **Colour-degree rule (Theorem P): correct, given r35 Theorem 10.** It follows from Claim
    2(c) and (d).
  - **2-card rule (Theorem N step 1): correct.** s(J,G) = 2μ − 1 + e_0(G) and
    s(J,H) = 2μ − [J* ≅ J] + e_0(H). With e_0(G) = 0 this forces J* ≅ J and e_0(H) = 0. It
    needs m(F) = 2, which Claim 3 states only in the paragraph that follows the rules.
  - (a), (b) and (c): **correct.**
- **Claim 4(a)**, the claim that (W1) forces hole-swapping: **correct**. θ⁻¹ : G − y → F is
  itself a card map of G, so a = θ⁻¹(x) lies in every sound 𝒞(F). Under (W1), a is y or
  similar to y, which is hole-swapping by r35 Claim 1b. The consequence is that (W1) is
  never available for a non-hole-swapping pair, and the notebook says so.
- **Claim 4(b): correct, with a misattributed last sentence.** The θ-argument proves that an
  isolated pair other than {x, y} avoids x and y. It does not prove "the colour of {y, t} is
  also the colour of a pair at x". That sentence follows from cd(x) = cd(y) (Claim 2d), not
  from θ.
- **Theorem N: correct.**
  - Step 2: I re-derived u = ρ(y*) ∈ 𝒞_F from all four rules and ε* = ε from
    deg_F(αy) = d − ε*.
  - Step 3: ψ = ρ′∘(transport)⁻¹ maps x ↦ y, so ψ|_W ∈ Γ and B = ψ⁻¹C ∈ Ω.
  - (iii): I re-derived SaS ∪ Sa⁻¹S from the two cases of an isomorphism that preserves
    {x, y}.
- **Cor N1: correct.** Its Lean form `normalForm` compiles.
- **Cor N2: correct.** The notebook describes the second half of `good` as Aut(G − y)·x, which
  presumes hole-swapping. In general that half is Aut(G − y)·θ(y), but its size is k in
  either case, so the count is unaffected. The equivalence |bad| < |good| ⟺ μ = k, e_0 = 0
  holds.
- **Cor N3: correct.**
- **Theorem Q: correct.**
  - (b): a third vertex with card F imitates a hole at every w, so m(F) = 2. Imitation at
    w = x is exactly membership in 𝒞_F.
  - (c) and (d): correct.
- **Theorem P: correct, given r35 Theorem 10.** The case i = j excludes a third F-card. The
  claim that the degree gap implies the colour-degree gap follows from Claim 2(e).

### Priority 2: Theorem T and Theorem R

- **Theorem T: the mathematics is correct, but the bookkeeping wording is a gap.** The claim
  is that the checked class contains the normal form.
  - The checked proof derives the anchored pair by the same swap-injection (`hex`), then ψ,
    then `hsq`, and only then uses degree preservation (`hkey`). So the normal form is in the
    checked proof text and uses no degree gap. `pointedPairSymmetric_of_intClass` compiles,
    so the class of T is contained in the class of `IntClass`.
  - The checked module exports only `census_A`, `census_B`, `restrict` and the `extE*`
    helpers. `hex` and ψ are local `have`s.
  - So these phrases are wrong under the CLAUDE.md vocabulary: "the normal form itself is
    already in the checked library" (Continuation 1), "NF by a checked mechanism" (Claim 9,
    reading in the leaf), and "the statement stands on the checked mechanism". As a lemma,
    the normal form exists only as the **local Scratch compile** `normalForm`.
- **Theorem R: correct.** Here is how it fits together:
  - Under m(F) = 2 and (W1), every hypomorph is G(B, C, ε) with B ∈ Ω.
  - W-cards are matched with W-cards.
  - Claim 7 turns each card isomorphism into one that preserves {x, y}, and its restriction
    is a marked isomorphism J − z → J − πz. Conversely, marked isomorphisms extend.
  - The last step is Theorem N(iii).
- **Claim 5: correct.** I checked |X| = e(F) − e(J) and that Σ_X deg_J is constant on 𝒪_F. The
  square identity then leaves exactly |A∩C| = |B∩C′|.
- **Claim 6: correct.** The 2·deck(F) − [J] bookkeeping is right. G1 implies m(F) = 2 because a
  third F-vertex z gives W-pairs {z, t}. In (b), NF is used only to place H's holes at x, y.
- **Claim 7: correct.** Its soundness uses ε* = ε from Theorem N, and so needs (W1). (G1)
  implies (W2).

### Priority 3: Claim 9 (the failure shapes)

- **Exhaustive: correct, but tautological, and (F1) is redundant.**
  - With m(F) = 2: ¬(F2) is literally (W1), and ¬(F3) is literally (W2). Aut(G−w)·{x, y} ⊆
    PC(G−w) by soundness with H = G and Aut-invariance.
  - So ¬F2 ∧ ¬F3 already gives Theorem R. e_0 ≥ 1 only removes the 2-card refinements from
    the rules.
  - (F1) is therefore not a failure shape. It is a regime in which (F2) and (F3) are more
    likely.
- **The refinement of (F1): correct.** e_0(H) = e_0(G) − 1, and the count for J* rises by one.
  The vertex u = ρ(y*) passes the degree, walk and colour rules and is not similar to y.
- **"In every failure mode an R1 witness appears together with an isomorphism…" is a gap.**
  For (F1) with J* ≅ J in every hypomorph, no R1 witness is located by the argument. The
  sentence holds only because the pair is assumed to be in R1.
- **The 2-card-rigid sufficient condition is a gap at an exact inference.** The definition
  asks that every pair whose 2-card lies in 𝔻 is an Aut(G)-image of a pair that meets
  {x, y}. A pair {x, u} meets {x, y} itself, so the condition says nothing about it. The
  parenthetical "for a pair {x, u} with 2-card J it makes u similar to y in F" therefore does
  not follow.
  - With m(F) = 2, 2-card-rigidity is equivalent to (G1). (G1) gives (U1) but not (U2).
  - The claimed chain "rigidity ⟹ (U2) ⟹ NF" is unproved.
  - If that chain held, every pair satisfying (G1) would be hole-swapping (Claim 4a), and
    nothing in the notebook supports that.
- **Reading in the leaf: correct** (apart from the wording on "checked mechanism" noted under
  Theorem T). The leaf's negated T clause, read with Cor N2, gives ¬U1 ∨ ¬U2 ∨ (some g ∈ Γ
  changes a G-degree). The last alternative is the same as 1_A + 1_C not being Γ-invariant.

### Priority 4: Theorems S and K, Claim 8

- **S(a): correct**, and close to immediate from Claim 5.
- **S(b): correct.** For a hole-swapping pair, (Sep) is equivalent to the last conjunct of
  `IntClass`. Substitute g′ = g⁻¹a: in both, h ∈ Γ_C carries the hypomorph's u-neighbourhood
  to A.
- **S(c): correct.** With deg_G invariant under g, Σ_{g⁻¹A} deg_G = Σ_A deg_G, so
  |A Δ g⁻¹A| = 0. Hole-swapping is not even needed. `adj_of_count` compiles.
- **S(b′): correct**, and `glue_swap` compiles. The general sentence "for Γ cyclic of order 3
  and C not Γ-invariant, (Sep) fails" also needs A ≠ C. If A = C, (Sep) holds with h = 1.
- **S(d): plausible, not verified.** The anchored counts are deck invariants by inclusion and
  exclusion over G, G − x, G − y and J (Kelly, j + 2 ≤ n − 1). I did not check the "four
  cells" description for j = 2. The E9 separation reproduces in `check_wrong_coset.py`.
- **Theorem K: correct.**
  - The marked isomorphism J − z → J − v equals γ|_{J−z}, so γA and B agree off v.
  - |γA| = |B| because both lie in Ω, so γA = B. The same argument gives γC = C.
  - "For instance z clean" supplies the conclusion of Claim 7 directly rather than the
    PC-hypothesis. That is harmless.
- **Claim 8(a): correct** as a conditional.
- **Claim 8(b): gap.** The proof uses the equation of (a), so (b) needs (a)'s hypothesis that
  every W-card is marked. (b) does not state it, and neither does Outcome item 5.
  - For a non-hole-swapping pair, (W1) is impossible, so Claim 7 cannot supply the marking.
  - Claim 6(b) is stated under NF. Its proof would go through with e_0 = 0 and the
    Claim 5 form, but the notebook does not say so.
  - So "a normal form Γ_C\Γ/Γ_A for non-hole-swapping pairs" holds only under an unstated
    marking hypothesis (and r = 2).
- **Claim 8(c): correct but empty.** Deck invariants cannot separate hypomorphs. The proof
  does not show that hypomorphs of type {1,1} or {2,2} exist.
- **Side Lemma L: correct.**
  - Distinctness of [ζ^j−1 : ζ^k−1] follows from the multiset argument: j′ = j is forced, so
    k′ = k.
  - (p−1)(p−2) + 3 points exceed N.
  - The norm argument gives v = (ζ−1)^N w.
  - The thresholds for n = 16 and for n ≥ 21 check out numerically. For example, n = 17 fails
    because 7^{2.5} < 272.
  - The application rests on r35 Prop 8, which I did not read.

### Priority 5: MS1 to MS4

- **MS1: correctly stated, but "open exactly where (Sep) fails and J is card-rigid at no
  marked card" overstates.** (Sep±) and the anchored counts of S(d) close cases where (Sep)
  fails; E9 is an example. Read "exactly" as "at least".
- **MS2: stated correctly, but "MS2 is the reconstruction conjecture for these n-vertex
  graphs with one end vertex" is wrong as an equivalence.** The argument proves only one
  direction: equal rooted decks of (F, u) and (F, y), together with F−u ≅ F−y, make F_u^+ and
  F_y^+ hypomorphic. So reconstruction of those n-vertex graphs, with min deg F ≥ 2, implies
  MS2's rooted-deck half.
  - The converse fails at a concrete step. A card (F − z) + pendant at u can be isomorphic to
    (F − z′) + pendant at y without a rooted isomorphism. The reason is that F − z can have
    new degree-1 vertices, so the pendant is not marked.
  - MS2 also has a second half, "the deck decides the double coset", that the end-vertex
    link does not touch.
  - The Harary-Palmer attribution is correctly flagged UNVERIFIED.
- **MS3 and MS4: correctly stated** as open statements.

## Lean draft

- **`normalForm` says what Cor N1 says.**
  - Its hypotheses are verbatim the 2nd and 3rd conjuncts of Theorem T, plus n ≥ 3, u ≠ v
    and `Hypomorphic G H`.
  - Its conclusion: H with Φ is G away from u. The Φu-neighbourhood is Φ(g⁻¹A), adjacency
    between u and v is kept, and |C ∩ g⁻¹A| = |C ∩ A|.
  - It gives B = g⁻¹A ∈ Γ·A. That equals Ω only because κ gives hole-swapping, which the
    statement does not spell out. The notebook's sentence is accurate.
  - It is a genuine normal form, not vacuous.
- **`IntClass` and `IntClass2` say what Theorem S(b) and S(b′) say.** Spelled out:
  - The keep branch reads h⁻¹C = C and h⁻¹A = g⁻¹A.
  - The swap branch reads h⁻¹C = g⁻¹A and h⁻¹A = C.
  - `intClass_of_intClass2` and `pointedPairSymmetric_of_intClass` give
    class(T) ⊆ class(IntClass) ⊆ class(IntClass2).
  - There is no circular import. The draft imports only Mathlib and the checked T module.
  - `theorem intClass2 : IntClass2` is a real proof of `ClassReconstructible` for the
    candidate class, not a statement probe.
  - The draft is not in gate form: it has a `def` for the class, `#print`, and a module
    comment.
- **Is `IntClass2` new content? Mostly no. It is a bookkeeping split of the kind the brief
  lists as closed.**
  - Its last conjunct says exactly that every normal-form candidate surviving the one
    invariant |C ∩ B| (the `hsq` identity, already in the checked proof) lies in
    SgS ∪ Sg⁻¹S.
  - The residual "leaf ∧ ¬IntClass2-predicate" is the leaf with that obstruction named.
  - The reusable part is `normalForm`, a lemma that could be extracted from the checked
    proof.
  - The notebook itself concedes the bookkeeping-split point.
- **The TW8 and CH11 controls are not in the leaf.** I checked the diameters on the
  notebook's own graphs:

  | Graph | diam G | diam Gᶜ | Leaf requires diam G ≤ 2 |
  |---|---|---|---|
  | TW8 | 4 (5 to 0) | 2 | fails; TW8 also has an end vertex |
  | CH11 | 3 | 2 | fails |
  | CH11b | 3 | 2 | fails |
  | CH11c | 3 | 2 | fails |

  - E9 and E10 fail on the complement (diam Gᶜ = 3).
  - E10d satisfies both diameter clauses but is outside the leaf by its degrees (4 and 6
    only), as the notebook notes.
  - E10e satisfies both diameter clauses but satisfies T's predicate at (3, 6) and (4, 5).
    Since the leaf negates that predicate, E10e is excluded.
  - So **no exhibited graph lies in leaf ∩ class(IntClass2)**. Whether that intersection is
    nonempty is undecided, so there is no evidence that `IntClass2` shrinks the leaf.
  - The recommendation "IntClass2 is the one to propose … covers non-similar repeated pairs
    (CH11)" rests on a control that lies outside the leaf.

## Can (W1) or (W2) be derived from the leaf?

**Neither.**
- (W1) forces hole-swapping (Claim 4a). No leaf clause forces an R1 pair to be hole-swapping.
- For hole-swapping pairs, the leaf's negated T clause gives only ¬U1 ∨ ¬U2 ∨ (a
  degree-changing g). That does not bear on (W1) in either direction.
- The leaf's first negated clause supplies 2-card coincidences with different adjacency at
  every degree. That pushes towards (F1) and (F3) and does not exclude them.
- (W2) is a per-card statement about automorphisms of the cards, and no leaf clause speaks to
  it.
- The notebook agrees ("Nothing in this notebook decides").

## Bottom line

The core mathematics survives: Theorem N, the four hole rules, Claim 4a, Theorems Q, P, R, S
and K, and Claims 1, 2, 3, 5, 6 and 7. I found no false theorem. The defects are:

1. The 2-card-rigid ⟹ (U2) inference in Claim 9.
2. The missing marking hypothesis in Claim 8(b), and in Outcome item 5.
3. Overstatements:
   - "the normal form is in the checked library";
   - "MS2 *is* the reconstruction conjecture for one-end-vertex graphs", which holds in one
     direction only;
   - "MS1 open exactly where";
   - (F1) presented as a failure shape.
4. The Lean increment `IntClass2` is a bookkeeping split with no exhibited leaf member.
