# Referee report, Part II: r38_marked/residual/notebook.md §§6–10

Status: **sketch review**. This is a red-team referee report on a paper notebook. Nothing in
it is checked, and nothing here makes any step refuted. No Lean exists for these claims; the
Lean-first rule is suspended for round 38 by the brief.

Read: `CLAUDE.md` §1–3, `r38_marked/brief.md`, `referee.md` (Part I report) in full, the notebook
in full (Part I for the definitions, Claims E, F0, F; Part II §§6–10 line by line),
`check_modkelly.py` in full, `r36_chirality/relevance/notebook.md` §2, Lemma 1, Lemmas 2–3,
Theorems 4–7 and Proposition 10, `r38_marked/orbitals/notebook.md` O1–O8 and its Example X
paragraph, and the clause N13 in the leaf's Lean statement (`lean/Recon/Statements/S_<leaf>.lean`).

Reproduced: `python3 check_modkelly.py` (1.5 s) and `python3 check_c5p4.py` (0.2 s). Their
output matches the blocks quoted in the notebook line by line. No enumeration and no sampling:
the only extra computation is the hand-built labelling of ℤ_7 under item 6, checked by hand.

## Verdicts

| Item | Verdict |
|---|---|
| (1) Part I referee items, §6 | all genuinely fixed; two small wording slips (R3 "no marked card map extends"; Fact 2 phrasing) |
| (2) Fact 1, Fact 2 | correct (Fact 2's stated reason needs the transported-partition argument) |
| (2) Theorem MK (a) | correct |
| (2) Theorem MK (b) | correct |
| (2) Theorem MK (c) | correct |
| (3) Lemma C5 | correct; every case checked |
| (3) Corollary MK1, Example X | correct; Example X is decided on paper (and was already decided by the sibling line, O3(a)/O8(b)) |
| (3) `check_modkelly.py` | consistency check inside the labelled-quotient model; **not** an independent check |
| (4) Claim G, regular/exotic split | correct; the (c) "for instance" is loosely worded |
| (5) corrected RMS, four-way split | correct and exhaustive (exotic ⊂ mixed); the "|I| = 1" stopping point is mis-described; RMS omits O3(d) |
| (5) MCS | correctly stated as a sufficient target; stronger than needed (any i_0, not only card-rigid ones) |
| (5) leaf conjuncts on X's G | ¬N13's reason is incomplete (τ = id); conclusion still right |
| (6) C_k obstruction, §10 | the claim is true for k = 7, but the notebook's argument does not prove it; an explicit labelling below does |

## (1) The Part I referee items

Item by item against `referee.md`:

- **Cor B1** (missing hypotheses): fixed. §6.2 states it under the hypotheses of Claim B and
  defines "marked-card-rigid at z".
- **Cor B2** "in particular" clause: fixed. §6.3 gives exactly the repair from the report.
- **Claim C bullet 3** and **short answer 1**: fixed. §6.1 withdraws the type-constancy along
  Kocay paths and attributes the typed interlacing to Claim B, not to CRN.
- **Claim E for M = {z}**: fixed (§6.4).
- **Example X, ⟨gens⟩ = Aut(J)**: fixed (§6.5). The bound |Aut(J)| ≤ 10·2⁵ goes through F0.
  F0 needs only the explicit partition into five copies with quotient C_5, not Gallai.
- **Example X, leaf membership**: partially addressed (§7, "Leaf conjuncts"). It is moot once
  MK1 holds. See (5) for one slip there.
- **RMS (R3), missing binder**: fixed. §9 has ∅ ≠ U ⊊ W.
  *Slip:* the new "in particular (M = {z}) no marked card map extends" does not follow from
  (R3). (R3) with M = {z} says only that *not every* marked card map at z is induced by Γ. The
  stronger statement is true in any counterexample (r35 Claim 8: one extending marked card map
  already gives γ). So the hypothesis is harmless as a WLOG, but the derivation is misattributed.
  "J is card-rigid nowhere" does follow, because φ_z exists at every z.
- **RMS-module overclaim / the sub-case where (★) fails everywhere**: fixed by §8 and the
  four-way split.
- **RMS-prime handles**: fixed. Claim E for arbitrary M is added.
- **Gallai**: still cited without the source being opened, so it stays **UNVERIFIED**. Claim F,
  Claim G and Theorem MK in the "maximal proper modules" form use it. MK1 does not need it: it
  starts from an explicit partition with prime quotient, and F0 suffices.

## (2) Fact 1, Fact 2, Theorem MK

**Fact 1(a).** Correct. γ ∈ Aut(J) permutes the maximal proper modules, induces q ∈ Aut(Q), and
restricts on each part to an ordered-bicoloured isomorphism. Conversely, part isomorphisms
along q assemble, because adjacency between parts is that of Q.

**Fact 1(b).** Correct. For z ∈ M_i with |M_i| ≥ 2, the family 𝒫_z = {M_j (j ≠ i), M_i − z} is
a partition of W − z into non-empty modules of J − z with prime quotient Q and k ≥ 4 parts. By
F0 it is the set of maximal proper modules. A card isomorphism maps 𝒫_z onto 𝒫_{z′}, induces
q ∈ Aut(Q), and carries the damaged labels with one global fix/flip choice. (★) is not used.

**Fact 2.** The conclusion is correct. The stated reason, "at most k − 1 maximal proper modules
or none", is not literally right. If Q − i is not prime, J − w can have overlapping maximal
proper modules, or many of them. The correct argument is the one in Claim F, and it should be
cited:
- if J − w ≅ J − z with z ∈ W_I, then J − w carries a partition into k maximal proper modules
  with prime quotient, transported from J − z;
- by F0, each of the k − 1 sets M_j covering W − w lies inside one part;
- k − 1 sets cannot meet k disjoint non-empty parts, a contradiction.

**Theorem MK(a).** The modular Kelly double count is correct. I re-derived each piece.

- *Σ(R) is a deck invariant.* s(R, t^{i,z}) depends only on the class of t^{i,z} under
  Aut(Q) × ⟨bar⟩, because R is closed under graph isomorphism of sub-quotients and under the
  global bar. That class is a function of the marked card, by Fact 1(b). π maps W_I onto W_I
  (Fact 2). So Σ_t(R) = Σ_{t′}(R).
- *The quotient position is recoverable from the card.* This is exactly F0 applied to 𝒫_z:
  - the card's maximal proper modules are its parts;
  - the damaged part M_i − z is identified up to Aut(Q) together with everything else;
  - no separate recovery of i is needed, because s(R, ·) is Aut(Q)-invariant.
- *Split i ∉ S.* For S with t|_S ∈ R, the number of cards (i ∈ I, z ∈ M_i) in which S is intact
  is Σ_{i∈I−S} σ_i. On undamaged labellings, "label of size ≥ 2" is equivalent to "position in
  I", so this equals ω(R) = |W_I| − Σ_{size ≥ 2 labels of R}. That depends only on R. ω(R) is
  used only against s(R, t), so damaged labels of size 1 cause no ambiguity.
- *Split i ∈ S.* The count d(R⁺, R) is well defined on the class R⁺:
  - "a type determines the multiset of its card types";
  - card-taking commutes with bar;
  - R⁺ and R live on the same m positions.
- *Induction.* For m < |I|, every S of size m misses some i ∈ I, so ω(R) ≥ 2 whenever
  s(R, t) or s(R, t′) ≠ 0. The sizes σ are common to t and t′ (same J, same partition).
  Downward induction on total size, from above |W|, closes the argument.
- *m = 1.* The m = 1 statement is the multiset of swap classes, which needs |I| ≥ 2.

**Theorem MK(b).** Correct. For I = [k], the classes on k − 1 positions are the cards of the
labelled quotient, with one global bar per card.

**Theorem MK(c), "up to one global bar" and the half-swap.** Correct.
- By (b), the card of (Q; t) at i_0 occurs among the cards of (Q; t′).
- Card-rigidity of Q at i_0 extends the matching ρ to q ∈ Aut(Q). The global bar is absorbed
  by replacing t′ with bar(t′∘q), which Fact 1(a) allows.
- Then t′ = t off i_0, and (a) with m = 1 (1 < k) gives t′_{i_0} ∈ {a, ā}.
- The flip at i_0 is exactly the labelling of the module half-swap
  (J; {(A − M) ∪ (C ∩ M), (C − M) ∪ (A ∩ M)}).
- The two-position argument checks out. Pairs avoiding i_0 are common to t and t′. The global
  bar gives orb{ā, l} = orb{a, l̄}. For chiral a, l ↦ orb{a, l} is injective: {a, l} = {ā, l̄′}
  forces a = l̄′ and l = ā, so l = l′. So the label multiset on each adjacency class
  N_α(i_0) is bar-invariant.
- No hidden assumption: a and the t_j need not be distinct.

**Relation to the orbitals line (O3, O6, O8).** Theorem MK(a) does **not** duplicate O6.
- O6(a) is Kelly's count for *all* induced swap-coloured subgraphs on ≤ |W| − 1 vertices.
  MK(a) counts only unions of whole modules, indexed by quotient positions. Neither is derived
  from the other in either notebook, and I see no one-line derivation: a subset U that induces
  a given pattern need not be a module union. The mechanism (Kelly's double count) is shared.
- MK(c)'s chirality step is the injectivity argument of r36 Theorem 4 / Lemma 3. It is not
  O6(c)'s outer-product sign argument.
- Suggestion: O6(b)–(c)'s product trick, applied to sub-quotient counts, could give the
  unsymmetrised labelled-quotient counts up to about k/2 positions. That would bear directly
  on MCS.
- Example X was **already decided** by the sibling line: O3(a) applies because (J; C) is
  card-rigid at 10 of 20 vertices, and O8(b) applies as well, both via `check_example_x.py`.
  Part II does not cite this. MK1 is strictly more general: every C, every A and B (no orbit
  hypothesis), and every J with quotient C_5 and non-singleton parts.
- The corrected RMS should also carry O3(d) (N5′: (J; C) is card-rigid nowhere and no C-h.e.
  set separates Ω). That condition is strictly stronger than (R3)'s CRN and is already argued
  on paper next door.

## (3) Lemma C5, Corollary MK1, Example X

**Lemma C5.** Correct. I checked every case.
- *Normalisation.* The 4-position cards are labelled P_4's. Every isomorphism P_4 → C_5 − i′
  extends, since C_5 is card-rigid. So t′ = t on 1..4 after D_5 × bar.
- *Pair conditions.* Each of {x, y} = {x̄, ȳ} gives exactly E1/E2 (and F1/F2). Exhaustive: if
  x = x̄ then y = ȳ, and the subcase x = y is E1.
- *E1F1.* The reflection gives bar(t∘q) = t′, verified coordinatewise.
- *All four achiral.* t′ = bar(t).
- *Remaining cases.* E2F1 and E1F2 with an achiral member force all four labels achiral, so
  the two remaining cases are exactly the ones treated.
- *E2F1, b = t_2.* The only P_3-triples through 0 are {4,0,1}, {0,1,2} and {0,4,3}. The first
  is common because p and r are achiral. The middle label separates p from r. All four
  candidate maps fail. (The "both" case reads a = b̄ = ā or a = b = ā, depending on which side
  the map is applied to. Either is false.)
- *E1F2, b = t_1.* Reversal would match a chiral end with an achiral one, so only the identity
  and bar remain, and both fail.
- No distinctness of a and b is assumed anywhere.

**Corollary MK1.** Correct, given MK(b), Lemma C5 and Fact 1(a). It needs only an explicit
partition with quotient C_5 (F0), not Gallai. For the consequence about G, the right citation
is r36 Lemma 1 (no repeated card; H ≅ G(B, C, ε) with B ∈ Γ·A and equal swap-coloured decks),
not r35 Claim 7. MK1 covers arbitrary swap-colourings, so it applies. "Every G with a gap pair
and such J is reconstructible" then follows at sketch level.

**Example X is genuinely decided** (sketch), for every B and for this and every other C.

**`check_modkelly.py` is not an independent check.** It works entirely inside the
labelled-quotient model:
- the marked decks in (3) are computed as damaged labellings modulo D_5 × bar, which
  presupposes Fact 1(b) and F0;
- no graph isomorphism between cards of J is ever computed;
- (1) tests the converse of Fact 1(a) on the 80 sets, using ⟨gens⟩ = Aut(J), which is proved
  in §6.5;
- (2) shows that for this C the m = 1 label multiset already separates the 29 orbitals, which
  is true in the model;
- (4) computes Stab_Γ(A, C) = 1 and finds no exchanging element. Given the gap, this gives
  Aut(G) = 1.

So the script is a consistency test of the model and of the bookkeeping. It is evidence for
nothing beyond this one C.

## (4) Claim G and the regular/exotic split

- **(a)** Correct. Claim F's proof after "q(i) = i′" uses (★) only to force q(i) = i′. The
  non-singleton location of v is Fact 2, which is unconditional. The q-cycle isomorphism chain
  and the assembled γ go through unchanged.
- **(b)** Correct. φ(M_i − z) = M_j is a full part, M_l maps onto M_{i′} − v, and σ_{q(i)} =
  σ_i − 1, so q does not preserve σ.
- **(c)** Correct, but the "for instance" is loosely worded. The second alternative ("no part
  of size σ_i − 1 in the Aut(Q)-orbit of i") is not an instance of "every automorphism
  preserves σ". It is a separate sufficient condition, and it is valid.
- **(d)** Correct. MK uses only Facts 1 and 2.
- **RMS-exotic** is a correct necessary description. It forces m = 2 and a singleton part (the
  minimal-size remark of Claim F), every part failing (★), and an exotic q available at every
  i ∈ I. If some i has no exotic q, every card map at M_i is regular and the module is handled
  as in "mixed". The |I| = 1 exotic shape (a prime Q with i blown up into twins, Aut(Q) moving
  i) is right. The fork tree is an instance.

## (5) The corrected RMS and the stopping points

**The four-way split.** It is exhaustive: prime, or the Gallai partition with k ≥ 4 has all
parts non-singleton, or some of each. "Exotic" is a sub-case of "mixed", which is harmless
under "one of".
- *full-module.* Correct: MK(b), MK1 (Q ≠ C_5) and MK(c).
- *mixed.* Correct (MK(a) with m < |I|, Claim G(a), Cor E2, Cor F1).

**MCS.** Correctly stated as a *sufficient* target. Full-module with Q card-rigid at i_0 →
(MK(c)) 𝔍′ ≅ 𝔍 or ≅ the flip at i_0, with equal proper counts → (MCS) the flip is equivalent
to t → MDS.
- It is stated for every position i_0. The reduction needs it only at positions where Q is
  card-rigid. The stronger form may fail for no good reason; restrict it.
- "It follows from coloured reconstruction" is an uncited, unused remark. Coloured
  (vertex-labelled) reconstruction is not a known theorem: flag it UNVERIFIED or drop it.

**RMS-prime** is correctly left open.

**The |I| = 1 case is mis-described in the stopping point.** "RMS-exotic / mixed with
|I| = 1 (a prime graph with one doubled vertex)" conflates two cases.
- Mixed with |I| = 1 is a prime Q with one position replaced by an *arbitrary* module M,
  |M| ≥ 2.
- The twin shape is forced only in the exotic sub-case, where (★) must fail and so m = 2.
- In the non-exotic |I| = 1 case, Claim G(a) and Cor F1 still leave J[M] CRN, with two members
  of Ω differing only inside M. That is a different residual from the twin one. Both should be
  listed.

**Leaf conjuncts on X's G (§7).** The reason given for ¬N13 is incomplete.
- In the Lean clause, τ ranges over `Fin n ≃ Fin n` with τ(τx) = x, so τ = id qualifies.
- τ = id witnesses N13 exactly when integral H1 = 0.
- ¬N13 therefore needs Aut(G) = 1 **and** H1 ≠ 0. The second is supplied by the rank-11
  computation recorded for ¬N11.
- The conclusion stands, but "Aut(G) = 1, so there is no involution" is false as worded.
- This is moot after MK1.

## (6) The C_k (k ≥ 7) obstruction, §10

The notebook's sentence is true, at least for k = 7. Its argument shows only that the two
triples {0, 1, ±3} carry no information. It does not exhibit t, t′ with equal counts on ≤ 3
positions. Here is a complete hand-built instance (no search).

**The labelling.** k = 7, t = (a, p, q, b, b̄, q, r), with:
- a and b chiral, a ∉ {b, b̄};
- p, q and r achiral, p ≠ r.

t′ is the flip at 0.

**Counts on ≤ 2 positions agree.** The multiset of swap classes is the same. The pairs at
distances 1, 2 and 3 are {p, r}, {q, q} and {b, b̄}. Each is bar-invariant.

**Counts on 3 positions agree.** Barring the non-0 labels changes t only at positions 3 and 4
(b ↔ b̄).
- Triples through 0 that avoid {3, 4} are unchanged.
- {0, 3, 4} is K_2 + K_1 with edge 3–4, which is symmetric in b and b̄.
- Triples {0, 3, x} correspond to triples {0, 4, y} through 1 ↦ 1, 6 ↦ 6, 2 ↦ 5, 5 ↦ 2.
  This correspondence preserves adjacency to 0, adjacency to 3 versus to 4, and labels
  (t_2 = t_5 = q). I checked all four cases in C_7.

**Not equivalent.** ā occurs only at position 0 of bar(t). So an equivalence fixes 0 and is
either the identity (which needs b = b̄) or the reflection (which needs p = r).

So the C_5 mechanism, a P_3 through 0 linking a chiral pair via an achiral vertex, has no
3-position replacement at distance 3. Larger sub-paths are needed, as §10 says.

## Silent assumptions, by step

1. §9 (R3): "no marked card map extends" is attributed to (R3); it actually comes from r35
   Claim 8.
2. Fact 2: "at most k − 1 maximal proper modules" assumes a partition structure for J − w.
   The valid argument transports the partition from J − z.
3. MK1 → G reconstructible: it cites r35 Claim 7. The step it uses is r36 Lemma 1.
4. §7, ¬N13: it assumes "no non-trivial involution" suffices. The identity also has to be
   excluded, through H1 ≠ 0.
5. §9 stopping point: it assumes |I| = 1 forces twins. That holds only in the exotic case.
6. MCS: quantified over every i_0. Only card-rigid i_0 are needed.

No circularity: MK uses only F0, Facts 1–2 and Kelly-type counting, and MK1 needs no Gallai. No
statement probe is reported as a proof. The core of Part II (Facts 1–2, Theorem MK (a)–(c),
Lemma C5, MK1, Claim G) stands as a sketch. Nothing here is checked.

---

# Part III

Scope: notebook §§11–12 (Part III), `check_p4_patterns.py` and `check_petersen_p4.py`, both
read in full and re-run. The outputs match the notebook line by line (0.05 s and 0.11 s). No
other computation was done. The O3(a) argument of the orbitals line was re-derived here; the
rest of that notebook is unrefereed.

## Verdicts

| Item | Verdict |
|---|---|
| O3(a) as used in §11; the 10 rigid vertices of Example X | correct; the F^C list matches the script (2+4+2+2+0) |
| Claim F^C | correct |
| Corollary of F^C (N5′ in module language) | correct |
| P_4 pattern claim | correct, with a faithful script |
| P_5, house are card-rigid nowhere | correct; also checked by hand |
| Corollary MK2 and its use of MK(c) | correct |
| "C_6 goes through like C_5" | correct |
| Example Y | correct; closed by MK2. Two printed lines are assertions, not checks |
| Choice of C_Q by scanning S_5-classes | outside the spirit of the rule, harmless to the result |
| Necessary conditions for a non-prime residual instance | correct; one stronger condition is missing |

## Claim F^C

The proof goes through with coloured isomorphisms:
- Fact 2 puts v in a non-singleton part, unconditionally.
- q ∈ Aut(Q) carries c_j to c_{qj}.
- φ(M_i − z) cannot be a full part M_j with j ≠ i′, by (★_C). It cannot be M_i for i ≠ i′, by
  size.
- The q-cycle gives a coloured λ, so γ ∈ S.
- (⟸): γ⁻¹φ̂ is a coloured card map of the part. It extends to λ′, and φ̂ = γ(λ′ ∪ id) ∈ Γ.
- (⟹): extend by the identity. The extension fixes W − M_i pointwise, so it restricts to a
  coloured automorphism of the part.
- "(★_C) is automatic when all parts have the same size" holds, since a card has σ − 1
  vertices.

**The P_4 pattern claim.** The script tests every coloured card isomorphism f : (P_4 − z; X − z)
→ (P_4 − v; X − v) for extension f ∪ (z ↦ v). Its extra condition [z ∈ X] = [v ∈ X] is
automatic by size, so the encoding is faithful. The output is: ∅ and the full set are rigid
nowhere, and each of the other 14 patterns is rigid at ≥ 2 vertices. That matches the claim. A
brute force over the 16 colourings of one fixed 4-vertex graph is a finite check, not
enumeration in the banned sense.

For P_5 and the house I checked by hand:
- **At the end vertex 0:** the reversal of P_5 − 0 moves N(0) = {1} to {4}.
- **At vertex 1:** P_5 − 1 → P_5 − 3 via 0 ↦ 4, (2,3,4) ↦ (0,1,2). It moves {0,2} to {4,0} ≠ N(3).
- **At the middle vertex 2:** the swap 0 ↔ 1 moves {1,3} to {0,3}.
- **House:** complementation preserves card-rigidity.

## Corollary MK2

Correct. MK(c), with I = [k] and Q card-rigid at i_0, leaves two outcomes: 𝔍′ ≅ 𝔍, or 𝔍′ ≅
the half-swap at M_{i_0} with t_{i_0} chiral. So an achiral t_{i_0} excludes the second outcome
directly. The half-swap's classes have sizes d ± (|C ∩ M| − |A ∩ M|). A swap-coloured
isomorphism preserves the multiset of class sizes, and 𝔍′ has sizes {d, d}. So a size
imbalance at i_0 also excludes it. MK(c) is used exactly as stated.

The regular-Q consequence is correct, because regular implies card-rigid at every position
(r35 Theorem 8′). In that case every label must be chiral and size-balanced. Example X at
position 0 has sizes (|A ∩ M_0|, |C ∩ M_0|) = (0, 2), since A = rot C. So MK2 closes it there.

## Lemma C5 for C_6

Correct. I checked the steps:
- C_6 is prime and regular, so it is card-rigid and the normalisation works with 5-position
  counts (5 < |I| = 6).
- The distance-3 pair is the single position 3, so t_3 is achiral. This is needed both for the
  reflection case and for the all-achiral case.
- The induced P_3's through 0 are exactly {5,0,1}, {0,1,2} and {0,5,4}, the consecutive
  triples, so the two chiral cases are verbatim. The middle labels p ≠ r, and the
  achiral-end argument, still apply; t_3 = s plays no role in them.

## Example Y = Petersen[P_4], C = C_Q × P_4

All of the following hold:
- Petersen is prime. This is a direct module check of one 10-vertex graph.
- J and Jᶜ are connected: Petersen and its complement L(K_5) are connected.
- The J-degrees are 12 + {1, 2}.
- By F0, the ten copies are the maximal modules, so Γ = ℤ_2 ≀ S_5.
- C is a union of copies, so the inner flips fix every member of Ω, and Ω is the blown-up
  S_5-orbit: 60 sets and 22 symmetrised orbitals.
- At every z the script exhibits a colour-preserving automorphism of J − z, supported on the
  copy of z, that moves N(z). So **J and (J; C) are card-rigid nowhere**, and O3(a) does not
  apply.
- The gap holds trivially: the W-degrees are at most 16 and δ = 20.
- Both diameters are ≤ 2 for 21 of the 22 orbitals. The one failure is |A_Q ∩ C_Q| = 0: with
  ε = 0 and A ∩ C = ∅, x and y have no common neighbour.

**Is Petersen card-rigid at a position, as MK2 needs?** Yes, at every position, because it is
3-regular. In Petersen − i, N(i) is exactly the set of degree-2 vertices. The script only
*prints* this sentence, and also prints "chiral labels ... size difference 4" as a literal
string; neither is computed. Both are true on paper:
- the labels are (P_4; M or ∅, M or ∅);
- (M, ∅) and (∅, M) are chiral with size difference 4;
- (M, M) and (∅, ∅) are achiral.

So MK2 applies at every position, and it closes Y for every A and B ∈ Ω. In fact it closes
every whole-copy C_Q.

**The choice of C_Q.** The marks were chosen by scanning the S_5-classes of 5-subsets of
Petersen positions. That is a search over *instances of the statement under study*, namely
pairs (J, C) for MDS, although J is fixed and hand-built. It is not a graph enumeration, so
it is within the letter of the brief. It is outside its spirit, and it is not reproducible:
no script records the scan. It is harmless, because the conclusion does not depend on it.
MK2 closes Y for every whole-copy C_Q; the scan only served to defeat r35 Claim 4 with tied
intersection sizes. Recommendation: record the scan, or state that any whole-copy C_Q with
tied intersections would do.

## Necessary conditions for a non-prime residual instance

Under the stated assumptions (all modules non-singleton, (★_C), Q regular), conditions (1)–(3)
follow:
- (1) comes from O3(a) and F^C.
- (2) comes from MK2 at every position.
- (3) comes from MK1, the C_6 version of Lemma C5, and MK(b)+(c).

**Missing, and stronger than (3).** By MK(c), at each position i the hypomorph satisfies
t′ ~ flip_i(t). So all k flips flip_i(t) must be **pairwise equivalent** under
Aut(Q) × ⟨bar⟩, not merely each hypomorphic to t. This is free, and it should be listed.

The module shape K = P_5 ⊔ house checks out:
- (★_C) holds because all parts have equal size.
- (K; P_5-component) is coloured-CRN: use the P_5 card maps, which preserve the colour, and
  the identity on the house.
- The label is size-balanced (5 = 5) and chiral, since P_5 ≇ house.
- A ∈ Ω then needs other modules with C on the house component. That is consistent.

My k = 7 example in Part II item 6 uses achiral labels, so it does not bear on the new
"every t_i chiral" next lemma. That lemma remains open.

Slips: none affecting a conclusion. Two items are presentation only:
- the two printed-not-computed lines of `check_petersen_p4.py`;
- the unrecorded C_Q scan.

Nothing is checked.
