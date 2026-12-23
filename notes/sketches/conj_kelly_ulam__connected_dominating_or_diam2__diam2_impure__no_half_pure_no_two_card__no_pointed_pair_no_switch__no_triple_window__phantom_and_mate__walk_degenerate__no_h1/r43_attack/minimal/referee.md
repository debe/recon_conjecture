# Referee report: r43 line "minimal" (`notebook.md`)

Referee: red team, paper review, about 25 minutes. Nothing here is checked. Nothing in the
notebook is compiled, and it does not claim to be. If no flaw is found, the result is a
development handoff, not acceptance.

## What I did

- **Read:**
  - CLAUDE.md §1–3, `r43_attack/brief.md` and `notes/open_core.md`;
  - the full notebook;
  - r35 `open_pair_orbits/notebook.md`: Claim 5, Claim 7, Prop 8, Claim 9, Theorem 10 and Cor 10a;
  - `referee.md` and `referee_2.md` (Theorem 10 is refereed correct there).
- **Read in the ledger** with `desk.py status`, as Lean text and not as prose:
  - the leaf's Lean statement;
  - `pure_degree_class`, `level_half_pure`, `two_card_narrow`, `walk_degree_corank_one` (all checked).
- **Checked the notebook's clause decodings** against that Lean text.
- **Computed on named graphs only** (no enumeration and no sampling). The script is
  `referee_srg_check.py` (beside this file). For each S below, it evaluates the literal Lean
  predicates of three checked siblings on G = S − v: P = pure_degree_class, D = level_half_pure,
  N = two_card_narrow. The graphs are:
  - Paley(9), Paley(13), Paley(17) and Paley(29);
  - the Shrikhande graph (16,6,2,2);
  - Chang graph 1 (28,12,6,4).
- **Further named-graph checks** (scratchpad, not archived):
  - for Shrikhande − v: the integral-H1 rank and every involutive automorphism;
  - for Shrikhande − v and Chang-1 − v: automorphism orbits compared with card types.
- **Literature:** one arXiv API query ("reconstruction" ∧ "strongly regular" ∧ "vertex"). It
  returned one hit, which was irrelevant ("Graph reconstruction from connected triples").

## (1) Proposition F (Claim 8): correct relative to r35 Theorem 10. Relevance to the leaf is not shown.

**Step by step.**
- **Step 1: correct.**
  - B = N_S(v) is the class of vertices of degree k − 1. The degree classes are non-empty because
    the conditions exclude complete S (ν − 2k + λ = 0), empty S (μ = 0) and disjoint cliques
    (μ = 0). Complete multipartite S is also excluded (ν − 2k + λ = 0).
  - codeg_G = codeg_S − [both in B].
  - The D2 bounds μ − 1 ≥ 1 and ν − 2k + λ − 1 ≥ 1 hold.
  - Reproduced: Paley(13), Paley(17) and Paley(29) minus a vertex are D2 and DSR. So are Paley(9),
    Shrikhande and Chang-1 minus a vertex.
- **Step 2: correct.**
  - It needs only Claim 3, that is r35 Cor 10a: equal profile multisets, so the same φ on the
    same domain. That needs n = ν − 1 ≥ 8 and G in D2, which step 1 gives.
  - |B'| = k comes from the degree sequence.
  - x ∈ B' ⟺ x ∈ B comes from |N'| = e − e(F).
  - Re-derived: the parenthetical claim (S' is an SRG) is also correct, with codeg(v,t) = λ or μ.
- **Step 3: correct.**
  - 1_N + 1_B = 1_{N'} + 1_{B'} on V(F) follows from k-regularity of S and S'.
  - For t ∈ Δ⁺, the two codegree identities hold, and the same adjacency gives 1_N = 1_{B'} on
    V(F) − t. Since t lies in both sets, 1_N = 1_{B'} on all of V(F), hence N' = B ∩ V(F).
  - Δ⁻ is symmetric, with 1_B = 1_{N'}.
- **Step 4: correct.**
  - Card isomorphisms of a regular graph extend.
  - If g moves v to w, then G ≅ S − w ≅ H. If g fixes v, it preserves N_S(v). It needs
    ν − 1 − k ≥ 1, which holds.
- **Reliance.**
  - It depends on Theorem 10 only, through Claim 3.
  - It does **not** use Theorem E (E1–E4). The "two-degree form" paragraph after the proof uses
    only E3's notation.
  - Theorem 10 is a refereed sketch, not checked. Every conclusion is therefore conditional.

**Minor.**
- The Paley family satisfies the hypotheses already at q = 9 (λ = (q−5)/4, μ = (q−1)/4). The
  notebook says q ≥ 13.
- The notebook's sanity script is not archived beside it. `referee_srg_check.py` reproduces it.

**Already in checked classes (the main finding).** The leaf conjoins the negations of these
classes, so a graph in any of them is not in the leaf.
- **Paley(9), Paley(13), Paley(17) and Paley(29) minus a vertex** satisfy the literal predicate of
  the checked step `two_card_narrow` (script output).
  - This holds for every Paley(q) and, more generally, for every rank-3 SRG with λ < k − 1:
    - degrees are k − 1 and k;
    - Stab(v) is transitive on N(v) and on the non-neighbours, so cards of equal degree are
      isomorphic;
    - for u ∈ N(v), an automorphism swapping v and u (rank 3 means arc-transitive) restricts to
      α ∈ Aut(G − u), and α maps N_S(u) − v onto N_S(v) − u;
    - since λ < k − 1, that set is not inside N_S(u), so α is non-extending.
  - So the notebook's "hand-built infinite family" is entirely inside a checked sibling class.
- **Chang-1 − v** satisfies `pure_degree_class` and `level_half_pure`, both checked.
- **Shrikhande − v** (n = 15, beyond McKay) is the one named instance I could not place in a
  checked class:
  - it is outside P, D and N;
  - its integral H1 has rank 13, so it is outside DWC1 and lies in the walk_degenerate part;
  - none of its 12 automorphisms is an H1-antisymmetric involution, so it is not in the H1 branch;
  - the remaining sibling clauses (T, T+, U, W3, PC+, BS4, WR) were **not evaluated**.
- **Conclusion.** Proposition F's class is non-empty. Whether it meets the leaf is **undetermined**.
  The notebook's own instances do not meet it. The notebook's Remark (ii) ("did not determine")
  is honest, but §4(3) "G is not an SRG minus a vertex" has no exhibited leaf content.

**Prior art.**
- I did not settle whether this is known.
- One arXiv query found nothing.
- The notebook's novelty claim rests on one web search hit ("returned nothing specific").
- Stays **UNVERIFIED**, both ways.

## (2) Theorem E (Claim 7) and Theorem R (Claim 6): correct relative to Theorem 10

**(E1)–(E4), re-derived.**
- **(E2):** (A_F f)(y) = codeg_G(x,y) − codeg_{H~}(x,y).
  - Off Δ, degree and adjacency agree, so the difference is 0.
  - On Δ⁺ ∩ L_j it is φ_1(d,j+1) − φ_0(d,j); on Δ⁻ it is the negative.
  - Level balance is r35 Claim 5.
- **(E3):** both orientations give the same σ_β(j,b) ∈ {0,1}, so the dichotomy follows.
  - Imprecision: V_b − Δ must also exclude x, which can have degree b. Harmless.
- **(E4):** correct.
- **Membership from one vertex of Δ:** correct, and both φ values are in the domain because they
  are realised in G and H~.

**Theorem R.**
- Uniqueness of degree d in H~ follows from the degree sequence.
- The map (1_N, deg_F, codeg) ↦ profile tuple is injective, so restricting to first-degree d
  gives M(N) = M(N').
- The class-count part is Claim 2 with a = d.
- Name clash: "Theorem R" also names r37 Theorem R (cited in the brief). Rename it.

**Claim 5's module remark.** "Order |Δ| + 1 < n" needs Δ ≠ V(F). This edge case is not excluded:
it would need |N| = (n−1)/2 with each level half in N.

## (3) Claim 2: correct, for all graphs, n ≥ 3

- a + b − ε = s.
- The swap gives p_a = p_{s+1−a} and q_a = q_{s−a}.
- K_a = p_a + q_a is a deck function: sum over cards with e − a edges of #{y : C − y ≅ J}.
- p_{a−1} = K_{a−1} − K_{s+1−a} + p_a, by downward induction from p_n = 0.
- n ≥ 3 is used only to read e and deg x from the deck.
- Novelty: UNVERIFIED.

## (4) Claims 1–4 against the Lean text: correct. Claim 5 is a methodological remark.

- **Claim 1.** The decodings of ¬P and ¬D match the leaf's Lean conjuncts verbatim.
  - The WLOG orientation in ¬P is valid, since the pairs can be swapped.
  - deg y = deg y' + 1 follows from edge counts.
  - "Every non-reconstructible graph" is valid: `pure_degree_class` and `level_half_pure` are
    checked and stated without D2.
- **Claim 4.**
  - (a) is correct: degree n − 2 forces the lone non-neighbour to be isolated.
  - (b) is correct.
  - (c) is correct. Its "Δ meets a level in both" part follows from Δ ≠ ∅ plus balance, not
    from ¬D.
  - (d) is correct: `walk_degree_corank_one` is checked and stated standalone, and the balanced
    space has dimension n − |Deg|.
  - (e) is relative to Theorem 10.
- **Claim 5.** It is a heuristic audit, not a theorem. "When minimality helps" has no formal
  content to prove.
  - Error of attribution: "minimality contributes n ≥ 14". The bound n ≥ 14 holds for **every**
    counterexample (McKay), not because of minimality. What the notebook supports is that
    minimality adds nothing.
  - The Φ audit items are individually sound as stated.

## (5) M1, M2 and the Lean recommendation

- **M1 is stronger than needed (gap in the statement).**
  - Its hypotheses do not exclude F + N ≅ F + N' through an isomorphism that moves x. Its
    conclusion, "some a ∈ Aut(F) maps N to N'", then says that x and y are similar.
  - Take a DSR, D2 graph G with x ≠ y, G − x ≅ G − y, and N' = ι(N_G(y)). Then:
    - all of M1's hypotheses hold, and (E2)–(E4) hold automatically;
    - M1 forces x and y to be similar.
  - So M1 implies "DSR ∩ D2 graphs (n ≥ 8) have no pseudosimilar vertices". That is an
    unneeded and unverified extra claim.
  - I found no witness: on Shrikhande − v and Chang-1 − v, the automorphism orbits equal the
    card types. So this is not a refutation.
  - Fix: conclude F + N ≅ F + N'.
- **M2** is stated correctly. It is a genuine localisation, and Theorem R is its unique-degree case.
- **The recommendation is not sound as a priority.**
  - Theorem 10 is a reasonable library lemma: finite counting, refereed.
  - In this leaf, its only closing consumer is Proposition F. Proposition F's exhibited
    instances lie in checked siblings, and its overlap with the leaf is open.
  - Theorem E and Theorem R give necessary conditions only.
  - Proposition F is also not a "short consumer". It needs:
    - the alignment construction H~ = F + N';
    - building S' on Fin (n+1);
    - a regular-card-extension lemma;
    - profile-to-DSR transfer;
    - ℕ-safe hypotheses (ν + λ ≥ 2k + 2).
  - `IsSRGWith` exists in Mathlib (`StronglyRegular.lean`). Its `of_not_adj` is pairwise, which
    is fine.
  - Before formalising, evaluate T, T+, U, W3, PC+, BS4 and WR on Shrikhande − v. If it lands in
    a checked class, Proposition F adds nothing to the leaf on any named instance.

## Sources

- **BGW** (arXiv:1112.1509) was read through a machine summary of ar5iv only.
- **The novelty check** was one search hit.
- **Kocay 1984** comes from an earlier-round digest, partly read.
- No proof step above depends on any of them. They bear only on the novelty and context remarks.

## Verdict

| Item | Verdict |
|---|---|
| Prop F | correct relative to Thm 10; its own Paley family and all rank-3 SRGs are in checked `two_card_narrow`; Chang-1 − v is in `pure_degree_class`; leaf overlap undetermined (Shrikhande − v open) |
| Thm E | correct (minor: exclude x from V_b − Δ) |
| Thm R | correct (rename) |
| Claim 2 | correct |
| Claims 1, 3, 4 | correct |
| Claim 5 | remark; n ≥ 14 misattributed to minimality |
| M1 | over-strong conclusion (pseudosimilarity); fix to F + N ≅ F + N' |
| M2 | fine |
| Recommendation | not supported as stated |
