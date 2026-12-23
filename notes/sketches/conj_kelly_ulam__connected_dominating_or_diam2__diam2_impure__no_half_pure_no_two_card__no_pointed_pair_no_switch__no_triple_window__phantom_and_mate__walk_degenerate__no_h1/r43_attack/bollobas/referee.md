# Referee report: r43 line "bollobas" (notebook.md)

Red-team referee, 2026-12-23. This is a paper review: nothing here is checked, and no Lean was
compiled (the notebook has no Lean artifact). Inputs:
- the leaf's `statement_lean` (`desk.py status`);
- the checked statements `S_…__pure_degree_class`, `S_…__unique_copy_gluing` and
  `S_…__diam2_impure__level_half_pure` (all three are `checked`);
- `Basic.lean` (`ClassReconstructible` has `3 ≤ n`);
- t4 §8;
- the primary texts of Farhadian arXiv:1611.01609 (Def. 1–3, Prop. 1, Thm 4), Kostochka–West
  arXiv:2004.05527 §8 and Asilis et al. arXiv:2509.21516 (Lemma 3.1, Cor. 3.2).

I computed only on the two named graphs (script in the session scratchpad). There was no
enumeration and no sampling.

## Verdict summary

| Item | Verdict |
|---|---|
| Claim 10.1 (¬PURE refutes U_2 and every B_k) | correct, with an edge nit (k ≤ n − 1) |
| Claim 10.2 (¬half-pure reading) | correct |
| Claim 10.3 (¬GLUE reading) | correct |
| Claim 10.4 (via Claim 8) | correct |
| U_1, A_1, A_2, Aut(G) = 1 "not decided" | correct as "not known"; no model is given that shows independence |
| Claim 1 | correct |
| Claim 2 | correct |
| Claim 3 | correct |
| Claim 4(a), 4(b) | correct |
| Claim 5 (Theorem W) | correct; contains GLUE and Chinn |
| Claim 6 | correct |
| Claim 7 (Theorem K) | correct; the **Farhadian-repair remark is a misreading** |
| Claim 8 | correct |
| Claim 9 | correct |
| Claim 11 | correct conditional on t3 D1/D2 (sketch, with a patchable moment gap) |
| §6, (M) ⇔ G ≅ H | correct, and tautological |
| §4 tournament claim | **false as stated**: Claim 7 at k = 3 with repeated traces is graph-specific (witness below) |
| "leaf members recorded in t4 §8" | **mislabelled**: they were tested only against the t4-era class |
| Citations | all exist, including arXiv:2611.32711 |

## (1) Claim 10 against the Lean clause text

The leaf contains `¬ (PURE body)`, `¬ (GLUE body)` and `¬ (half-pure body)` **verbatim**: I
string-matched the class bodies of the three checked statements inside the leaf's
`statement_lean`.

- **10.1.** Negating the PURE clause gives the following for every u: x, y, x', y' with
  deg x = deg x' = deg u, x ≠ y, x' ≠ y', G − x − y ≅ G − x' − y' and differing adjacency.
  After renaming, x ~ y and x' ≁ y'.
  - The degree relation: an isomorphism preserves the edge count, so the bit law gives
    deg y = deg y' + 1. This is correct.
  - U_2 forces {x, y} = {x', y'}, so the adjacency bits agree. Hence U_2 implies the PURE clause
    (u exists, since `Connected` gives a nonempty vertex set), and ¬PURE refutes U_2.
  - B_k implies U_k, which implies U_2 by Claim 1. This needs 2 ≤ k ≤ n − 1.
  - Nit: B_n holds trivially (the only (n − n)-subgraph is empty), so "every B_k, k ≥ 2" should
    read 2 ≤ k ≤ n − 1. This is harmless.
- **10.2.** The negation of the half-pure clause is: ∀u ∃j, a neighbour y₁ of degree j + 1 and a
  non-neighbour y₀ ≠ u of degree j, each with a witness pair (x', y') of the opposite adjacency
  (deg x' = deg u, G − u − y ≅ G − x' − y'). The opposite adjacency forces
  {x', y'} ≠ {u, y}, so neither G − u − y is unique-copy (in the Lean `T : Finset` sense).
  This is correct. It also correctly refutes the vertex form of Chinn's theorem, which is the
  form Farhadian states (§5: "a vertex v such that all (n − 2)-vertex subgraphs of G∖{v} are
  unique").
- **10.3.** GLUE in Lean is `∀ g, ∃ h, h ∈ A_v ∧ g∘h ∈ A_u`, which is equivalent to
  A = A_u·A_v (take h = b⁻¹). Its negation, ∀ u ≠ v, gives "not unique-copy, or A ≠ A_u·A_v".
  Then A_u ≠ A and A_v ≠ A. "No unique-copy asymmetric G − u − v" and "A_2 ⇒ every
  G − u − v is repeated" follow. Correct.
- **10.4.** The proof of Claim 8 is sound (below), so ¬GLUE ⇒ ¬(U ∧ S ∧ D) for every core.
  Correct.
- **U_1, A_1, A_2, Aut(G) = 1.** I looked for a clause that decides them.
  - No clause decides them by inspection. In particular `no_h1` and `walk_degenerate` together
    exclude the identity as an H1 involution (rank ≥ 2), so Aut(G) = 1 is consistent with
    `no_h1`.
  - Under U_1 ∧ A_1, the pointed-pair set in `no_pointed_pair` is {(u, v)}. The clause then
    asks for an extra pair with an isomorphic G − p₁ − p₂, which ¬U_2 supplies. I see no
    contradiction.
  - "Not decided" is fair as "not known". It is not an independence result: no leaf member with
    U_1 or A_1 is exhibited.
- Wording in §0 item 2: "no graph of the leaf satisfies any Bollobás property" is too strong
  next to the §5 table. There A_2 is "Bollobás's input" and undecided. It is correct only for
  B_k and U_2.

## (2) Claims 1–9, 11

- **Claim 1.** Correct. It needs |W| = n − k + 1 ≥ 2. Two choices of w give W_1 ⊆ W_2, and then
  φ = id. A side remark: U_2 gives A_1 but **not** A_2, while U_3 gives A_2. This matches
  Kostochka–West's report that Bollobás uses D_{n−3} uniqueness.
- **Claim 2.** Correct. It uses the Kelly induced count at level n − 2 < n, and
  {σu, f_u v} = {σv, f_v u} with σu ≠ σv.
- **Claim 3.**
  - (a) and (b): correct. (b) needs n ≥ 3 for a third vertex, which is stated.
  - (c): correct. The transposition hypomorphism σ' = (w w') with f'_w = κ and f'_{w'} = κ⁻¹ is
    valid because u ∉ {w, w'}. "All pairs anchored needs U_1 ∧ A_1" follows.
- **Claim 4(a).** U_2 makes every pair unique-copy, so every ordered pair is anchored (Claim 2).
  Claim 3(a) then applies. Correct, with no edge count.
- **Claim 4(b).** Correct.
  - The transport step is right: G' − u' − a ≅ G − u − φ_u⁻¹(a).
  - With (a, b) = (v', u') this forces φ_u(v) = v' and φ_v(u) = u'. The card at w gives the
    same for u and v.
  - A_2 identifies φ_u|_S = φ_v|_S. The uv bit is read through φ_w.
  - This proves exactly "any three cards determine G", which is the Kostochka–West reading of
    Thm 8.2 (stronger than reconstruction number 3).
- **Claim 5 (Theorem W).** Correct.
  - Anchoring gives f_u(S) = f_v(S) = S_H. Then g = f_v⁻¹f_u fixes W pointwise.
  - With g = ab: ψ = f_u b⁻¹ carries N_u and N_v correctly, and e(G) = e(H) settles uv.
  - W = ∅ contains GLUE (unique-copy ⇒ anchored by Claim 2). W = S under U_2 contains Chinn
    (g = id).
  - Farhadian's Thm 4 (A_v = A) and Asilis et al. Lemma 3.1 (iii) are the case A_u = A. This
    agrees with both primary texts.
  - **Caveat for Lean use:** "anchored" quantifies over every hypomorphism to every graph. As a
    class predicate it is deck-relative, close to (M). Only the intrinsic instance (G − u − v,
    G − u − w, G − v − w unique-copy for w ∈ W) is a sensible by-product statement.
  - Admissible-twist remark: correct once [σu ~ σv] = [u ~ v] is known (the edge count after
    gluing). The v-entry then cancels in the degree multisets.
- **Claim 6.** Correct.
  - α ∈ B_w: it extends to f_v⁻¹f_u ∈ Aut(G − u − v), which fixes w.
  - α ∈ B_u·B_v: from α_{uw} = α_{vw}α.
  - The pull-back and the γ-isomorphism are right.
  - Dedekind's law A(B ∩ C) = AB ∩ C holds for A ≤ C as sets, so it covers B_u ≤ B_w. The case
    B_v ≤ B_w is trivial.
- **Claim 7 (Theorem K).** The mathematics is correct.
  - x ∈ K ⇔ σx ∈ K_H, because a copy in a card is a copy in G. Also f_x(S) = S_H.
  - f_x|_S = θα_x, and (S) gives c_H(f_x y) = c(y).
  - k = 2 uses the edge count. In case (D), the multiset sum gives (k − 1){c_H} = (k − 1){c}.
  - In the k = 3 repeated-colour case, the card at the odd vertex identifies σr as the odd
    vertex of K_H. The two equal-colour cards give the multiset of r-adjacencies.
  - **The Farhadian remark is a misreading.**
    - Farhadian's Def. 3 defines shadow-graph isomorphism as an isomorphism f : V(H) → V(H')
      of the backgrounds, with f(V(G)) = V(G') and adjacency preserved. So the shadow deck is
      already taken modulo background automorphisms, card by card.
    - The hypothesis "G/H reconstructible" of Prop. 1 is therefore the Aut(H)-modded statement.
    - With it, Prop. 1's argument goes through: σ(K) = K_H, and each f_x|_S is an admissible
      background isomorphism. (S) is not needed to repair Prop. 1.
    - (S) is what lets Theorem K replace shadow reconstruction by fixed-colour reconstruction.
      That is a different (and in general incomparable) hypothesis, not a repair.
    - The defect that Farhadian's text does have is in the formalism. Def. 3 makes the vertices
      of a shadow graph *subsets* of V(H), so vertices with equal traces collapse. Prop. 1 is
      meaningful only with labelled or multiset vertices, which is exactly the repeated-trace
      case that Theorem K treats.
- **Claim 8.** Correct.
  - φ(S) = S by (U).
  - φ(y) ∈ K and c(φy) = φ(c(y)) = c(y) by (S), so φ(y) = y by (D).
  - Hence T = V ∖ {a, b}, and every automorphism of F' preserves N(a) and N(b) on F'. This
    gives GLUE with A = A_a = A_b.
- **Claim 9.** Correct, including padding to every k with |D| ≤ k ≤ n − 2.
- **Claim 11.**
  - (ii) is correct: dist_{G−x}(y, t) ≥ 3, and diam H ≤ 2 forces σx to be the middle vertex.
  - The combined filter statement is correct: H ≅ G^g, and the edge count is unchanged since
    |g⁻¹N_u| = |N_u|.
  - It is conditional on (i), recognizability of "both diameters ≤ 2" (t3 D1/D2, a sketch, not
    checked). The binomial moment M_{n−2} (a non-edge with all n − 2 others as common
    neighbours) is not a Kelly sum. It is recoverable from the degree data of the cards, so
    this is a patchable gap, not a flaw.
- **Named graphs** (computed):
  - C₅ with a doubled vertex: diam 2 and diam of the complement 2. U_1, A_1, U_2 and A_2 all
    fail, |Aut| = 4. It is also **PURE**, so it is not a leaf member. The notebook does not
    claim it is.
  - Petersen: both diameters 2, PURE, not GLUE, and zero proper nonempty unique-copy sets
    (vertex-transitive). The notebook's "no proper induced subgraph is unique-copy" should
    say "nonempty": ∅ is trivially unique.

## (3) Stopping point (M) ⇔ G ≅ H

Correct. "⇒" is the proof of Claim 5 for one hypomorphism, using only f_u(v) = σv,
f_v(u) = σu, the twist in A_u·A_v and e(G) = e(H). "⇐" takes ψ itself, with twist = id.

It is a tautology. Saying "(M) for all H" is the same as saying "G is reconstructible". So it
correctly marks the end of the line, but it is not a reduction and gives no new obligation.

## (4) Sources

All cited items exist and match:
- arXiv:2004.05527 (Kostochka–West). The §8 paraphrase is accurate, including the D_{n−3}
  remark.
- arXiv:2509.21516 (Asilis, Chen, Hansen, Teng, "Semi-Random Graphs, Robust Asymmetry, and
  Reconstruction"). Lemma 3.1 and Cor. 3.2 are as described.
- arXiv:1611.01609 (Farhadian). Def. 1 matches unique-copy, and Thm 4 is as described.
- **arXiv:2611.32711 exists:** A. Searns, "A Classification of Trees Without Unique
  Subgraphs", 2026-11-24. Its abstract is about anchor-free trees. I did not check its
  introduction's description of Bollobás.
- Müller, Comment. Math. Univ. Carolinae 17(4), 709–719, "Probabilistic reconstruction from
  subgraphs" (dml.cz).
- Bollobás, J. Graph Theory 14(1), 1–4 (1990) (Crossref).

The primary text of Bollobás is unread, and the notebook says so.

## Concrete flaws

**F1 (§0 item 4 and §4, false as stated).** The notebook says Claim 7 for k ≥ 3 "hold[s]
verbatim for digraphs" and that the only graph-specific steps are the two-hole edge count and
the bit law. Neither holds in the k = 3 repeated-colour branch of Claim 7: that branch uses
coloured reconstruction of 3-vertex graphs, which fails for tournaments.

Witness. Take K = {p, q, r} with c(p) = c(q) = C and c(r) = D. Compare the cyclic
r→p→q→r with the transitive q→r, r→p, q→p. The coloured cards are identical: at r, a C–C arc;
at p, an arc q→r (C→D); at q, an arc r→p (D→C). The two tournaments are not isomorphic. The
all-equal-colour case also fails, since TT₃ and C₃ have the same deck.

So Stockmeyer-type pairs need not "escape by violating the hypotheses" there. Under (D) the
digraph claim is fine.

**F2 (Claim 7 remark, source misreading).** Farhadian's Prop. 1 has no Aut(H) gap: Def. 3
builds background isomorphisms into shadow isomorphism. The real defect is the
set-of-subsets formalism with repeated traces.

**F3 (§5, unsupported label).** The "leaf members recorded in t4 §8" are members of the
t4-era class `diam2_impure` (D2 ∧ ¬PURE ∧ ¬GLUE, plus star, T and one2). They were never
tested against the later leaf clauses: no_half_pure, no_two_card, pointed pair, triple
window, phantom/mate, walk_degenerate, no_h1. Whether the leaf class has any member is
unknown.

None of F1–F3 affects Claims 1–11 as statements about graphs.

## Usability

- **Lean by-products (small, honest):**
  - Claim 8 as a containment lemma: "unique-copy core with invariant, pairwise distinct traces
    ⇒ GLUE predicate". Pure finite combinatorics; it reuses the GLUE statement.
  - Claim 5 in its intrinsic form, a strict generalisation of the checked GLUE: unique-copy
    G − u − v, G − u − w, G − v − w for w ∈ W, and Aut_W(F) ⊆ A_u·A_v. It could be built by
    editing the `unique_copy_gluing` proof.
  - Claim 4(b) is the three-card statement. It is off-target for the leaf.
- **Does any of it narrow D2?** No.
  - Claim 10 lists necessary conditions on a leaf member, all obtained by unfolding the
    clauses.
  - Theorems W and K and Claim 6 would be new checked sibling classes. No leaf member is known
    to satisfy them, so they would add clauses without shrinking D2 by any exhibited graph.
  - The stopping statement (M) is the leaf itself.
