# Referee report: r36 line "relevance" (`notebook.md`)

Red-team referee, 2026-12-23. This is a paper review of a **sketch**. Nothing here is checked,
and a review that finds no false claim is not mathematical acceptance. I did not review the
odd_order notebook; another referee has it.

## What I did

- **Read:** CLAUDE.md §1–3, `r36_chirality/brief.md`, all of `notebook.md`, r35
  `double_coset/notebook.md` §6–9 (headings and the parts used) and `referee_2.md` (first
  part), `check_relevance.py`, `check_pinned_witness.py`, `prop8.lean.txt`.
- **Lean statements, read with `desk.py status`:** the four frozen leaves (diam2 `no_h1`,
  diam2 `h1_cyclic__no_rigid_connected`, dominating-edge `no_h1`, dominating-edge
  `h1_cyclic__no_rgd_conn`), the parent `connected_dominating_or_diam2` and its four children,
  and the status list of the dominating-edge subtree.
- **Re-ran the named controls.** `check_pinned_witness.py` and `check_relevance.py`
  (Parts A–D) print exactly what the notebook reports.
- **Compiled the Lean draft.** `lake env lean Recon/Scratch/<leaf>/r36_relevance_prop8.lean`
  (it is byte-identical to `prop8.lean.txt`) exits 0. All three theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`.
- **Added `referee_check.py`.** It rebuilds Witnesses 13a and 13b from the notebook's prose,
  independently of the author's script. It checks conjuncts 1–3, non-isomorphism using the
  repository's exact `canon`, and three of the leaf's negated clauses, evaluated literally on
  these two graphs. It works on two hand-built graphs only: no enumeration and no sampling.
- **Not run:** desk (except `status`/`list`), gate, git or borg.

## 1. Lemma 1 and Theorem 5: no flaw found

- **Lemma 1 (recognisability).**
  - (a) Correct. The cards at degree-δ vertices are the cards with |E| − δ edges. In such a
    card the other special vertex is the only one with degree in {δ−1, δ}, because the gap
    excludes deg w ∈ {δ−1, δ, δ+1}. That fixes ε and the same J, and ψ restricted to W lies
    in Γ.
  - (b) For ⇒, B ∈ Γ·A does not by itself give W-degrees equal pointwise. It is the
    hypomorphism that gives equal degree sequences, so the gap structure transfers to
    G(B, C, ε) and the edge-count separation of W-cards applies on both sides. The proof
    says "W-cards match W-cards", which is right for this reason; one sentence would make
    it explicit.
  - (c) Correct, including the one-coloured condition on the cards at x and y.
- **Lemma 2.** Correct. The N ≥ 3 hypothesis is needed only for the connectivity transfer.
  In Theorem 5 that transfer is not even needed, since H is built on the same J. The
  downward induction needs only |Q| < N.
- **Lemma 3.** I re-derived all three cases. The second case has a typo-level risk only: the
  count in the class of N + u is X(N) + X(bar N↑) on the left and X(N̄) + X(N↑) on the right.
  That is what is written. The induction on N(ū) is sound because u ≠ ū.
- **Theorem 4.** Correct in all three cases.
  - Case [t₁] ≠ [t₂]: the size argument (|M| = |K₁| − 1) separates the two parts even when
    K₁ ≅ K₂.
  - Case t₂ = t₁ and case t₂ = t̄₁: the normalisation to the unique size-k component is
    valid.
- **Theorem 5 (a)–(d).** Correct.
  - (c) ⇒: |A_i| = |C_i| follows from equal degree sequences (the W-degrees are unchanged,
    and x, y get |A₁| + |C₂| + ε and |C₁| + |A₂| + ε). The multiset step
    {{κ₁,κ₂},{α₁,α₂}} = {{κ₁,α₂},{α₁,κ₂}} ⇒ κ₂ = α₂ or κ₁ = α₁ is right.
  - (c) ⇐: I checked each of the six explicit maps edge by edge. They are right.
  - (d) The RC upgrade from "one" to "both" is right, by multiset cancellation.
- **Edge cases.** Single-vertex components: chiral forces |A_i| ≠ |C_i|, so no half-swap
  hypomorph. |W| = 2 is consistent.

## 2. Corollary 6, Remark 6e, Theorem 7: no flaw found

- **Corollary 6(c).**
  - Kᶜ connected: from Lemma 2 (ordered form) on (Kᶜ; A, C) against (Kᶜ; C, A), plus the
    fact that μ is a complete invariant.
  - All four variants are CS counterexamples. Complementation commutes with vertex
    deletion.
  - Gap arithmetic, rechecked:
    - t^gc: degrees k + 1 − s ≤ k, using d ≥ 1. This needs K connected, which the notebook
      uses implicitly.
    - t^g: degrees ≤ k, using k − 1 − d ≥ 1. This needs Kᶜ connected.
    - 2a = k: the four conditions are as stated.
  - Exceptional family. It requires d = 1, c = 0 and d = 1, c = 2, then d = k − 2, c = 2
    and d = k − 2, c = 0. The case d = k − 1 is excluded because Kᶜ is connected. This
    matches the notebook.
- **Remark 6e (McKay step).** Used correctly. A non-exceptional counterexample with
  2k + 2 ≤ 13 (k ≤ 5) would contradict McKay's n ≤ 13 verification (as cited in CLAUDE.md;
  this is a literature fact, not checked). So k ≥ 6.
  - k = 3 is impossible anyway: there is no connected, co-connected graph on 3 vertices.
  - k = 4 exceptional is P4: A = C is forced, as stated.
  - k = 6 exceptional: the degree argument and the two non-realisability checks are right.
    For (1,1,1,1,4,4), connectivity forces all four pendants onto q, q′, so 8 = 2[qq′] + 4,
    which is impossible. For (1,1,4,4,4,4), there are at most 6 + 2 = 8 < 9 edges.
  - The conclusion "every CS counterexample has |K| ≥ 6" is conditional on Theorem 5
    (sketch) and the McKay citation. It is labelled that way.
- **Theorem 7.** Correct.
  - The decomposition s(Q) = Σ P(Q′)c_Q(Q′) + Σ e_Q is a partition, because Q has exactly
    two components.
  - c_Q(Q′) = [Q′ = Q] at equal size.
  - P(orb(t+u)) − P(orb(t+ū)) = d_t·d_u, and P(orb(t+t)) gives d_t². A rank-one matrix
    determines d up to sign.
  - m ≥ 3 is exactly what makes |Q| < N.
- **Remark 7a.** Fine as a sketch.

## 3. Proposition 8, Proposition 9, Corollaries 8a/8b, and the four leaves

- **Proposition 8.** Correct on paper.
  - (i), (ii) and (iii) all hold. The argument "W ⊆ A, so x's only Gᶜ-neighbour is y, so
    C = ∅, so y is isolated" is right.
  - The Lean draft compiles, but it formalises only part of (ii).
    `separation_side_in_common` gives "S ⊆ N(x) ∩ N(y) or the rest is", which means
    **at most one** component lies outside A ∩ C. The existence half of "exactly one" (some
    component lies outside A ∩ C, by co-connectivity) is paper-only.
  - The draft's hypotheses are satisfiable. For example, C5 with x, y non-adjacent has
    S = {the common neighbour}. So the draft is not vacuous.
  - `two_lt_edist_of_private` and `compl_dominating_of_private` match the distance part of
    Proposition 9.
- **Proposition 9.** Correct. I checked the case analysis of a dominating edge (u, v ∈ W;
  u = x with v ∈ K₁, which forces A₂ = C₂ = K₂; and {u, v} = {x, y}).
- **Corollaries 8a/8b.** Correct. All but one component of the swap class has a single
  element, so the swap-coloured graph is determined up to global exchange.
- **Clause-by-clause comparison (task item 3).** The notebook compared only the `no_h1`
  pair. I token-diffed the `statement_lean` texts of both twin pairs:
  - diam2 `no_h1` against dominating-edge `no_h1`;
  - diam2 `h1_cyclic__no_rigid_connected` against dominating-edge
    `h1_cyclic__no_rgd_conn`.

  In both pairs the **only** difference is the third conjunct:
  `∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2` against
  `∃ u v, G.Adj u v ∧ ∀ x, x = u ∨ x = v ∨ G.Adj x u ∨ G.Adj x v`. All negated clauses,
  including the H1 involution clauses of the `h1_cyclic` pair, are textually identical. So
  the notebook's conditional "if the split-off classes are complementary clause by clause"
  holds for the four leaves.
- **The hedge can be dropped.** The conclusion "a non-exceptional CS counterexample falsifies
  one of the two frozen dominating-edge leaves" needs **no** clause comparison. It follows
  from the kernel-checked reductions:
  - D(t′,1)ᶜ is connected, co-connected and has a dominating edge.
  - The parent's siblings `pure_degree_class` and `unique_copy_gluing` are checked and
    unconditional (no connectivity hypothesis). So a non-reconstructible Dᶜ satisfies the
    two negated clauses of `dominating_edge_impure`.
  - Every descendant of `dominating_edge_impure` is checked except the two frozen leaves.

  What does not follow from the reductions is the stronger sentence "Dᶜ *lies in the
  class* of one of the leaves". A checked implication S_children → S_parent is not a
  partition of classes. With the textual identity above, that sentence holds only if the
  reduction children are literally the split-off clauses, which I did not check beyond the
  leaves. This is a wording issue, not a flaw.

## 4. Theorem 13 and the two witnesses

- **Proof of Theorem 13.** No flaw found.
  - Recognisability in W-cards: each s is the only vertex with degree in
    {deg s − 1, deg s}.
  - Recognisability in G − s: x, y, and the other pins, stay recognisable, because degree
    gaps of 2 survive one deletion (I checked deg w = δ ± 2).
  - The card at s matches only the card at s (unique edge deficit).
  - Condition 3 is derived exactly as Theorem 5(b) on unpinned-at-s types.
  - The assumption N(x) ∩ S = N(y) ∩ S is needed for the x ↔ y exchange to be compatible
    with G[X]. The notebook states it.
- **Witness 13a.** Rebuilt independently. Both diameters are 2, and G and Gᶜ are connected.
  G^hs ≇ G by the exact `canon`. The pinned chirality pattern is as claimed: under the
  reversal, the pins K₁ − {1,4} and K₂ − A₂ are not invariant, and forgetting the
  respective pin makes the component achiral.
- **Witness 13b.** Rebuilt independently. Both diameters are 2, and G^hs ≇ G by the exact
  `canon`.
- **New: both witnesses fail three of the leaf's negated clauses** (`referee_check.py`,
  literal evaluation on these two graphs):
  - **N1 (pure degree class) holds.**
    - 13a: N1 holds at every vertex, because all 190 two-vertex-deleted subgraphs are
      pairwise non-isomorphic (190 distinct canonical forms).
    - 13b: N1 holds at z1, z8, v1, v8, x, y and s.
  - **N2 (unique-copy factorising pair) holds.**
    - 13a: 354 ordered pairs, most with trivial Aut(G − {u, v}).
    - 13b: 288 ordered pairs.
  - **N11 (walk rank) holds.** The orthogonal complement of the walk vectors and the
    degree-class indicators has rank 1 in both graphs, and the leaf needs rank ≥ 2.
  - Aut(G) is trivial in both.

  So both witnesses lie in checked classes:
  - `…__pure_degree_class` and `…__unique_copy_gluing` are checked siblings of the parent;
  - the corank-1 class is the checked step `…__phantom_and_mate__walk_degree_corank_one`.

  Neither witness is in the leaf. This does not contradict the notebook, which says the
  witnesses were "tested against conjuncts 1–3 only". It does mean there is **no evidence**
  that the leaf contains any pinned half-swap configuration. The notebook's claim that pinned
  CS closes graphs "in the leaf" may be vacuous.
- **Headline 3 and Continuation 1 should be read with that in mind.** "The form that
  survives the diameter clause is pinned CS" is literally true: it survives conjunct 3. But
  the generic shape of these witnesses (rigid, every two-deletion distinct) is exactly what
  the leaf's first negated clauses exclude. The notebook's own "open before investing" item
  is therefore the real gate on re-targeting the round, not a side question.
- **Note on witness choice.** The two witnesses have no conflict between conjuncts 1–3 and
  the pinned configuration. They are not an argument that the pinned class meets the leaf.

## 5. Lemma 12, side results, Stockmeyer control

- **Lemma 12.** Correct. Keeping the second colour, φ_z gives
  (K − z; C − z) ≅ (K − πz; A − πz), and g⁻¹ carries the latter onto (K − ρz; C − ρz). The
  size argument [z ∈ A] = [πz ∈ C] then gives A = g⁻¹C. The pseudo-similarity corollary is
  correct under a trivial stabiliser of C.
- **Remark 6f.** Correct.
  - Kelly-achiral gives |A| = |C| for k ≥ 2.
  - Card-rigid at a vertex: the extended map exchanges A and C.
  - The invariant-A ∩ C / A ∪ C argument is right.
- **Proposition 10.** The N4 and N5 readings are correct, from the literal clauses. I did
  not re-derive N2, N6 or N9 at (x, y).
- **Theorem 11.** Conditional on the r35 Theorem 10 sketch, and labelled that way. The
  profile-isolation of a gap pair is correct.
- **Stockmeyer control.** Part C output reproduced: |Aut T_k| = 1 and 2^k of 2^k cards in
  common for k = 2, 3, 4. The interpretation is right. It refutes the tournament analogue of
  CS₀. It is not a counterexample to CS, because C = Aᶜ, so in-orbit would imply achiral
  (Remark 6f), and T_k is rigid. The construction is still "UNVERIFIED against the paper",
  as the notebook says.

## Verdict

No concrete flaw found in Lemmas 1–3, Theorems 4, 5 and 7, Corollary 6, Remark 6e,
Propositions 8 and 9, Corollary 8a, Theorem 13 or Lemma 12. This is a development handoff,
not acceptance.

Precision points:
1. The Lean draft formalises only "at most one" in Proposition 8(ii).
2. The dominating-edge conclusion follows from checked reductions without the clause
   hedge, but "Dᶜ lies in a leaf class" does not.
3. Both pinned witnesses are excluded from the leaf by N1, N2 and N11, so any relevance of
   pinned CS to the leaf is unsupported.
