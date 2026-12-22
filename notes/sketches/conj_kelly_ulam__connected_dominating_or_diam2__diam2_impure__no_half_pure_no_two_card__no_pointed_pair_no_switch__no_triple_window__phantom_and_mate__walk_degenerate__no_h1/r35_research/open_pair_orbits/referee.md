# Referee report: r35_research/open_pair_orbits/notebook.md

Referee: red team (paper review, about 25 minutes). This is a sketch review, not a result.
Nothing here is checked. A review that finds no fatal flaw is a development handoff, not
acceptance.

## What I did

- I read the brief `r35_plan/research_brief.md` and every claim in the notebook, and checked
  each inference by hand.
- One hand-built check, with no enumeration. I picked one 8-vertex graph (an 8-cycle plus the
  chords 04, 15, 26, 02, 37). On it I verified the Claim 7 recurrence for every j and both
  adjacency classes. I also verified that ((-1)^k C(6,k)) is in the kernel and that
  2^{n-3} = 32 > 28 = C(8,2). The script is in the scratchpad, not in the repository.
- Sources I actually opened:
  - Aravind–Monikandan, arXiv:2601.00620v1, full HTML text. I read the abstract, Thm 1 and
    section 5 (Thm 13, Cor 14, Thm 15).
  - Kostochka–West, arXiv:2004.05527, full PDF. I read section 2: Lemma 2.3 (Manvel),
    Example 2.5 (Manvel) and Thm 2.9 (Taylor).
- I did not open Gupta–Mangal–Paliwal 2003, Manvel 1974, Taylor 1990 or Kocay. Facts from
  them below are second-hand and marked as such.

## Verdict per claim

| Claim | Verdict | Note |
|---|---|---|
| Defs | correct | P is a partial injection from pairs avoiding x onto pairs avoiding y, so its components are cycles or paths. The singleton {x,y} has no preimage and no image. |
| 1 (pair-orbit list) | correct | Counts: C(l,2) + l\|V'\| pairs, and (l−1) + (n−l) = n−1 open orbits. The end map is a bijection onto the pairs at x. The first-return map r is used without a definition (it is taken from i6), but it is correct: r(b) is the end partner of the orbit that starts at {y, pb}. This gives c_i -> c_{l-i} and v -> p^l v. |
| 2 (rigidity) | correct | N − y = pi(N_F(a)) and eps = d − deg_F(a). The 3-graph count of n−2 singleton open orbits {x,y,c} is correct. The tournament escape depends on the digest's claim that the score of x is not a deck function. It is consistent (the score multiset is a deck invariant but the score of the card vertex need not be), but I did not verify it. |
| 3 (reversal) | correct | R preserves the difference d', so R is an automorphism of G[cycle] that swaps x and y. "p is in Aut(G) iff D = l − D and p^l C' = C'" checks out: x ~ c_i iff l−i is in D, and x ~ v iff v is in p^{l−1}C'. The chirality escapes are correct: signed differences for arcs, and shape (d1,d2) to (d2,d1) for triples. |
| 4(i), 4(ii) (extension form) | correct | (ii): psi: F+N' -> G is an isomorphism, so with z = psi(x'), t_z∘psi\|F is in Aut(F) and maps N' to N_z. The converse is t_z^{-1} together with x' -> z. With t_y = theta^{-1}: N_y = pi^{-1}(N_F(y)) + eps{a}, and eps' = eps because deg y = deg x. The multiplicity-2 dichotomy {(a,y,pi), (y,a,pi^{-1})} is right. A minor omission: a triple only yields a graph when d − deg_F(a') is in {0,1}. |
| 5 (deck in extension form) | correct | The degree-class induction n_k − n_{k−1} = n'_k − n'_{k−1} with n_{−1} = 0 is fine. The triangle count needs Kelly's lemma, so n ≥ 4, but n = 3 holds trivially. |
| 6 (H against the pair-orbits) | **false as stated (first sentence), easy fix** | See the flaw below. The rest is correct: the recolouring description, the balance per F-degree class, and "p is a card map of H iff Δ = ∅". |
| 7 (pair-difference profile) | **correct**, n ≥ 8 | See the detailed check below. One step is unstated but trivial: c is a nonzero integer, because v_0 = 1. |
| Cor. (non-twin transfer, weak) | correct | It uses tw_0 = tw_0^adj + tw_0^non (Claim 7), Σ_T C(m_T,2), and twin implies removal-similar (the swap is an automorphism). Both bullets follow. It does not give the same card type, as the notebook says. |

### The flaw in Claim 6

The claim says: "The open pair-orbit of p ending at {x,b} is monochromatic in H iff b ∉ Δ."

This fails at b = y. The orbit ending at {x,y} is O_{l−1} = {{x,y}}, a single pair, so it is
monochromatic in H whatever H does. The step "each open orbit has exactly one pair at x" is
true, but monochromatic-iff-unchanged needs at least one more pair in the orbit.

Hand-built witness (n = 4):
- G is the path a–x–y–b, and theta is the map y->x, b->a, a->b. So p = (x y)(a b), l = 2 and
  F = G − x has the single edge yb. N = {a, y}.
- Take N' = {a, b}. Then H = F + N' is the path a–x–b–y, which is isomorphic to G, so H has
  the same deck.
- Δ = {y, b}, which is balanced in F-degree class 1, as Claim 5 predicts.
- O_b = {{y,b},{x,a}} is monochromatic (a ∉ Δ). O_a = {{y,a},{x,b}} is not (b ∈ Δ).
- O_1 = {{x,y}} is monochromatic although y ∈ Δ.

Fix: restrict the claim to b ≠ y. Nothing later in the notebook depends on the false case.

### Claim 7 in detail

- **Recurrence.** Delete w outside the pair. Then D_{G−w} = D_G − {w}, and the adjacency of
  the pair is unchanged. A pair with |D| = j stays at j in the n−2−j cards for w ∉ D ∪ pair,
  and drops to j−1 in the j cards for w ∈ D. So
  S_j = (n−2−j)·tw_j + (j+1)·tw_{j+1} for 0 ≤ j ≤ n−3. I confirmed this numerically on the
  graph above.
- **Kernel.** There are n−2 equations in n−1 unknowns, and the diagonal entries are nonzero,
  so the kernel is 1-dimensional and spanned by v_k = (−1)^k C(n−2,k). The edge count does
  not remove it, because Σv_k = 0.
- **The l1 bound.** c ∈ ℤ∖{0}. If c > 0 then G, and if c < 0 then H, has
  tw_k ≥ C(n−2,k) for every even k. That is at least 2^{n−3} pairs of one adjacency class,
  and 2^{n−3} > C(n,2) exactly when n ≥ 8. Correct.
- **The phi-variants.** These are correct for any set defined by w's relation to t and t'.
  The common-neighbour variant is **known**: Gupta–Mangal–Paliwal, Discrete Math. 272 (2003)
  291–296, as quoted in arXiv:2601.00620 Thm 1 ("pv(G,i) and pav(G,i) are reconstructible").
  That is secondary; I did not open the primary.
- **Tournaments.** The proof does not use symmetric adjacency. That is acceptable because
  the claim concludes only counts.
- **Continuation remark.** The notebook says 2^N fails for three letters but gives no
  witness. It is true. In the variables u = X−1 and v = Y−1 the joint kernel is the space of
  homogeneous polynomials of degree N = n−2. Already at N = 3, uv(u−v) =
  (X−1)(Y−1)(X−Y) has l1 norm 6 < 8. The joint (common, exclusive) profile therefore needs a
  genuinely new lower bound. Mahler measure gives nothing here: M(uv(u−v)) = 1.

## Prior art on Claim 7

- **Aravind–Monikandan, arXiv:2601.00620 (read).**
  - They define dv/dav(G,k1,k2,k3): non-adjacent or adjacent pairs with k1 common
    neighbours, k2 neighbours exclusive to the first vertex and k3 exclusive to the second.
  - Their Thm 13 is exactly the joint form of Claim 7's recurrence. Summed over
    k2 + k3 = k, it gives the notebook's S_j.
  - Thm 15 pins the top level (k1+k2+k3 = n−2) to zero. That top level counts the pairs that
    dominate V − {t,t'}, so the pinning needs γ(G) ≥ 3. The paper's results are for
    connected graphs with n ≥ 12.
  - The repository already flags gaps in Cor 14 and later results
    (`notes/literature/options_combinatorial.md`). Reading Cor 14 myself, the unordered
    k2 = k3 case merges two shift terms without justification.
  - So Claim 7 is the |D|-marginal of their parameters. It replaces the γ ≥ 3 pinning by
    positivity, and that removes the γ hypothesis for this marginal (n ≥ 8).
- **Technique.** Kernel plus positivity is classical, from Manvel and Taylor, via
  Kostochka–West arXiv:2004.05527 (read):
  - Lemma 2.3 (Manvel) is the same binomial back-substitution for degree counts.
  - Example 2.5 (Manvel) builds the kernel vector as two star forests on (k+2)·2^{k−2}
    vertices with the same k-deck. That is exactly the "kernel needs exponentially many
    objects" phenomenon Claim 7 uses.
  - Thm 2.9 (Taylor 1990) pushes this to ℓ-decks.
- **Verdict on novelty.** The technique is known, and the codegree variant is known (GMP).
  I did not find the |D|-marginal (pair-difference or twin profile) stated unconditionally
  in what I opened. Its novelty is UNVERIFIED: GMP, Manvel and Taylor primaries were not
  opened. Kostochka–West is a survey of ℓ-decks; it states no pair-difference result.
- **Note.** For n ≤ 13 the claim is also implied by McKay's verification, but that is not
  formal. The n ≥ 8 threshold is self-contained.

## Escape points (tournaments, 3-uniform hypergraphs)

- **Claim 2 and Claim 3 escapes.** Both are correctly located:
  - the single invisible pair, fixed by the degree, against n−2 invisible triples for
    3-graphs, with one degree condition;
  - "the score of x is not a deck function" for tournaments (digest, unverified);
  - chirality of ordered pairs and of 3-sets for the reversal.
- **The sanity test is near-vacuous here.** The notebook concludes no isomorphism anywhere,
  and the only counting claim (Claim 7) admittedly transfers to tournaments. This is
  consistent, not an error.
- **Kocay part (c) is not a claim.** It rests on a secondary reading and says itself that
  it is UNVERIFIED.

## Is the stopping point honest?

**Yes.**
- Claims 1–6 are an exact and largely known reformulation: the Godsil–Kocay
  parametrisation and the standard extension view.
- The "missing statement" is, as the notebook admits, literally the conjecture restricted
  to graphs with a repeated card. Through Claim 4(ii) and Claim 5 the equivalence is exact.
- It claims no theorem it does not have.

Where the notebook stopped short of what was within reach:

1. **Sources.** The brief required opening the sources. None was opened, although
   arXiv:2601.00620 is freely available. Reading it shows at once that Claim 7's
   recurrence is their Thm 13 marginalised, and that the codegree variant is GMP 2003. The
   real contribution of Claim 7 is the positivity replacement for γ ≥ 3. The notebook
   should say so.
2. **Witness for the l1 remark.** The 3-letter kernel witness uv(u−v) was one line away. It
   is also the exact reason the joint A–M profile cannot be pinned by the same 2^{n−3}
   argument.
3. **A precise candidate lemma.** The corollary's twin-free case can be stated as a precise
   counting lemma: for twin-free G with n ≥ 8, every repeated card type of a hypomorph sits
   at a non-twin pair. That is the triage obligation `repeated_card_nontwin_transfer`
   restricted to twin-free G. It is a Kelly-style counting statement, the kind the checked
   Kelly files already handle. I did not check whether the frozen leaf's hypotheses force
   twin-freeness.

None of these changes the outcome: there is no route to "the deck forces F + N' ≅ F + N".
