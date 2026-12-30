# Red-team review of round 85 line EXTREMAL

Nothing here is checked. "[script]" = `review_extremal/*.py` (logs next to them), "[paper]" = my derivation.
The three compiles were done by the main session and are not repeated. I read the definitions, the
r85 deltas and `glue.lean` in full, the r84 part only at the lemma statements used.

## Verdict

No flaw found in the compiled theorems; the Lean says what the note says. The emptiness at (1,1) stays conditional
on the uncompiled Prop `RingJointMoments (min e f + 2)`. Four statements in the note need correction (F1-F4).
None affects a Lean result.

- **F1 (novelty).** `glue_count_eq` is Kocay's lemma for two factors, not new mathematics. The new part is its
  consumer: the first use found here of an order-n count for a budget on the ring. "First deck constraint of
  order n on twists" is too strong: round 53's compiled `kocay_cover_count` and `connected_spanning_count`
  apply to every aligned twist, and `spanning_counts` C2.3 is an order-n twist row on paper.
- **F2 (script claim).** The note says the ratio is "exactly -4 eps in every one". `glue_identity.py` tests
  only |D/rhs| = 4; eps is never computed. The claim itself holds: my script computes eps and checks the sign.
- **F3 (N3, "same proof").** The P2 claim is right but the proof does not carry over. It would need the number of
  injective homs through y AND y' to agree pointwise; that uses hom counts of G-y-y' against K-y-y', and an
  aligned card map at y may move y'. Repair: use inj(F1)*inj(F2) minus the non-spanning pairs
  (spanning pairs have exactly two common vertices). Only Kelly totals are needed.
- **F4 (tournament filter).** The stated reason (symmetry of A^k) is not the first failure; see section 5.

## 1. glue_count_eq

- Definition: sum over pairs of homs of #{(u,v): f1 u = f2 v}. As described. `lolliRel (l-1) p` has l+p vertices,
  `pathRel q` has q+1, so l+p+q <= n is exactly k1+k2 <= n+1; both sizes are < n because q > 0.
- Proof: a spanning pair with a collision has |im1|+|im2| >= n+1, hence both maps are injective with one common
  vertex. The pointwise step is valid because an aligned card map at y fixes the hole y.
- Hypotheses: satisfiable (G = K). For n >= 3, a non-isomorphic pair satisfying them is a counterexample to the
  conjecture; for isomorphic pairs the conclusion is trivial. So no pair of graphs can exhibit content.
- More than Kelly, exact sense. "All counts below n agree" is equivalent to "same deck", so logically the lemma is a
  consequence of that data and two graphs separating the two cannot be exhibited short of a counterexample.
  What is true: glueCount is not a LINEAR combination of counts of patterns on < n vertices.
  Witness [script `order_n.py`]: the alternating sum over the edge subsets of one glued pattern X on n vertices is 0
  for hom(F,.) for every F on < n vertices (75 labelled F at n = 5, 11 at n = 4), and is 4 (lollipop + edge,
  n = 5) and 12 (triangle + edge, n = 4) for glueCount. General reason: a copy of F must use all edges of X.
- Round 53 [paper]: for connected F1, F2 with k1+k2 = n+1, the pairs with connected spanning union are exactly the
  order-n part, so `kocay_cover_count` at k = 2 plus Kelly for non-spanning pairs gives the lemma.
  A corollary, therefore; the direct proof is shorter to use. N4 as a root adds little beyond r53's cover count.

## 2. RingSettingFEmpty without the deck clause

[script `setting_witness.py`] M and the twist are recomputed from their Lean definitions, "not a cut" is checked over all
subsets of the lower sheet, H1 as rank of {walk vectors, degree classes} = number of tau-orbits, all
cycles of M up to length L enumerated for the minimality and exhaustion clauses.

| (e,f) | n | extra M edges | tried | all non-deck clauses hold | kappa_A+kappa_C seen | compiled bound |
|---|---|---|---|---|---|---|
| (1,1) | 16 | 0 | 43 | 40 | 2 or 3 | >= 11 |
| (1,1) | 20 | 3 | 400 | 28 | 2 or 3 | >= 15 |
| (1,2) | 18 | 0 | 43 | 40 | 2 or 3 | >= 12 |
| (0,1) | 14 | 0 | 51 | 40 | 2 or 3 | >= 10 (paper) |

First (1,1) witness: graph6 `Ouvx]W[BXlUeq\|ncxYVe`, tau x = x+8, a,A1,A2,b,c,C1,C2,d = 0..7, Q = {bA1, bA2}, 0 of 16 aligned cards
isomorphic. So lists, representatives, orientation, `[1]?` (the middle vertex of a 3-element support) and
the exhaustion clause are consistent, and the contradiction needs the deck: every witness violates the
compiled conclusion. With the deck clause every instance is a counterexample to the conjecture (r84
`ring_not_reconstructible`), so whether the full setting is inhabited cannot be decided by example.

## 3. Key identity [paper]

glueSum(K) - glueSum(G):
1. Roots at the cycle vertex carrying the tail: closed walks A^l_xx agree (aligned cards). No term.
2. Roots on the tail: A^l_xx agrees, and A^d_xy is summed against a tau-invariant weight, so only its even part counts;
   the twist keeps it. No term.
3. Roots on the cycle: even*even is unchanged, even*odd cancels under y -> tau y, odd*odd gives `imbalance`.
   Odd words of total length l carry a change only if Q-odd, hence only on the four W_st; inner-edge steps leave
   fewer than l matching steps and complete/empty blocks have odd part 0.
4. The signs are eps*(-1)^(s+t), forced by the cards through `rooted_slot_balance`. Hence a marked pair (x,y) survives
   only if it is (A_s, C_t) or (C_t, A_s). Total -4 eps (DAC + DCA), DAC = dA(w_p) dC(H2), DCA = dC(w_p) dA(H2), H2 = sum_a w_a w_{q-a}.
5. First separators: for 0 < a < q both factors agree on the twins, so dC(H2) = 2 dC(w_q). DCA is 0 if p < q (dC(w_p) = 0) and
   if q < p (dA(H2) = 0); for p = q it equals DAC. The total is -8 or -16 times eps dA dC, never 0.

Another term could survive only through (i) unaligned closed walks, (ii) a Q-odd closed walk of length <= l off the
ring, (iii) routes with more than one interior vertex, (iv) p or q above the first separator, where the middle a
return and DCA can cancel DAC. (i)-(iii) are excluded by hypotheses, (iv) by the minimality binders of the theorem.
Minimality is thus essential here, unlike in `ring_twin_budget`; existence of first separators comes from H1.

[script `identity_F.py`] formula with the sign of eps computed: 405 tests, 374 with non-zero right side, 0 failures; (e,f) in
{(0,0),(0,1),(1,0),(1,1),(1,2)}, with extra matching edges, inner edges and 0-3 fixed vertices (304 of the non-zero tests
have F nonempty). This fills the gap "step (iii) was not re-checked with F nonempty" at identity level;
the sign pattern for F nonempty is C4.4 (paper), not compiled.

## 4. What is excluded

In words: G has a fixed-point-free involution tau, H1 holds (walk counts and degrees separate the tau-pairs), and K = G^Q is
aligned with Q not a cut. The shortest Q-odd cycles have length 6 and are exactly four, the windings of one
ring: two 4-cycles of matching blocks joined by two single matching edges. Such K does not exist, GIVEN the moment Prop.
Further matching edges and longer Q-odd cycles are allowed.

Size: one shape in an infinite list, so a small part of the twists on the H1 leaves; I have no measure.
Untouched: F nonempty; max(e,f) >= 2; digon routes longer than 2; shortest Q-odd cycles forming several
components or having cycle rank >= 4. No leaf closes and no conjunct of a leaf is removed.

Case table, re-derived [paper]:
- (1,1): lower bound n-5, upper bound n-6. Contradiction for every walk rank. Correct, conditional.
- (0,1), (1,0): l = 5, kappa sum >= 2N-4, kappa <= r-1, so r >= N-1; r = N gives d_A+d_C <= 4 < 5; r = N-1 forces both
  kappa = N-2 and the moments m = 0,1,2 are available (min+2 = 2), so the variance argument of C4.10(e) applies. Correct.
  Shorter: the upper bound n - min(e,f) - 5 = 2N-5 is already below 2N-4, no split by rank.
- (0,0): the note says "unchanged"; the new budget gives 2N-3 against 2N-5, so it also follows at once.
- max(e,f) >= 2: n-e-f-3 .. n-min-5 has max(e,f)-1 values. Correct.
- F nonempty: d_A+d_C = 2N - (kappa sum) <= |F| + l - 1. Arithmetic correct, inputs paper.

The zero-connector rows are paper only: `twin_slot` needs 0 < e, 0 < f.

## 5. Tournaments and 3-uniform hypergraphs

- The glue lemma transfers to digraphs, tournaments and hypergraphs: pure counting. By itself it separates nothing.
- Tournaments: the setting is empty for a trivial reason. An involutive automorphism would reverse the arc between x and
  tau x. The graph-specific step is therefore the normal form (a common involution tau with K = G^Q), before any budget.
- Digraphs with such an involution: the lower budget may partly survive. Its failing step as written is `pathRoot_diff`:
  the rooted path count becomes sum_a in_a(y) out_{q-a}(y), and the in- and out-differences can cancel at the first separator.
  The upper bound fails because the quotient operator is not self-adjoint. The contradiction needs both.
- 3-uniform hypergraphs: no 2x2 block between two tau-pairs, no signed matching graph and no A^k; the first missing step is again the
  normal form. I did not look for a hypergraph substitute.

## Next obligation

Compile `RingJointMoments (fun e f => min e f + 2)` (theta-graph count plus the sign pattern, which `four_extract_gen` already
supplies). Until then every emptiness statement of this line is conditional; `ring_twin_budget_plus_unconditional` is not.
