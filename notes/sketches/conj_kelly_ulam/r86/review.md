# Round 86: independent red-team review of BLINDLOOP (r85) and RINGCLOSE (r86)

Nothing here is checked. [local] = compiles, standard axioms, no gate; [script] = own code; [derived] = paper.
Files in `r86/review/`; Lean draft `lean/Recon/Scratch/r86_review/couple.lean` = `Mutual.lean` + `couple_delta.lean.txt`.

## Verdict

No false compiled statement found; witness numbers confirmed. Defects are in the prose of BLINDLOOP:

- **F1 (coverage).** `mutual_blind_no_common_neighbour` does not apply to d5 or r4_2: there every card map at the
  holes 0..3 has f(c) = tau c, not f(tau c) = c. Only r4_1 satisfies hfu..hhn. Closed: `couple_no_common_neighbour`
  [local] takes `f (tau c) = c or f c = tau c`, likewise for h (all four combinations), and covers all three.
- **F2 (restatement).** The "next missing lemma" (normal form for a couple with common neighbour v) is equivalent
  to `CoupleTriangleDead DW`: normal form plus v gives False by the compiled theorem, and conversely K iso G under H1
  makes the block a cut, which a triangle forbids. It is an emptiness statement, not a smaller step.
- **F3 (gap).** The barrier "forbidden in every abelian design" is derived only for coordinate designs. See 5.
- **F4.** The commuting alternative in hfn / hhn has no content: one hole settles it. See 2.

## 1. Split.lean

The statements say what the note says. d5 and r4_1 satisfy the hypotheses of `flow_anti_two` together with H1, so they
are not contradictory. On both, the flow space is 0 [script `flow.py`], so there only lam = 0 is covered.

## 2. Normal form hypotheses

Setting: blind hole u = tau a, K = G with the block {a,u}{c,c'} swapped (c' = tau c), a ~ c in G. A blind vertex u gives
blindness at tau u for free (conjugate the map by tau).

| Hypothesis | Status |
|---|---|
| c, c' in one f-orbit | **automatic** from pinned. `pinned_partner_orbit` [local]; no H1, no second hole |
| one step (N2) | **fails for one blind pair.** `n2_fail.txt`, n = 15 |
| commutes or inverted (N3) | **fails for one blind pair.** `n3_fail.txt`, n = 15 |
| pinned (N1) | **open**; no proof, no example |
| N2, N3 for both holes of a couple | **open**; no proof, no example |

Both graphs: exact H1 (9 = 9), K not iso G, twisted block on a triangle of M, exactly one card map at each of the holes
0 and 1, so no other choice of map helps [script `nfail.log`].
- `n2_fail`: f = (2 8 12 9 3 14)(4 10 7)(5 6 11), pinned, inverted, both arcs long:
  2 -> 8 -> 12 -> 9 -> 3 (four steps), 3 -> 14 -> 2 (two steps).
- `n3_fail`: f = (2 3)(6 10)(7 8)(9 11), pinned, one step, neither commuting nor inverted. This failure depends on the
  chosen K: f is an involution, so g = f o (tau off the pair of a) IS inverted by tau, but g is a card map for
  K' = K with every matching block at the pair of a swapped as well. K' differs from G in several blocks, so the
  one-block theorem does not apply to g. The other route, that N3 holds up to such a cut for every blind pair, is open.

So N2 and N3, as stated for the one-block K, need the second hole. The note says this for N2 only.

**Commuting maps** [derived]. If f commutes with tau off its pair, `one_card_c22` (round 84) makes f an isomorphism
K -> G. K and G have the same walk vectors and degrees, so H1 makes f fix every tau-orbit; f is a product of
switches and Q is a cut. One twisted block that is a cut is a bridge of M: no common neighbour, no h needed.
Only inverted/inverted remains.

**What N3 is used for.** Only to preserve the row of u. `mutual_no_common_neighbour` needs just "f is an automorphism of
G with the block emptied or filled". That is the weaker hypothesis to aim at.

**Pinned** [derived, round 21 C1.11]. If f(a) = b != a and the restriction (G-P)-f^-1(a) -> (G-P)-b extends, a pinned card map
exists too. Only the exotic case is open.

**Searches** [script `nf.cpp`, `nf_runs.log`] (narrow samplers, not evidence for a general claim). The control
(normal couples) hits H1 within 300 draws. Unpinned, one hole: no H1 in about 45 million consistent systems; the
defect-1 cases inspected have K iso G. Couples with f failing N2 or N3 and h a structured inverted or mixed map: no H1.

## 3. Joint satisfiability

Yes. r4_1 with a = 1, c = 3 satisfies hfu..hhn exactly as compiled; d5 and r4_2 satisfy the filled version (F1).
At the four holes of r4_2 away from the swapped block (4..7) the unique maps are pinned but neither commuting nor inverted: normal
form there holds only after moving the twist by a cut.

## 4. Witnesses [script `wit.py`, own isomorphism search, exact rank]

| | n | H1 | blind holes | K iso G | Aut G | common M-neighbours |
|---|---|---|---|---|---|---|
| d5 | 25 | 15 = 15 | 0-3 | no | 2 | none |
| r4_1 | 23 | 14 = 14 | 0-3 | no | 2 | none |
| r4_2 | 43 | 25 = 25 | 0-7 | no | 2 | none |

One card map per blind hole in all three.

## 5. Barrier at 1/2

Correct part [derived]: a connector x matched to j_t is moved by phi_t (otherwise x sees both or neither of c, c'), and one matched to
i_{t+1} is moved by psi_{t+1}. Two proper subgroups never cover the character group, so a character of the orbit of x
nontrivial on both exists. For odd order it gives a nonzero tau-invariant function.

Gaps:
1. Orthogonality to S needs the character nontrivial on Stab(u) for EVERY couple vertex u, not only on phi_t and psi_{t+1}.
   This holds if all phi_s fix all i-pairs and all psi_s fix all j-pairs (the designs used). In a general abelian group the
   2m conditions may cover all characters (four subgroups of order 3 cover Z3^2), or a Stab(u) may fix x.
2. Order 2 characters can give an anti-invariant function. State odd order.
3. "Above 1/2 needs one connector between two couples" assumes every blind pair sits in a couple. Three consecutive blind pairs
   (listed untested in the note) and blind-blind-non-blind-non (3/5) are other patterns.

Correct wording: no such connector in odd abelian designs of coordinate type.

## 6. `ring_joint_moments`

Correct as read.
- Only the checked `kelly_hom_count` is used for the deck step, on a theta graph with e + f + m + 3 vertices. With
  m <= min e f + 2 and 2(e+f+6) <= n this is < n; `omega` discharges it.
- m = 0 does not use Kelly or the sectors: the four middle vertices lie in different orbits, so A^0 gives 0.
- Sector coefficient: 3 for e = f, m = e + 2; 2 for e != f, m = min + 2; 1 below. A side sector of total length < l vanishes by
  minimality. Never 0, so the main sector vanishes.
- e = 0 or f = 0: arm lengths are at least 2, so nothing degenerates; m = 1 is the pole-pole edge and is handled.

## 7. Length 0

`twin_slot` is right: a connector of length 0 still has one interior label, the shared hub. e = 0 means b = c, f = 0 means d = a; for
e = f = 0 the ring is K_{2,4}, the windings are 4-cycles and the digons are Q-even. Not empty for a trivial reason: for (0,0), (0,1),
(1,0), (1,1) own graphs on 12, 14, 14, 16 vertices meet everything except the card clause (0 aligned cards agree) [script `ring.py`].
The emptiness therefore comes from the card clause. The window count max(e,f) - 1 is right.

## Next obligation

For a couple under H1, f pinned and inverted at u, h pinned and inverted at c': show f(c') = c or f(c) = c', or give an example.
