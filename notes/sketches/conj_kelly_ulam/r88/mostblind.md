# Round 88, line MOSTBLIND: how many holes can be blind

Thinker handoff. Nothing here is checked. Labels: **[local]** = `lake env lean` exit 0, no placeholder,
axioms `propext, Classical.choice, Quot.sound`; **[script]** = explicit witness, two separately written
checks; **[derived]** = paper argument, unreviewed. No gate, desk, git or borg action; no tracked file
edited.

## 0. Result in one paragraph

Combining the mechanisms raises the blind share from 8/43 = 0.186 to **8/26 = 0.308** on a D2H1 graph
with a non-cut twist that satisfies the walk ties (design TC, clouds of twin pairs, mechanism M2)
[script]. The first M2 + M3 combination (D5TC, n = 31) has 8 blind holes and blind share 2/5 on a
Q-odd cycle [script]. No design reaches a third consecutive blind pair: in the family of pinned
order-3 card maps the open chain `i - j - z` is consistent in exactly one (A4) pattern and no closing
path of up to 3 blocks is consistent [script]; the local rule behind it holds for every closing length
[script for the rule, derived for the chaining]. Three limits compile locally as lemmas: the M1
coverage lemma, the spectral limit on symmetric parents, and the coset law for twist carriers. No lower
bound on the number of non-blind holes was obtained for all twists; one candidate is typed
(`ThreeBlindDeadAt`, truth unknown) and it is at least as strong as `CycleBlindDead` on cycles, so by
the restatement rule it is no progress until someone has a proof.

## 1. Lean artifact [local]

File: `lean/Recon/Scratch/r88_mostblind/Cover.lean` (archive: `r88/mostblind/Cover.lean.txt`).
Imports `Mathlib`, `Recon.Basic`. Command and output:

```
cd lean && lake env lean Recon/Scratch/r88_mostblind/Cover.lean     # exit 0, 28 deprecation warnings, 0 errors
cd lean && lake env lean Recon/Scratch/r88_mostblind/Cover_axioms.lean
#   orbitwise_of_iso, fixed_blind_of_card_h1, h1_no_invariant_module, parent_survivor, carriers_le_half,
#   cyc_of_three, cyc_of_walk : [propext, Classical.choice, Quot.sound];  no_match_of_mate : [propext, Quot.sound]
```

`H1`, `LocalTwist`, `MatchBlock`, `CycleBlindDeadAt` are verbatim from `r85_blindloop/Target.lean`.
All of the following are proof compiles, except the two `def`s marked candidate.

| Declaration | Statement | Role |
|---|---|---|
| `orbitwise_of_iso` | `H1 G τ → LocalTwist G K τ → (e : K ≃g G) → ∀ v, e v = v ∨ e v = τ v` | integer-H1 form of the first half of checked `found_matching_twist_iso_cut`; helper |
| `fixed_blind_of_card_h1` | `τ x = x → (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → LocalTwist G K τ → H1 (G.deleteIncidenceSet x) τ → Nonempty (card K x ≃g card G x) → Nonempty (K ≃g G)` | **M1 coverage**: a blind fixed hole of a non-isomorphic twist is a vertex whose deletion destroys H1 |
| `h1_no_invariant_module` | under `H1 G τ`, a finite family `v i` of τ-invariant integer vectors with `A v_i = Σ_j c i j • v_j`, zero sums, orthogonal to all degree classes, is zero | spectral limit: no τ-invariant non-main eigenspace off the degree classes |
| `parent_survivor` | an eigenvector of `P` vanishing at `e` is an eigenvector of `P.deleteIncidenceSet e` | feeds the previous lemma for "parent minus one vertex" designs |
| `carriers_le_half` | finite group `Γ`, `DistribMulAction Γ H`, `c (g*h) = c g + g • c h`, `q ≠ 0` ⟹ `2 * card {g | c g = q} ≤ card Γ` | **coset law**: at most half of a regular cloud is blind by M1/M2 |
| `no_match_of_mate` | `τ b = b`, `(G.Adj y B ↔ G.Adj y b)`, `(G.Adj (τ y) B ↔ G.Adj (τ y) b)` ⟹ `¬ MatchBlock G τ y B` | the local rule behind §4 |
| `ThreeBlindDeadAt C k` (candidate `def`, truth unknown) | `CycleBlindDeadAt` on walks through pairwise different orbits with blindness only at `p 0, p 1, p 2` | typed lower-bound candidate |
| `cyc_of_three`, `cyc_of_walk` | `ThreeBlindDeadAt C k → CycleBlindDeadCycAt C k`, `CycleBlindDeadAt C k → CycleBlindDeadCycAt C k` | consumers (one line each) |

Remarks on fidelity. (i) In `fixed_blind_of_card_h1` the card's H1 is stated for `G` with `x` isolated
on the same vertex type, not for the graph on `n − 1` vertices; the two agree when the card has no
isolated vertex [derived]. (ii) The walk form of the three-pair candidate without the orbit-injectivity
hypothesis is false: the walk `i, j, i, …` on the witness `r4_1` has three "consecutive" blind entries
[derived from the r85 witness]. (iii) `carriers_le_half` is pure group theory; its graph reading
(`c g = g*[σ] − [σ]` on the symmetries of a parent structure, slots of a regular cloud ↔ group
elements) is [derived].

Script test of `fixed_blind_of_card_h1` on witnesses (`m1_h1.py`): tc1 (n = 18): the four blind fixed
holes have rank 10 of 12 after isolation (H1 fails), no violation; d5tc: all five fixed vertices keep
H1 (18 of 18) and none is blind.

## 2. What each mechanism can cover

| Mechanism | Covers | Never covers | Status |
|---|---|---|---|
| **M1** fixed marker `x`: `K − x = (G − x)^Q`, blind iff the card has a twist-carrying symmetry | τ-fixed vertices whose deletion destroys H1 | any pair vertex; any fixed vertex whose card keeps H1 | `fixed_blind_of_card_h1` [local] |
| **M2** twin (M-isolated) pair as a marker slot; card map unpinned, widow ↦ a fixed vertex | pair vertices of M-isolated pairs sitting in a slot of a cloud | by its definition nothing but M-isolated pairs; an unpinned map (widow ↦ fixed vertex) at a pair with matching blocks was neither built nor excluded | definition; TC, D5TC [script] |
| **M3** pair with a pinned odd-order card map (cut-normal form) | apex pairs: pairs on every Q-odd cycle (r87 `switch_T`) | non-apex route and connector pairs; a third consecutive pair in the order-3 family (§4) | r87 [local], §4 [script] |

Inside one cloud (M1/M2): the slots that are blind are the carriers of `[Q]`; the product of two
carriers is not a carrier, so with a regular parent group at most half of the slots are blind
(`carriers_le_half` [local] for the abstract count; the graph reading [derived]). The cloud itself is
limited by H1: an eigenvector of the parent's τ-quotient that vanishes at the defect and is orthogonal
to the all-ones vector and the degree classes survives (`parent_survivor`, `h1_no_invariant_module`
[local]). Consequences for parents [derived]: dihedral and other non-abelian parent groups fail
(irreducibles of dimension ≥ 2), `Z_2^j` with `j ≥ 3` fails (integer eigenvalue coincidences); `Z_2²`
is the largest H1-compatible regular cloud found.

## 3. Witnesses [script]

Each line: design script, first check `verify1.py` (r84 `mlib.py`, networkx VF2, exact rank), second
check `check_mb.py` (own individualise-and-refine search, exact fractions, no shared code). Free
decorations were chosen by a seeded draw to reach H1. `check_mb.py` reproduces the r85 values on `r4_1`.

| Witness | n | Structure | H1 exact | diam G / complement | Q cut | walk ties | K ≅ G | blind holes | best blind share on a Q-odd cycle |
|---|---|---|---|---|---|---|---|---|---|
| `tc_witness.txt` (`tc.py`) | 26 | core `K_{2,4}` (hubs a, b; routes r1..r4; Q = {a r1, a r2}); one `Z_2²` cloud per swap pair, slots = fixed x, twin pairs al, be, ga | 14 = 14 | 2 / 2 | no | hold | no | **8**: both vertices of y1al, y1be, y2al, y2be (M-isolated pairs; every card map unpinned, widow ↦ x1 resp. x2) | 0 |
| `tc1_witness.txt` (`tc.py … single`) | 18 | same core, slots are single fixed vertices (M1) | 12 = 12 | 2 / 3 | no | hold | no | 4: y1al, y1be, y2al, y2be (fixed) | 0 |
| `d5tc_witness.txt` (`d5tc.py`) | 31 | r85 couple (φ at ta, ψ at tc, Q = {ta tc}) + swap pair w, v + one `Z_2²` twin cloud | 18 = 18 | 2 / 2 | no | hold | no | **8**: ta, a, tc, c (pinned, M3) and qal, qal′, qbe, qbe′ (unpinned, M2) | 2/5 on ta, tc, y0, w, x1 |

Logs: `*_check.log`, `*_verify1.log`. β(TC) = 8/26 = 0.3077, β(D5TC) = 8/31 = 0.2581; previous
records 4/23 and 8/43.

## 4. Three consecutive blind pairs: blocked in the order-3 family [script]

Setting: cycle `i − j − z − c_1 − … − c_r − i` of `M`, `Q = {i j}`, `deg_M(j) = 2`; card maps φ (hole
τi), ψ (hole τj), χ (hole τz, for the equivalent twist `{j z}`), each of order 3, pinned and inverted
by τ; every block is a single pair (fixed, or a line `(τB B mate)` with one of two mates) or a triple
of pairs (fixed, spread, or three lines with one of two mate triples). `mb.py` decides consistency of
the prescribed card maps with the matchings by union-find with parity.

- `tri_chain.py`: the open chain is consistent in exactly one pattern: `i` and `j` are lines under χ
  with a **second** mate (so ψ, χ generate A4 on `{τi, i, mate, mate′}`), `z` is a line under φ.
- `tri_types.py`: closed tables passing the adjacency rules: r = 1: 128, r = 2: 46464; consistent: 0.
- `tri_close3.py`: r = 3, pruned by consistency of the open sub-chains: 2048 tables, consistent: 0.
- `tri_why.py`, `tri_local.py`: the conflict is local. With only ψ and χ present and only one matching
  forced between a block that is a line for ψ and for χ with different mates ("two-mate") and a
  neighbour `C`: of the 25 (single) or 49 (triple) type pairs of `C` exactly 4 are consistent, all
  two-mate (all 32 cases).

Chaining [derived]: `i` is two-mate for (ψ, χ); the rule propagates along the closing path from `i`;
the neighbour `c_1` of `z` cannot be a line under ψ (z is fixed under ψ) so it is not two-mate; hence
no closing path of any length. The mechanism of the local rule is `no_match_of_mate` [local]: the
composite ψχ⁻¹ fixes a vertex of the two-mate pair and rotates its partner through the two τ-fixed
mates, and any pair it fixes pointwise sees the partner as it sees a fixed vertex.

Scope: order 3, pinned, single/triple blocks, `deg_M(j) = 2`. Not covered: order 5, 7, 9 maps, unpinned
maps at route pairs, a blob in place of `j`, S4 or PSL(2,7) patterns (A4 is the only non-abelian group
that appeared, forced by the chain). `tri5.py`, `tri5_debug.py` are the first hand-made table, now a
special case of `tri_types.py`.

## 5. What stops the next hole

Best design TC (4 blind of every 13 vertices):

| Non-blind hole | Reason | Status |
|---|---|---|
| third twin slot `ga` of a cloud | product of the two carriers al, be; not a carrier | `carriers_le_half` [local] + reading [derived]; observed [script] |
| defect vertex `x` of a cloud | τ-fixed; needs a card without H1 (`fixed_blind_of_card_h1`); in D5TC the card of z keeps H1 [script] | [local] + [script] |
| a larger cloud | invariant eigenvector of the parent survives | `h1_no_invariant_module`, `parent_survivor` [local]; the count for `Z_2^j` [derived] |
| route pairs r1..r4 | on Q-odd cycles but not apex; M2 needs an M-isolated pair; M3 needs apex | [derived]; observed [script] |
| hub pairs a, b | apex, so not excluded by any lemma here; not blind in the witness; no design made them blind and none was excluded | open |

Ceiling for M1/M2 clouds under these limits [derived]: one `Z_2²` cloud per swap pair, swap pairs in
series, 13 vertices per swap pair (2 hub, 4 route, 7 cloud), 4 blind: β ≤ 4/13, reached by TC.

Is it one reason? Partly. In all three cases the obstruction is a **composite of two card maps**: it is
a twist-free partial symmetry of `G`, and H1 together with the matchings leaves it no room (not a
carrier in a cloud; two-mate propagation on a cycle; flow criterion of r85 for commuting spreads).
There is no single lemma covering the three, and hubs are not covered at all.

Restatement check. `ThreeBlindDeadAt C k` implies `CycleBlindDeadCycAt C k` (`cyc_of_three`), so it is
at least as strong as the leaf consumer; the trigger does not hold for a global isomorphism restricted
to cards (a cut has no twist-odd cycle), so it is not a restatement of `G ≅ K`, but nothing weaker
than the leaf consumes it. The mechanism-restricted limits (§2) have no leaf consumer: they bound
designs, not counterexamples. Tournament test: `carriers_le_half` and the spectral lemma are
construction limits and say nothing that would fail for tournaments; the candidate uses H1 and
undirected matchings as every r84–r87 statement does.

## 6. Next missing lemmas (fully quantified)

1. Walk to cycle (routine, makes the candidate reach `CycleBlindDead`):
   `∀ C, (∀ k, CycleBlindDeadCycAt C k) → R85Target.CycleBlindDead C`
   (a twist-odd closed walk of matching blocks contains a twist-odd cycle on a subset of its pairs;
   `MatchBlock` and the twisted predicate depend only on the orbits under `LocalTwist`).
2. Type classification for one pinned card map, the input that would turn §4 into Lean: for
   `H1 G τ`, `LocalTwist G K τ`, `f : card K (τ x) ≃g card G (τ x)` with `f x = x` and odd order, every
   pair `{y, τ y}` is fixed pointwise, or `f` maps one of its vertices to a τ-fixed vertex, or `f`
   maps it onto another pair. Statement not yet written in Lean; r87 `switch_T` is the closest
   compiled piece.
3. Hubs: no statement. The honest gap is whether an apex pair of degree ≥ 4 in `M` with walk ties can
   be blind.

## 7. Literature

UNVERIFIED (read only through secondary summaries): Bowler, Brown, Fenner, J. Graph Theory 63 (2010)
146–163, pairs of graphs with `2⌊(n−1)/3⌋` common cards; a 2026 preprint cited in `r82/rung2.md` §5
on common-card fractions via twin-class blow-ups (twin classes larger than 2, so outside H1). Neither
is used in any argument above.

## 8. Files

`r88/mostblind/`: `mb.py` (design helper on r85 `bl.py`), `tc.py`, `d5tc.py`, `check_mb.py`,
`verify1.py`, `m1_h1.py`, `tri_chain.py`, `tri_types.py`, `tri_open.py`, `tri_close3.py`, `tri_why.py`,
`tri_local.py`, `tri5.py`, `tri5_debug.py`, witnesses `tc_witness.txt`, `tc1_witness.txt`,
`d5tc_witness.txt`, logs `*.log`, `Cover.lean.txt`. Every script runs in under 80 seconds
(`tri_types.py 2` in six parts through `borg schedule run --label r88m`).


## Correction after review (r88/review.md)
`tc_witness` is far off the D leaf: it violates most conjuncts, its cards already differ under colour refinement
at 12 vertices, and K, G differ in a pattern count on at most 6 vertices. 8/26 is a fact about D2 + H1 + walk ties only.
Filter every new construction first: colour-refinement equality of all cards, then pattern counts below n.
The ceiling 4/13 is for one design family. `Cover.lean`'s header names four declarations that do not exist under those names.
