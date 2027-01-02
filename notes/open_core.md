# The open core: map of the four frozen leaves (2026-12-23, after round 38)

Everything below `conj_kelly_ulam` that is not checked sits in four frozen leaves. A leaf
closes only by a gate-checked proof, a checked negated twin, or a kernel-checked reduction;
nothing here is checked unless it says so. "On paper" means a refereed sketch.

Write `<P>` for the common prefix
`conj_kelly_ulam__connected_dominating_or_diam2__` and `<C>` for the chain
`no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`.

| # | Leaf | Short name | Worked on | Ledger dead ends |
|---|---|---|---|---|
| 1 | `<P>diam2_impure__<C>__no_h1` | **D-noH1** | rounds 28–38 | 14 |
| 2 | `<P>diam2_impure__<C>__h1_cyclic__no_rigid_connected` | **D-cyc** | round 28 only | 0 |
| 3 | `<P>dominating_edge_impure__<C>__no_h1` | **E-noH1** | never directly | 0 |
| 4 | `<P>dominating_edge_impure__<C>__h1_cyclic__no_rgd_conn` | **E-cyc** | never directly | 0 |

The E-leaves are the dominating-edge twins of the D-leaves: same chain of negated clauses,
the first conjunct differs (dominating edge instead of diameter 2). Proofs that do not use
that conjunct port across.

## 0. Round 42: what the four leaves are

Compiled locally (`r42_free`, `r42_relate`): each leaf is reconstruction on a plain class
(diameter ≤ 2 both ways, or a dominating edge; with or without an integral-H1 involution);
the four together are equivalent to the conjecture. The negated clauses are automatic for a
minimal counterexample and remain usable hypotheses; the checked classes are the progress.
The common blocker of both H1 leaves is `CardOrbitwiseOn` (round 41).

## 1. D-noH1: no integral-H1 involution

**State.** Rounds 29–34 (Lean-first): certificate and alignment routes, all dead with
reasons in the ledger; `JoinedConstraints`, `CertificateSound` compile locally (r34).
Rounds 35–38 (paper, user exception): the repeated-card part.

**What is known on paper (refereed).**
- r35 Theorem 10: for n ≥ 8 the pair profile multiset (adj, deg, deg, codeg) is a deck
  invariant under the leaf's diameter clauses. Lemma T (twin-free transfer).
- r35 Claim 7 / r37 Theorem R: at a repeated non-twin pair with a degree gap, or with the
  deck-checkable marking (W1), (W2), reconstruction **is equivalent to** the marked-deck
  statement MDS for (J = G − x − y; A, C).
- r36: the coloured chirality statement does not bear on this leaf; it follows from the
  reconstruction conjecture (Lean draft `r36_cs_of_rc`, compiles locally).
- r38: MDS holds when (J; C) is card-rigid at one vertex (O3a); for quotients C5, C6
  (MK1), at a card-rigid quotient position with a size imbalance (MK2); for J0[P_m],
  J0[K] (S11, S12). O6: equal marked decks fix bicoloured subgraph counts up to half size.

**Open, exactly.**
- MDS for J prime with (J; C) card-rigid nowhere; and for non-prime J whose quotient is
  not card-rigid everywhere, with chiral size-balanced module labels. No example known.
- R1 pairs without marking: non-hole-swapping pairs, second copies of J, pseudo-hole
  pairs (r37 Claim 9). No leaf clause speaks to them.
- **Unclear:** how much of D-noH1 has a repeated card at all. The repeated-card work
  (r35–r38) covers only graphs with G − x ≅ G − y; the distinct-card part ended at r34
  ("Separates forces corank ≤ 2, distinct cards, trivial Aut"). No reduction of the leaf
  into these two parts has been stated or checked.

**Reusable drafts (local, not proposed).** `normalForm` (r37, `r37_profile_sep`), the
r36 padding lemma `chirality_statement_of_reconstructionConjecture`, r34
`JoinedConstraints`/`CertificateSound`. O6 is a Lean candidate with no draft.

**Status: parked.** Six rounds narrowed it; none closed any part. Do not restart it
without a new reduction that a builder can state in Lean.

## 2. D-cyc: integral-H1 involution, but none rigid-connected

**State.** Round 28b checked the sibling `…__h1_cyclic__h1_rigid_connected`: graphs with
an integral-H1 involution τ whose pair part is rigid, whose matching graph is connected
(cut form) and with 2 ≤ |F| ≤ |P| τ-fixed vertices are reconstructible (consumer
`PairRigidConnectedReconstruct`, `GluingAtFixed`). The remainder is this leaf.

**Open, exactly** (round 28 report): the τ with |F| ≤ 1 fixed points; non-rigid pair
parts; disconnected matching graphs; |F| > |P|. Untouched since round 28.

**Round 39 (checked after merge):** reduced into `__g`, `__q`, `__p` (gate ACCEPTED) and the
remainder `__r` (frozen): every integral-H1 involution is blocked at all fixed vertices and
pinned pairs. `__r` sits at the 200-character id cap, so only a direct proof can close it. Round 40:
`S_r ⟺ CutBlocker` (compiled both ways), which is lemma ML restricted to the class.
Round 41: the clauses are free, `S_r ⟺ ClassReconstructible D2H1` (diameter ≤ 2 both
ways, some integral-H1 involution); the ML wall is a missing τ-orbit-preserving card map.

**Why it was the target.** It sits next to checked machinery; each sub-case is a
concrete formal obligation; a by-cases reduction into those sub-cases is kernel-checkable
and its children are honest (each is a weaker hypothesis on the checked consumer).

## 3–4. E-noH1, E-cyc

Never attacked directly. r36 (relevance line, refereed): a non-exceptional counterexample
to the chirality statement would falsify an E-leaf, and CS closes the two-component gap
class that lives there. Whatever closes D-cyc should be tried on E-cyc by token diff.

## Round 44: membership search (evidence only)

No named graph evaluated (153 with both diameters 2) lies in D-noH1 or D-cyc; all lie in the
checked W3 class. Near misses: GRRs of Z7⋊Z3 minus a vertex (D-noH1 side) and C19^5 − v and
18 further C_n^k − v (in D2H1, pass the H1 layer, excluded by T+, T, W3, PC+). See
`notes/rounds/44.md`.

## Round 45: symmetry-explained coincidences (local Lean)

Compiled (Scratch): for non-regular G, automorphism-induced 2-card isomorphisms put G in T+
and W3; D-noH1 members are non-regular, and an asymmetric member has no `Induced2` pair. The
leaf is the pseudo-similar case: 2-card coincidences not induced by automorphisms. No
reduction. See `notes/rounds/45.md`.

## Round 46: pseudo-similar pairs (literature + local Lean)

No literature on pseudo-similar vertex pairs. Lauri's dichotomy compiled; the shared-vertex
configuration `Cfg0` is generic and excluded by no leaf clause. The pair descent as stated is
vacuous (deleted set unconstrained). Clean split: leaf ∧ ¬Cfg0 (every card automorphism
extends) vs leaf ∧ Cfg0. See `notes/rounds/46.md`.

## Round 47: every card automorphism extends (local Lean, blocked)

On leaf ∧ NoCfg0 the T+, W3, T counts reduce to plain inequalities and 2-card automorphisms
extend, but no link from disjoint impure coincidences to Cfg0 was found. Open defs
`LeafNoCfg0Empty`, `LeafTwoLevelEmpty`. See `notes/rounds/47.md`.

## Round 48: RigidHub (local Lean, new reconstructible class)

`rigidHub_reconstructible` compiled: graphs with an integral-H1 involution and two rigid
pair orbits glued along the matching graph are reconstructible; `S_r ⟺` reconstruction of
D2H1 ∧ ¬RigidHub. Non-vacuous (C19^5 − v), not contained in the H1 siblings; unknown
whether it meets the leaf. After PR #94 (id cap 236): r reduced into `__h` (RigidHub, gate ACCEPTED) and `__x` (frozen remainder). See `notes/rounds/48.md`.

## Round 49: E-cyc ported

E-cyc reduced like D-cyc: `g`, `q`, `p`, `r__h` checked (cite the D proofs), remainder
`…__no_rgd_conn__r__x` frozen. Open leaves: D-noH1, `D__r__x`, E-noH1, `E__r__x`.
See `notes/rounds/49.md`.

## Round 50: StarConstant is the class statement (local Lean)

StarConstant ⟺ reconstructibility of real-H1 graphs with one rigid orbit; generic
(`cutAll_iff`), no localisation. Live target: `StarNormal` on `__x ∩ OneRigid` using ¬`__p`
(p2 or p3 fails at u). See `notes/rounds/50.md`.

## Round 51: PinX split of the cyclic remainders

- D-cyc `…__r__x` and E-cyc `…__no_rgd_conn__r__x` each reduced to {`__pin_x`, `__rest`}; both
  `__pin_x` children checked by the gate (p1 ∧ p2 ∧ p3x, p3x weaker than `__p`'s p3, strictly).
- Live leaves: the two `__rest` children. Gain over `__x` unknown (no leaf member known).
- Next formal obligation: the obstructed pinned case, using a second card at a vertex of J.

## Round 52: second-card split (PinObsY)

- Both `__x__rest` leaves reduced to {`__y`, `__r`}; both `__y` children checked by the gate
  (p1 ∧ p2 ∧ YCond: obstructions constant, or forced constant by a second rigid orbit).
- Live leaves: the two `__rest__r`. Class-level gain witnessed (G10), leaf-level gain unknown.
- Next: the residual doubly pinned pair (needs a third orbit or a global input), or the
  graphs with no pinned pair at all.

## Round 53: step back to the spanning layer

- Kocay's lemma for hypomorphs compiles locally (spanning disconnected-type counts, spanning
  trees, connected spanning counts per edge number). Foundation; transfers to tournaments.
- Spectral blindness of the aligned twist compiles locally (`twist_blind`): charpoly, cards and
  depth-2 deletions do not see [Q] on the CFI-necklace profile. Spanning spectral data is dead as
  the missing input for ML there; depth ≥ 3 is not excluded.

## Round 54: depth extension; H1-cyclic leaves paused

- `twist_depth` compiles locally: depth-d spectral decks of G and G^Q agree off the uncovered
  family; on CFI necklaces with ℓ gadgets that family is empty below ℓ. Dead end recorded on both
  `__rest__r` leaves. The H1-cyclic line is paused; open: nested decks, Laplacian spectra.

## Rounds 55–56: shortlist lines; walk-diagonal reduction

- Round 55: §6.1 𝔽₂ chain gluing dead; §7.1 2-primary mechanism dead; §7.2 asymmetry open in
  D2H1 only (`notes/rounds/55.md`).
- Round 56: both `__r__x__rest__r` leaves reduced into `__walk_diag` (checked) and `__r`. The
  open H1-cyclic leaves are now `…__rest__r__r`: non-cut twists with equal signed closed-walk
  diagonals at every vertex (`notes/rounds/56.md`).
- Round 57: further reduced into `__wf` (checked: walk-diagonal plus card fractional tie) and
  `__r`; open H1-cyclic leaves are `…__rest__r__r__r` (`notes/rounds/57.md`).
- Round 58: marked pair-card rigidity PR (checked, G-only) split off all four leaves. Open:
  `…__no_h1__no_pair_rigid` (D, E) and `…__rest__r__r__r__r` (D, E) (`notes/rounds/58.md`).
  Round 59: that split is empty on all four leaves (¬PR follows from PC+); PR⁺ is tautological
  at its top. Audit: the earlier side splits pin_x, y, walk_diag, wf are undecided (neither
  shown empty nor shown to remove a member); ¬DWC1 is implied by H1C (compiled, local)
  (`notes/rounds/59.md`).
- Round 60: pairing method (local compile): under H1, Kelly ties transport rooted counts in a
  regime (k + max(r, D) ≤ n); ColHagosTarget ⇔ GlobalTieTarget, whose open part is hom counts of
  patterns on ≥ n vertices (`notes/rounds/60.md`).
- Round 61: pairing method does not close the leaf (`pin_ceiling`: pinned words L ≤ 2;
  witness W7); exact blocker the Prop `Stage1Cut` (`notes/rounds/61.md`).
- Rounds 62–64 (local compiles): cheap transport `pm_cheap` (cost s₀ ≈ 4–5), `rh_diff`,
  `hypo_rooted_copy`, local rigidity form. The H1-cyclic leaf closes if a G-only rigidity
  counting statement holds for H1 graphs (`notes/rounds/64.md`).
- Rounds 65–66: averaged and pinned forms (local); no uniform-average proof; the open
  statement is `RoomTarget66` on the leaf: needs a bound on the spanning cost s₀ or a treatment
  of Hadamard-type MG blocks (`notes/rounds/66.md`).
- Rounds 67–69: no new field needed (fodder audit); toral blocks reduce to cost; the fixed-card
  arena removes the n ceiling but its residual is the `__q`/ML wall (`TransportTarget`); a closing
  argument must use a moved card (`notes/rounds/69.md`).
- Rounds 70–71: moved-card trichotomy; the odd branch is equivalent to the G-only
  `OddSplitTarget` (Kocay shape); `h1_card_similar` compiled (`notes/rounds/71.md`).

## Next target

D-cyc, Lean-first (`docs/lean-first.md`): build directly against the open sub-cases of
the checked consumer, reduce by cases where a sub-case is genuinely smaller, then port to
E-cyc. D-noH1 and E-noH1 stay parked until a new formal reduction is on the table.

- Rounds 72–74 (local compiles, nothing checked): Kocay forms (`oddSplitTarget_iff_kocay`),
  `card_iso_orbit`, leaf down to 22 conjuncts, `no_det_of_c11` (leaf members have drn ≥ 3).
  Right-polarity residuals: `∃ u ≠ v, TwoCardDet` (PC+) and `ResidualRigidTriple` (W3). Both
  need control of 2-card isomorphisms under H1. noH1 leaves: exact forms only, dead end logged.

- Rounds 75–76 (local compiles, nothing checked): leaf-emptiness via W3/T+ is dead on
  positive conjuncts (CE12, `ce12_posD`; ¬W3 is script evidence). The DET residual with Core
  as hypothesis is a restatement of emptiness (r75 review F1). Only PC+ contains every
  positive-conjunct graph on record; informative residual untyped.

- Rounds 77–78 (local compiles, nothing checked): `ResidualPC` typed, open, no proof route.
  Whole-deck composition and the whole-map walk system are both restatements
  (`iso_iff_comp_one`, `tame_iff_apexHagosDet`); walk data at one card cannot tell a hypomorph map
  from a card automorphism.

- Rounds 79–80 (local compiles, nothing checked): cross-field technique search in openai/math gave
  no fundable idea. Coloured induction is equivalent to the conjecture (`rc_iff_colRC`) and helps
  only at a vertex or τ-orbit that every card map keeps; no leaf conjunct supplies one, and
  C19^5 − v satisfies the positive conjuncts without one.

- Rounds 81–83 (local compiles, nothing checked): first graph with no tame vertex (G24, in checked
  classes, not on a leaf); no graph known where one K ≇ G fits every card with walk ties (best 36 of 39,
  51 of 78). Card maps of a counterexample are pairwise distinct and their relative maps generate a group of
  order > n (`rev_hol_card`). `TwoGroupDead` (excludes 2-group systems, false for tournaments) is open.
  No leaf conjunct meets any constraint on card-map systems.

- Rounds 84–87 (local compiles, nothing checked): diameter ≤ 2 can be added by framing and helps only through
  fixed-vertex cards or counts. Small rings (F = ∅, digon routes 2, connectors ≤ 1) carry no aligned non-cut twist
  (`ring_short_connectors_empty_unconditional`). The gluing identities found gain one unit of Kelly budget (not a derived upper bound); counting line
  stopped. `CycleBlindDead` implies the D2H1 class; best construction has half the pairs of an odd
  loop blind. Signed closed-walk ties are already leaf conjuncts (round 56). Rounds 18–22 have no
  round reports: list `deep/` first.

- Rounds 88–90 (local compiles except the walk corank two step; no leaf closed): one H1 twist can hide at 8 of 26 holes, but that graph is far off the D
  leaf. Whether H1 forces a pinned card map at a pair with a matching neighbour is open. Re-planning (r89) gave no line that
  could close a leaf. Walk corank two: step `found_walk_corank_two` (round 90 addendum); every example found with
  p, q >= 2 already satisfies `walk_rigid_apex`, so the class may remove nothing from a leaf. Corank 3 and more: open, the
  reflection fails.

- Round 91 (local compiles, nothing checked): when the non-main polynomial is irreducible, one rational reflection inverts every
  card map on one side of a cut, at any walk corank. Holes on the two sides constrain disjoint parts of it, and no joint
  relation was found; `ReflectCore` is open. Reaches only the noH1 leaves, no member known (`notes/rounds/91.md`).

- Round 92 (step `kelly_weighted_counts`; the rest local compiles): weighted Kelly lemma for all graphs, patterns may carry walks of any length. It
  adds walk-weighted signed ties on the H1 leaves and excludes the Q-blind twin in a range [paper]; dense twists survive. Rutz's
  preprint (distinct walk sequences) passed two AI referees, unchecked. Open: `CR(L)`, `BR1` (`notes/rounds/92.md`).

- Round 93 (local compiles; steps `found_distinct_walks`, `found_one_twin_pair` proposed, not checked): Rutz's theorem for
  n ≥ 14 compiles in full. With exactly one repeated walk pair and n ≥ 20 the two rows of the pair in A_G − A_H are opposite,
  and the class is done when the pair are twins; open when both rows are zero. CR(3) is false as stated (W20). Bears on the
  noH1 leaves only (`notes/rounds/93.md`).

- Round 94: `found_distinct_walks` (n ≥ 14) and `found_one_twin_pair` (n ≥ 20) accepted by the gate, no leaf closed. Many walk
  classes: block sums of A_G − A_H vanish when 2r ≤ n + 2D [local]; tree and walk identities alone cannot use that for the noH1
  leaves (srg(25) minus a vertex) [paper]. Missing: a class-preserving card map (`notes/rounds/94.md`).

- Round 95 (local compiles and scripts, nothing checked): openai/math release of 2026-12-31 scanned paper by paper, nothing usable.
  Deck-free forms: a one-graph restatement (`reconstructible_iff_l2g_univ`) and a stronger open statement FDS (forward-degree words
  over all orderings determine G), which implies the conjecture and has no proof route yet (`notes/rounds/95.md`).

- Round 96 (steps `kelly_adjacent_pair_deck`, `kelly_walk_class_iso` accepted by the gate; no leaf closed): vertex pairs with adjacency,
  degrees and two-vertex-deleted subgraph are in the deck, and walk classes induce isomorphic subgraphs. Triples stop at a rank-2
  kernel, two walk values stop at the transport wall. Near-symmetry, marginal and rigidity theorems do not apply (`notes/rounds/96.md`).

- Round 97 (local compiles, nothing proposed): three attempts to invent a tool on the system of card maps (parity, linear repair,
  descent) failed for stated reasons; main control is now the 5-point 3-uniform hypergraph pair, not tournaments (`notes/rounds/97.md`).
