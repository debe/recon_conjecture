# Round 88 red-team review (r86 glue, r87 loopwall, r88 mostblind, pinned)

Nothing here is checked. **[script]** = own code in `r88/review/` (no shared code with the thinkers' tools; exact
integers/fractions), **[r44]** = existing evaluator `no_h1/r44_member/eval_leaf.py`, **[paper]** = my argument.
Compiles were not repeated. No compiled theorem was found unfaithful. The flaws are in prose around them.

## Flaws, by weight

1. **`tc_witness` is far off the D leaf** (`mostblind.md` does not claim otherwise, but does not say it). Table in §1.
   K and G already differ in a pattern count on at most 6 vertices, and no tied non-cut twist of G has all cards
   fractionally isomorphic, so G lies in the round 57 class WF. 8/26 is a fact about D2 + H1 + ties, not about the leaf.
2. **`pinned.md` §0 and §4, `rounds/88.md`: "walk and orbit-separation data cannot decide" the existence question (iii)
   does not follow.** The evidence is `unpinned_n9`, where the widow 5 and its image 7 are similar in the card. If
   a and f(a) are similar in G - u, composing f with that automorphism gives a pinned map. n9 has one at every moved
   hole [script]. It contradicts only (i), "every map is pinned". For (iii) one needs f(a) walk-equal to a in the card
   and NOT similar to it; no such example under H1 is given. (iii) stays open, and so does this route.
3. **Main-session note in `loopwall.md`: conclusion right, cited reason insufficient.** `tie_dichotomy` does not give a
   shortest cycle, and its second alternative is compatible with the `CycleWallAt` hypothesis. Example
   (`review/theta.py`): triangle 1,2,3 with 12 twisted, plus 2-{x,x'}-{y,y'}-3 with one signed 4-cycle. Every twist-odd
   closed walk meets 1, 2 and 3, yet every vertex of the 5-cycle 1,2,x,y,3 lies on twist-odd 5-cycles of both signs.
   Repair: use `least_bad_shape` (same file, minimal length). See §3.
4. **`glue.md` §1, "the connected ones are the tree-like assemblies (each merge joins two parts)" is false in general.**
   It holds when the total is n + (number of parts) - 1. Two parts of total n + 2 glued at two points are connected,
   span, and are not tree-like; the note's own next bullet uses them. Nothing downstream needs the false form.
5. **`glue.md` §2, "+1 and nothing else" is not derived as an absolute statement.** It describes the identities written
   down. By the note's own completeness claim, an absolute upper bound on what gluing yields would be a non-reconstruction
   statement. No sharpness example is given.
6. **`general_twist_glue` at p = 0 is not new.** There the sum over x collapses to signed closed ℓ-walks at y, which vanish
   pointwise by the round 56 tie, for every q and with no budget. Content starts at p >= 1; the constant part of `g` in
   the `_span` form contributes nothing.
7. Small: `Cover.lean`'s header names `h1_no_invariant_eigvec`, `carrier_involutions_le_half`, `ThreeBlindDead`,
   `cycleBlindDeadAt_of_three`; none exists under that name. `hsum` in `h1_no_invariant_module` follows from `hdeg`.

## 1. MOSTBLIND

`tc_witness` [script, `basic.py`]: involution preserving G and K; 14 orbits = exact rank 14; both diameters 2; Q inside M,
not a cut; signed ties for k <= 2p + 1, hence all k (Cayley-Hamilton); K not isomorphic to G; exactly the 8 claimed blind
holes. Each has 64 card maps, all with f(widow) = f^-1(widow) = a fixed vertex, no matching neighbour, no tear off the
chain. `d5tc_witness` also confirmed: rank 18, 8 blind holes, 4 pinned (8 maps each, 9 tears), 4 of M2 type.

Leaf conjuncts of `tc_witness` (`d5tc_witness` agrees except where noted; there the quotient is rigid at all 5 fixed vertices and the
pinned-hole form applies at 10 of 13 pairs):

| Conjunct | Value | Source |
|---|---|---|
| connected, both diameters 2 | satisfied | script, r44 |
| not two-card narrow (N), not affine switch (AB), corank >= 2 (CR1) | satisfied | r44 |
| H1 exists; the involution is unique; M not acyclic | satisfied | script, r44 |
| not (rigid, M connected, ...) | satisfied, only because M is disconnected | script, r44 |
| not half-pure (P) | **violated**, at 7 of 9 degree values (one suffices) | script, r44 |
| D, GLUE, PP, SW, WR, PH, TW | **violated** | r44 |
| the "g" conjunct (tau-rigid moved part, two fixed vertices, no exotic map) | **violated** | r44; rigidity by script |
| quotient rigid at a fixed vertex | **violated**, at x1 and x2 | script, r44 |
| pinned hole, parity form | **violated**, at 10 of 12 pairs | script, r44 |
| pinned hole, J form and coupled form | **violated**: at those pairs the only odd inverted kappa is the identity, which forces J empty | script + paper |
| TransGen form | **violated**: vacuously, at the M-isolated pair y1al (quotient rigid without it) | script + paper |
| some tied non-cut Q with all cards fractionally isomorphic (not WF) | **violated**: 64 tied non-cut Q, 0 qualify; for the witness Q the 12 moved vertices a, b, r1..r4 (all 6 pairs) fail | script; on d5tc only the witness Q was tested, it fails at 16 vertices |
| no marked pair-card rigidity (PR) | **violated**, e.g. s = a, z = b | script |
| BS4 | undecided | r44 has no decision procedure |

The TransGen row matters beyond this graph: a leaf member can have an M-isolated pair, which M2 needs, only if deleting that
pair leaves the quotient non-rigid.

Kelly test: `general_twist_glue`'s sum at (ℓ, p, q) = (4, 1, 1) is -16 on `tc_witness`, not 0. Total 6 < 26, so plain Kelly already separates K from G. The p = 0 values are 0, as in flaw 6.

Lean statements:
- `fixed_blind_of_card_h1`: says what the note says. Card H1 is on `G` with x isolated; if the card has its own isolated
  vertex this form of H1 fails although the card's may hold (the note says so). K need not be tau-invariant.
- `h1_no_invariant_module`: correct. The consequences for dihedral groups and `Z_2^j` are paper only.
- `carriers_le_half`: pure group theory, correct. "At most half of a cloud is blind" needs the unformalised reading that
  blind slots inject into carriers of ONE class q in a regular action.
- `no_match_of_mate`: correct, but a two-line fact about adjacency. The composite of card maps is not in it; the
  link to three consecutive blind pairs is script plus paper.
- beta <= 4/13 is a ceiling for one design family, not for M1/M2 in general.

## 2. PINNED

`comm_dichotomy`, `match_tear`: faithful to the aligned-card setting (f fixes u, f : K - u -> G - u). For a pinned map the
excluded set is {u, tau u}, so `match_tear` is then `one_card_tear`. The exception clause is right and needed: all 512 + 32
maps at M2 holes of the two witnesses satisfy its three parts with no tear and K not isomorphic to G. It is a necessary
condition, not a characterisation. In both witnesses also f(a) = f^-1(a), which the theorem does not state.

Non-vacuity: `match_tear` has instances (32 maps in `d5tc`), all pinned. For its new part, an UNPINNED map at a hole with a
matching neighbour and K not isomorphic to G, no instance is recorded: the unpinned maps in `unpinned_n9` have
K isomorphic to G. The theorem is true there but untested, and is empty if (iii) holds with all maps pinned.

## 3. LOOPWALL

Is a `CycleWallAt` twist covered by `walk_diag`? At the level of twists, yes [paper]. Let every twist-odd closed walk meet every
pair of p, and suppose K = G^Q has all cards aligned with G, H1 holds and Q is not a cut. `signed_tie` gives the ties;
`least_bad_shape` gives a SHORTEST twist-odd cycle whose vertices lie on two such cycles of opposite sign. By the note's §4
steps 1-3 all shortest twist-odd cycles have the vertex set of p and no chord, so there is one cycle and one sign.
Contradiction. Two limits: (a) this uses the full deck and H1, `CycleWallAt` uses one pinned card and neither; (b) `walk_diag`
is a class of GRAPHS. A graph carrying such a Q need not be in it, since another Q may be tied. So write "such a twist is
never deck-aligned", not "such graphs are covered". "Do not fund k >= 3 as leaf progress" stands.

`pinned_tie`: faithful; f fixes hole and widow; output is the tie at the widow and widow -> hole. No H1, no deck.
`flow_anti_family`: faithful; needs a non-empty index (`i0`) and `hfix`, that every changed vertex is fixed by SOME map of
the family. `hfix` is the strong hypothesis, and quoting the lemma without it would be wrong. `lens` has it too.

## 4. GLUE

- Completeness: correct [paper]. Kelly counts are deck functions; the deck is the vector of (n-1)-vertex induced counts; and
  functions on a finite set are polynomials. The bound n(n-1) is right: the indicator of a deck with multiplicities m_C is
  the product of binom(d_C, m_C), of degree n since the d_C sum to n. State "modulo Kelly" in the "hence" sentence too.
- Three factors, total n + 2: the 4 x 4 system is invertible, and pre-glued parts stay below n. Correct.
- +1: correct for the compiled identities and for (★); see flaw 5.
- Rank above 3: the bound (first non-vanishing order <= beta - 1; at least 8 cycles when orders 0, 1, 2 vanish) is right.
  "None excluded" is right as a statement about the two-point method, and is realised: in `d5tc` (cycle rank 10) there are
  exactly 8 shortest twist-odd cycles, four of each sign, and the ℓ = 5 imbalance is 0 at every entry and arm [script].
  It does not say these ranks survive all gluing relations. For beta <= 3 the note does not claim exclusion, and none follows.
- Second layer: indices at D = 2 are right, and `SideSectorsUpTo` is equivalent to the emptiness. "Not controlled" is argued
  for theta and unicyclic patterns with two factors only; three-factor and other patterns were not examined. The note's caveat
  covers this; the headline does not.
- `general_twist_glue`: tau an involutive automorphism, fixed vertices allowed, Q inside the matching graph, ALL cards aligned,
  ℓ >= 3, q >= 1, ℓ + p + q <= n. New only at equality and p >= 1. If the conjecture holds, K is isomorphic to G in every
  instance; the hypotheses are still satisfiable (cuts). The cycle forms need tau fixed-point-free.

## Suggested wording changes

- `rounds/88.md`: add "the 26-vertex graph violates most leaf conjuncts, and K differs from G in a 6-vertex pattern count".
- `rounds/88.md`, `pinned.md`: replace "cannot decide the question" by "cannot force a given card map to be pinned".
- `loopwall.md` note: cite `least_bad_shape`; say twist, not class.

Future constructions should first pass two cheap filters before blind holes are counted: colour refinement equality of all
cards, and equality of pattern counts below n. Both fail here.

## Files

`r88/review/`: `rv.py` (engine), `basic.py`, `leaf.py`, `old.py` (r44 wrapper), `theta.py`, `arms.py`, logs. `leaf_d5tc.log`:
the line "tied noncut Q 0" means not computed (M has 19 edges). The first `leaf.py` run on tc hit its 110 s cap; it was
rewritten to stop at the first PR pair and rerun.
