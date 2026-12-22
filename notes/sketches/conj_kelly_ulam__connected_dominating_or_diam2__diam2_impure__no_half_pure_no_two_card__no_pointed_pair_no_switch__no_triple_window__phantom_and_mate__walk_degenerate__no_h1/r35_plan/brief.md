# Round 35 brief: the repeated-card part of the core

Leaf N = `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1` (frozen).
The user asked to attack the core. Phase: ideas only, 60 minutes, then the user selects.
Everything below that is not cited as checked is a sketch.

## Why this part

Write x ~ y when G - x and G - y are isomorphic. Linear certificates that force
Delta = A_K - A_G = 0 for every aligned hypomorph K cannot treat a non-twin pair x ~ y:
K = G.comap (swap x y) is aligned and K != G. Round 34 confirmed the limit for its own
certificate (`cards_distinct`, local Lean probe). So when a card class is nontrivial the
conclusion must be "K is isomorphic to G", with a real isomorphism to construct.

## Target

Assume N's hypotheses and some non-twin x ~ y. Find a mechanism that USES the
isomorphism theta : G - x -> G - y (a partial automorphism of G) to constrain or build an
isomorphism G -> K, or that produces a genuine obstruction (a candidate counterexample
structure). Say explicitly where the hypotheses of N, or a real property of symmetric 0/1
adjacency, enter. A mechanism for all graphs with a nontrivial card class is equally good.

Useful starting facts, by status:
- checked: `L_found_intertwining_card_extension`, `L_found_pair_deletion_descent`,
  `L_found_orbit_deletion_separation`, `L_found_orbitwise_involution_rigidity`,
  `L_found_matching_twist_normal_form`, `L_kelly_hom_count`, `kelly_fixed_point_*`.
- sketch: iterating theta moves x along an orbit path until it leaves the domain; Kocay's
  partial automorphisms and Godsil-Kocay pseudosimilarity describe this
  (`notes/literature/card_maps_beyond_counts.md` section 1).
- sketch: DC (every integer f orthogonal to walks and degree classes sums to 0 on each
  card class) makes card classes equitable; with classes of size at most 2 it gives H1
  (`deep/ideas_r28/algebraic.md`, Idea 1). So in N, DC forces a class of size >= 3.

## Closed: do not propose these again

1. Marginal-to-joint inference: any goal that asks for an actual card map with prescribed
   images because separate maps hit them (rounds 30-33, AnchorAtMin, ForceCompletion, B1),
   and inverting or realigning the family.
2. Any Delta = 0 certificate, including round 34 and its extension to larger patterns.
3. Vertexwise ties beyond walks, degrees and closed walks (`walk_degenerate/t1.md` sect. 4).
4. Anything assuming an integral-H1 involution: excluded by N.
5. Pure bookkeeping: a split whose children are the parent plus a possibly empty layer,
   unless one child is attacked by a stated new mechanism.
6. Lopez-type difference classes and direct use of Ille-Kocay (round 31).

## What to draw on

Read `notes/literature/{card_maps_beyond_counts,fields_menu,undeepened_lines,groups_and_harmonic}.md`
and at least one source outside graph reconstruction. Candidates: inverse semigroups of
partial automorphisms and extension theorems (Hrushovski/EPPA, Herwig-Lascar), groupoids
and cohomology of the deck, pseudosimilarity and its group constructions, amalgams and
coset geometries, transport from settings where the analogue is solved or fails
(Stockmeyer tournaments, Kocay hypergraphs). Verify citations or mark them UNVERIFIED.

## Required for each idea

1. The mechanism in at most ten lines, and the exact step where it would fail for
   Stockmeyer tournaments. If it does not fail there, the idea is wrong.
2. Why it is not one of the closed items.
3. A fully quantified first Lean obligation that carries mathematical content.
4. A kill test that one bounded sitting can decide.
5. Honest odds, separately for "the obligation compiles" and "it closes part of N".

"No idea survives" is an acceptable answer. Do not pad.
