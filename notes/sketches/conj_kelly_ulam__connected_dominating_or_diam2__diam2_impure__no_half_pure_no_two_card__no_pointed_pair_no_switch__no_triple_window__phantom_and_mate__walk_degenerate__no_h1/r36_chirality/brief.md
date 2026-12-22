# Round 36 brief: the coloured-deck chirality statement

Paper research round, chosen by the user on 2026-12-22 after round 35. The Lean-first
rule is suspended for this round, as in round 35b. Paper mathematics is the work, and
every argument stays a sketch until it is formalised and gated. No graph enumeration or
sampling; explicit hand-built graphs and group constructions are welcome.

## The statement (from round 35, line C, section 6-9)

A *bicoloured graph* is (K; A, C) with K a finite simple graph and A, C subsets of V(K).
Its *ordered-coloured deck* is the multiset over z in V(K) of the isomorphism types of
(K - z; A - z, C - z), where an isomorphism must map the first colour class onto the
first and the second onto the second.

**Chirality statement (CS).** Let K be connected and A in Aut(K)·C. If (K; A, C) and
(K; C, A) have the same ordered-coloured deck, then some automorphism of K maps A to C
and C to A.

Call (K; A, C) *Kelly-achiral* when the two decks agree and *achiral* when such an
exchanging automorphism exists. CS says Kelly-achiral implies achiral.

## Why it matters

Line C reduced the repeated-card part of the leaf, in the degree-gap class with
J = G - {x, y} = K1 ⊔ K2 (the half-swap case), to statements of this shape: a failure of
CS gives two non-isomorphic graphs with equal decks once x and y are recognisable from
the deck. The equivalence with that case is not proved (round 35 referee). Read
`notes/sketches/<leaf>/r35_research/double_coset/` (notebook sections 6-9, both referee
reports, `check_halfswap.py`) before starting.

## Known so far

- The half-swap control: two 26-vertex graphs with equal characteristic polynomial,
  matching polynomial and tree number but only 2 of 26 common cards. So counting
  invariants of spanning type cannot decide CS; the cards do.
- Kocay 1984b (read in full in round 35): card maps of a pseudo-similar pair have one open
  orbit; pair-orbits; Problems 3.4-3.5 open.
- Odd-order Aut(K): no automorphism exchanges two distinct sets (an exchanging element has
  even order on {A, C}), so there CS says the two decks always differ.

## Sanity tests

CS concerns undirected graphs. Say where an argument uses symmetric adjacency. Check the
analogue for tournaments (orientations) and for coloured hypergraphs, and whether known
counterexamples there (Stockmeyer, Kocay) are counterexamples to the analogue of CS.

## Deliverable

`notes/sketches/<leaf>/r36_chirality/<line>/notebook.md`: what you read (exact
citations, full text or not), definitions, numbered claims with full proofs, the outcome
(proof under stated hypotheses, an explicit counterexample to CS or to its analogue, or
the precise stopping point with the missing statement), and the continuation.
