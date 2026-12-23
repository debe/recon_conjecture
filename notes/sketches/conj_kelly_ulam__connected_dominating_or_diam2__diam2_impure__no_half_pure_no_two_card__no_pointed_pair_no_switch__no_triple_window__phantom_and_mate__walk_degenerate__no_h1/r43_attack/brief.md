# Round 43 brief: attack the diameter-2 core head-on

Paper research round, chosen by the user on 2026-12-23 after round 42 ("Attack"). The
Lean-first rule is suspended for this round, as in rounds 35b–38. Paper mathematics is the
work; every argument stays a sketch until formalised and gated. No graph enumeration or
sampling; explicit hand-built graphs are welcome.

## The target

Round 42 (compiled locally, `r42_relate.lean`): the two diameter-2 leaves together are
equivalent to

> **D2.** Every finite graph G with diam(G) ≤ 2 and diam(Gᶜ) ≤ 2 is reconstructible.

A proof may assume, about a minimal non-reconstructible G and any hypomorph H, every
negated clause of the leaf chain (they hold automatically for a counterexample, because
each negation is a checked class): read them in the leaf's Lean statement
(`python3 tools/desk.py status <D-noH1 id>`) and in `notes/open_core.md`. It may also
split by whether G has an integral-H1 involution (D-cyc) or not (D-noH1). Almost every
graph lies in D2, so D2 is close to the whole conjecture; the leverage must come from these
hypotheses and from deck invariants.

## Available (refereed sketches unless marked)

- r35 Theorem 10: for n ≥ 8, under the diameter clauses, the multiset of
  (adjacency, deg t, deg t', codegree) over vertex pairs is a deck invariant.
- r35 Claim 7, r37 Theorem R, r38: the repeated-card part reduces to the marked-deck
  statement, which holds on paper in wide cases (O3a, MK1/MK2, S11, S12).
- r40/r41 (compiled): in the H1 case the involution is unique, automorphisms are orbitwise,
  and the exact blocker is a card map preserving τ-orbits (`CardOrbitwiseOn`).
- Checked on main: Kelly's lemma, hom counts, degree sequence, all the leaf's sibling
  classes. Literature: Bollobás 1990 (almost every graph reconstructible from 3 cards),
  Tutte (characteristic polynomial reconstructible), Müller/Lovász (edge case).

## Closed routes (do not reopen)

Small-n enumeration; certificates forcing A_H = A_G after alignment; vertexwise ties beyond
walks, degrees and closed walks; bookkeeping splits; the chirality statement as a
shortcut; descent needing a second graph of smaller depth; "contradiction among the
clauses" alone (round 41/42: never easier than D2).

## Sanity tests

Name the step that uses symmetric 0/1 adjacency. Say where the argument fails for
Stockmeyer's tournaments and Kocay's 3-uniform hypergraphs (which have analogues of the
diameter-2 condition), and why it is not a proof of "almost every graph" only.

## Deliverable

`r43_attack/<line>/notebook.md`: what you read (exact citations, full text or not),
definitions, numbered claims with full proofs, the outcome (a proof under stated
hypotheses, an explicit obstruction, or the precise stopping point with the missing
statement), and the continuation.
