# Round 37 brief: repeated non-twin pairs without a degree gap (R1)

Paper research round, chosen by the user on 2026-12-23 after round 36. The Lean-first
rule is suspended for this round, as in rounds 35b and 36. Paper mathematics is the work,
and every argument stays a sketch until formalised and gated. No graph enumeration or
sampling; explicit hand-built graphs are welcome.

## The case

G is in the frozen leaf (read its Lean statement: `python3 tools/desk.py status <leaf>`).
In particular G and its complement are connected with diameter 2, and the leaf negates
the pure degree class, two-card, pointed-pair, switch, triple-window, phantom and mate
properties, walk-degree corank one, and walk-rigid apex.

x != y with G - x isomorphic to G - y, not twins, deg x = deg y = d.

**R1:** some w outside {x, y} has degree d - 1, d or d + 1. So the degree does not
locate x and y inside the cards, and the round-35 normal form (Claim 7 of
`r35_research/double_coset/notebook.md`) is not available. Goal: any H with the same deck
as G is isomorphic to G, or a precise statement of what is missing.

## Available tools (refereed sketches unless marked)

- **Round 35 Theorem 10** (`r35_research/open_pair_orbits/`, refereed correct): for
  n >= 8, under exactly the leaf's two diameter-2 clauses, the multiset of
  (adjacency, deg t, deg t', codegree) over vertex pairs is a deck invariant.
- **Lemma T** (same notebook): for n >= 8, a twin-free G keeps a non-twin repeated F-pair in
  every hypomorph. Whether the leaf forces twin-freeness is undecided.
- **Extension form** (Claim 4 there): F + N' is isomorphic to G iff N' is Aut(F)-equivalent to
  the set coming from a vertex z with G - z isomorphic to F.
- **Descent** (Claim 1b, `r35_research/double_coset/notebook.md` section 2.9): the pair is
  hole-swapping iff theta^-1(x) and y are equal or similar in G - x; otherwise G - x contains
  the pseudo-similar pair (theta^-1(x), y), and iterating along Kocay's open orbit reaches a
  hole-swapping pair after at most l - 1 deletions. This concerns G only.
- **Kocay 1984b** (read in full in round 35): one open orbit; off it, card maps are
  automorphisms of the induced subgraph.
- Checked on main: Kelly's lemma and hom counts, degree sequence, edge count, and the
  leaf's ancestors. A round-28 compiled fact: the leaf's negated pointed-pair clause forces,
  at every vertex u, a neighbour of degree j + 1 and a non-neighbour of degree j for each
  relevant j (`notes/rounds/28.md`, h1-consistency pass).

## Closed routes (do not reopen)

Deriving one card map with prescribed images from separate maps (rounds 30-33); any
certificate forcing A_H = A_G after alignment; vertexwise ties beyond walks, degrees and
closed walks; integral-H1 involutions; bookkeeping splits; the chirality statement of
round 36 (it does not bear on this leaf); small-n enumeration.

## Sanity tests

Name the step that uses symmetric 0/1 adjacency. Check where Stockmeyer's tournaments
(their pairs change the deleted vertex's out-degree) and Kocay's 3-uniform hypergraphs
escape.

## Deliverable

`notes/sketches/<leaf>/r37_nogap/<line>/notebook.md`: what you read (exact citations, full
text or not), definitions, numbered claims with full proofs, the outcome (a proof under
stated hypotheses, an explicit obstruction, or the precise stopping point with the missing
statement), and the continuation.
