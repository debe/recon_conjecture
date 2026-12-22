# Round 35b research brief: the repeated-card extension problem

This is a research round, not a formalisation round. The user has suspended the
Lean-first rule for this round only. Paper mathematics is the work. Lean is optional,
for a step you want checked. Every argument stays a sketch until it is formalised and
gated. Write precisely, prove every step, and mark guesses and unread sources.

## The problem

G is a finite simple graph on n >= 3 vertices, and x != y are vertices with
G - x isomorphic to G - y that are not twins (some w is adjacent to exactly one of them).
Let H be any graph with the same deck as G.

**Extension form.** Put F = G - x, so G = F + x, where x is joined to a set N of
vertices of F. H also has a card isomorphic to F, so after relabelling H = F + x' with
neighbourhood N', and |N'| = |N|, since the degree is known from the deck. Card
multiplicities are deck invariants, so H also has a second vertex whose card is
isomorphic to F.

Aut(F) acts on the subsets of V(F). If some element of Aut(F) maps N to N', then
G and H are isomorphic. The converse fails, because an isomorphism may send x
elsewhere. The question is whether equality of decks forces F + N and F + N' to be
isomorphic.

**Self-similarity.** y is a vertex of F, and (F - y) + (a vertex joined to N - y) is
isomorphic to F. The same holds in H for its second F-card. This is the extra structure
that the repeated card supplies.

**Double-coset special case (round 35, i4; the orbit-3 case compiles locally).** Put
J = G - {x, y}. Suppose the card maps exchange the two holes. Let S be the stabiliser
in Aut(J) of the trace C = N(y) - x. Then G and H correspond to double cosets S a S and
S b S in Aut(J), and G is isomorphic to H when b lies in S a S or in S a^-1 S. The
missing step is a reason from the deck why b must lie there.

You may use the hypotheses of the frozen leaf when they help: connected, complement
connected, diameter 2 for both, and the impurity and rigidity negations in its statement
(`python3 tools/desk.py status <leaf>`). A mechanism that works for every graph with a
repeated non-twin card is better.

## Known facts (round 35, compiled locally, not checked)

- **Reversal lemma.** Fill a card map G - x -> G - y to a permutation p with p x = y. On
  the p-cycle of x, adjacency depends only on the index difference, and symmetry of
  adjacency makes the reversal of that cycle an automorphism of the cycle part. If p
  fixes everything else, the reversal is an automorphism of G exchanging x and y. This
  is exactly where Stockmeyer's tournaments escape: for them the reversal reverses arcs.
- **Screen.** On C4 with two pendant vertices, the two repeated cards and the degree
  data do not decide isomorphism. A mechanism must use the other cards.
- **Reversal and K.** None of the round-35 lemmas mentions H. The gap is to tie a
  structure of G to H with anything weaker than G isomorphic to H.

## Closed routes (do not reopen)

- Deriving one card map with prescribed images from separate card maps (rounds 30-33).
- Any certificate that forces A_H = A_G after alignment: it cannot hold for a non-twin
  repeated pair, because swapping x and y gives a different aligned graph.
- Vertexwise ties beyond walks, degrees and closed walks; anything assuming an integral-H1
  involution; bookkeeping splits; small-n enumeration or sampling of graphs.

## Sanity test (required)

The same extension form holds for tournaments, with N an out-neighbourhood, and fails
there (Stockmeyer 1977). Every argument must name the step that uses symmetric 0/1
adjacency. An argument that would also work for tournaments, 3-uniform hypergraphs
(Kocay) or infinite graphs is wrong.

Correction from the source digest (`notes/literature/r35_repeated_card_sources.md`, its
own reading of Stockmeyer's Census II): in Stockmeyer's pairs the deleted vertex's
out-degree differs by exactly one (N' = N with one antipodal vertex toggled). So any
argument that uses "|N'| = |N| from the deck" already escapes the tournament examples
at that step. It must then also say where it fails for Kocay's 3-uniform hypergraphs,
where the degree is visible from the deck.

## Sources to read (actually open them; record what you read and where)

- Kocay, *Some new methods in reconstruction theory* (1982) and *Hypomorphisms, orbits,
  and reconstruction* (JCTB 44, 1988).
- Godsil and Kocay, *Constructing graphs with pairs of pseudosimilar vertices* (JCTB 32,
  1982). Lauri, *Pseudosimilarity in graphs: a survey* (Ars Combin. 46, 1997).
- Lauri and Scapellato, *Topics in Graph Automorphisms and Reconstruction*, chapters on
  pseudosimilarity and reconstruction.
- Stockmeyer, *The falsity of the reconstruction conjecture for tournaments* (JGT 1, 1977).
- Alon, Caro, Krasikov and Roditty, *Combinatorial reconstruction problems* (JCTB 47,
  1989); Mnukhin on orbit algebras; Cameron on orbit algebras.
- Bondy, *A graph reconstructor's manual* (1991), sections on extensions and degree-
  associated cards; Barrus and West on degree-associated reconstruction.
- Repository notes: `notes/literature/{card_maps_beyond_counts,groups_and_harmonic,
  fields_menu}.md`, the round-35 ideas in `deep/ideas/r35/`, and the triage there.

## Deliverable per line

A file `notes/sketches/<leaf>/r35_research/<line>/notebook.md` containing:

1. What you read, with exact citations, and which statements you used.
2. The argument: definitions, numbered claims, a full proof of each claim, and where
   symmetric adjacency and the deck enter.
3. The outcome, in one of three forms: a theorem proved on paper (state its exact
   hypotheses and how much of the problem it covers); a genuine obstruction (an explicit
   structure, built by hand, showing why the method cannot work); or the precise point
   where the argument stops, with the missing statement.
4. Two or three sentences on the most promising continuation.

An honest "it stops here" is a good outcome. Do not claim more than you proved.
