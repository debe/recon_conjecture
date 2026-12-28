# Coloured, rooted and marked reconstruction (literature check, 2026-12-28)

Nothing here is checked. Tags: **[read]** = the cited passage read in the primary source;
**[abs]** = abstract or index record only; **[sec]** = seen only in another paper; **[local]** =
local `lake env lean` compile, not a gate verdict; **[derived]** = my argument, unreviewed.
[abs] and [sec] items are **UNVERIFIED**. Already recorded elsewhere and not repeated: round 36
(`r36_chirality/construction/notebook.md` Claims 1, 5, 6, 9), round 38 marked decks, r45-47
pseudo-similar pairs, r79 `traces.md` section 4.

Notation: RC = reconstruction conjecture, orders >= 3. ColRC(n) = the r79 statement for vertex
colourings: one colour-preserving bijection, colour-preserving card isomorphisms.

## 0. Verdict

| Question | Answer |
|---|---|
| Is `forall n >= 3, ColRC n` stronger than RC? | **No, equivalent.** R. Taylor 1987 [abs]; re-derived and compiled here [local], section 2 |
| Does Weinstein 1975 say so? | **No.** His equivalence is between classes that still carry colours (section 1) |
| Change of order | Not order by order. ColRC(n) uses RC at orders n, ..., n + pads |
| Edge colours | Not covered by Taylor's abstract or by the padding. Equivalence with RC: not found |
| Counterexample to ColRC, orders 3 to 9 | None: Dowd 2016, computer search [read, computation not rerun] |
| Unordered vertex partition, orders 3 to 9 | None: Dowd 2016, same search |
| Published induction on n through colours | Yes: Weinstein's "rr" method. r79 `pointStep` is his Lemma 5 with one vertex |

## 1. Weinstein 1975 [read, all 8 pages]

J. M. Weinstein, *Reconstructing colored graphs*, Pacific J. Math. 57 (1975) 307-314,
doi 10.2140/pjm.1975.57.307. (The "p33" in the URL is an index, not a page number.)

**Setting.** Colours on nodes and edges. G is reconstructible if G is isomorphic to every H on the
same nodes with H - x isomorphic to G - x for each x. He does not require the bijection to preserve
colours. For n >= 2 it does so automatically: the deck gives the colour multiset, hence the colour
of each deleted vertex [derived]. So this is the r79 definition, plus edge colours.

**The equivalence sentence (p. 308), stated as an observation without proof:**
> "The reconstruction problem for arbitrary graphs of given order n is readily seen to be
> equivalent to the same problem for just the uncolored graphs of order n, or for just the simple
> graphs of order n (where 'simple' means 'without loops or multiple edges')."

"Arbitrary" = coloured, with loops, multiple edges and directed edges. The order is unchanged.
**It does not reach the conjecture.** The "uncoloured" class keeps loops and multiple edges (node
colours are coded as multiple loops). The "simple" class keeps node and edge colours. Uncoloured
*and* simple is not claimed. r36 and r79 were right not to rely on it.

**Results** (graph = finite, simple, undirected, node- and edge-coloured; rr = every refinement
of the colouring is reconstructible; G/X = subgraph induced on X; a colour class may be the union
of several colours):

- **Lemma 1.** Every G of order >= 3 has a node-monochrome edge-refinement H such that if H is
  reconstructible then so is G, except possibly when G is connected and bipartite.
- **Prop 2.** All graphs of orders 3, 4, 5 are reconstructible ("brute force", no details).
- **Lemma 3, Cor 4.** Kelly's lemma, and degrees of a deleted vertex and its neighbours, for coloured
  graphs. Disconnected graphs, trees, and graphs with a cut node and no end node are
  reconstructible at order >= 3 (stated, "extend readily").
- **Lemma 5.** If X is a node colour class with G/X rigid, then G - X has a refinement H such that
  H reconstructible implies G reconstructible (even over the cards at V - X only). Corollary: G - X
  rr implies G rr.
- **Prop 6.** Order >= 4, G - z a tree, deg z > deg x + 1 for all x != z: G is rr.
- **Thm 7.** A block G with G - z a tree with h end nodes is reconstructible, if h <= 3 and G is
  monochrome, or h > 3 and every node of degree >= 3 has all its edges in one colour.
- **Thm 8.** G complete, G/X with at most two automorphisms: as Lemma 5.
- **Thm 9.** G complete, |X| <= 3: G - X has a refinement H with H reconstructible implies G
  reconstructible. An order-6 example with |X| = 3 shows the cards at X are needed.
- **Thm 10.** Partition the nodes into colour classes, one of size 3, 4 or 5, each other class of
  size 3 or with at most two automorphisms: G is rr. (Abstract: reconstructible if each colour is on
  at most three nodes.)

**Proof idea of 5, 8, 9.** Colour u in G - X by the type of G/(X + u), and the edge uv by the type
of G/(X + u + v). An isomorphism of the refined G - X extends over X. "G complete" costs nothing,
since non-edges become one more edge colour.
**Lean:** Lemma 5 easy to medium (one-vertex case compiled in r79); Thm 8 medium; Thm 9 medium to
hard (the case |X| = 3 with three colours); Prop 2 is a finite check over unboundedly many colours.

## 2. RC and ColRC are equivalent

**Literature.** R. Taylor, *Note on the reconstruction of vertex colored graphs*, J. Graph Theory 11
(1987) 39-42, doi 10.1002/jgt.3190110107. Abstract, complete [abs]:
> "We show that if the Reconstruction Conjecture is true for uncolored (vertex-monochromatic)
> simple graphs, then it is also true for vertex-colored simple graphs."

Paywalled; proof and orders not seen. Second source: Dowd 2014, p. 310 [read], cites it as "if all
graphs are reconstructible then all graphs are V-reconstructible". Taylor's thesis abstract
(Bull. Austral. Math. Soc. 36 (1987) 527-528) [read]: "the equivalence of the problems of
reconstructing graphs, with the problems of reconstructing certain classes of coloured graphs."
I did not see any mention of directed graphs, tournaments or hypergraphs in these abstracts.

**Independent proof** (found before I located Taylor; [local]).
`lean/Recon/Scratch/r80_librarian/colrc_of_rc.lean` (gitignored) compiles with axioms `propext`,
`Classical.choice`, `Quot.sound`:

    theorem rc_iff_colRC : ReconstructionConjecture <-> forall n, 3 <= n -> ColRC n

Its `ColHypo`, `ColIso`, `ColRC` are copied from r79 `ColRC.lean`.

1. For pad counts a = (a_i), let G^a be G with a_i independent new vertices joined to exactly the
   colour class i. Forget all colours.
2. Claim: G^a and H^a are isomorphic for every a, by induction on the total number of pads.
   Deleting an old vertex x: the coloured card isomorphism extends by the identity on the pads.
   Deleting a pad of class i: the cards are G^(a - e_i) and H^(a - e_i), isomorphic by induction.
   So G^a and H^a are hypomorphic, and RC applies. (With no pads this is plain RC.)
3. Take a_i = 2n(i + 1), i = 0, ..., k - 1. A vertex of colour i has degree in
   [2n(i+1), 2n(i+1) + n]; a pad has degree <= n. The isomorphism therefore preserves the
   colours of old vertices and restricts to a coloured isomorphism of G and H.

- **This closes r79's gap** ("the padding needs the conclusion to match the cards at pad
  vertices"): induct on the number of pads. Round 36 already used this induction for its
  two-class chirality case (`achiral_of_levels`).
- **Order cost.** Crude: RC at orders n to n + nk(k+1) for k colours. Not optimised.
- **Consequences** [derived]:
  - `forall n >= 3, ColRC n` can fail only if RC fails, so the r79 kill test cannot come from
    colours alone. Given `ColRC 3`, `forall n >= 4, CoreStep n` is also equivalent to RC.
  - RC below n does **not** give ColRC below n. A minimal RC counterexample carries only RC below
    n; to use the coloured hypothesis, the induction must run on ColRC itself.
  - r79's stage C(n) (one graph, two colourings, equal coloured decks) follows from RC at larger
    orders. It is not an extra conjecture.
- **What breaks elsewhere: nothing.** The padding works for digraphs too (for tournaments it leaves
  the class). So the equivalence is structure-blind and gives no leverage on RC by itself.
- **Edge colours.** Pads name vertex sets, not pairs. I have no reduction and found none.
  Dowd 2014 announced that reconstruction is false for edge-coloured graphs (an order-5
  example). **Dowd 2016 withdraws this**: the 2014 sections 6 and 7 "contain many errors" from
  confusing two notions, and K_3, K_4, K_5 are reconstructible under every edge colouring
  (Thms 9-11). That agrees with Weinstein's Prop 2. Do not cite the 2014 abstract.

## 3. Induction on n with coloured hypotheses

- **Weinstein's rr method is this idea.** "The use of rr allows induction on the order" (p. 309). It
  removes a colour class X and asks for all refinements of G - X. r79's `pointStep` is Lemma 5 with
  |X| = 1. Attribute it to him.
- **What it adds to `CoreStep`** [derived from Lemma 5, Thms 8, 9; each needs |V - X| >= 3]:
  - *Vertex colours suffice when G/X is rigid.* So in the core one may assume that no union of
    colour classes induces a rigid coloured graph, not just that no class is a singleton.
  - *With edge colours in the hypothesis* one may also assume |X| >= 4 and at least three
    automorphisms of G/X. That costs the equivalence of section 2, since edge-coloured
    reconstruction is not known to follow from RC.
- **Where it stops.** The method needs a named small or near-rigid set. In the monochrome case the
  only class is V, so it says nothing. This is the r79 stop at the core. Follow-up: B. Manvel and
  J. M. Weinstein, *Nearly acyclic graphs are reconstructible*, J. Graph Theory 2 (1978) 25-39,
  doi 10.1002/jgt.3190020105 [abs: record only].
- **No published proof of RC by such an induction found**, and no paper proving that one is
  impossible. Search was by web and by the 13 works OpenAlex lists as citing Weinstein, not
  MathSciNet.
- **Obstruction that applies** [derived]: the inductive step for a rigid class is also valid for
  digraphs and tournaments, where the conclusion fails. So the graph-specific input must sit in
  the step with no such class. (Same as r79's filter 1.)
- **Reductions with a different target:** Yang 1988 (2-connected graphs), and the digraph version
  for degree-associated decks (Ramachandran-Monikandan) [sec].
- **Claimed proofs, do not use:** M. Sghiar arXiv:1506.08963 (math.GM) claims Ulam's conjecture
  [first pages only]; M. Dowd 2013 (IJPAM 87, 513-528) claims every graph whose trunk is not a single
  block is reconstructible [sec, unassessed].

## 4. Rooted decks {(G - w, z) : w != z}

**No paper states the general problem as a conjecture, as far as I found.** The status follows from
sections 1 and 2 [derived]:

- **Rooted order n = two-coloured order n - 1, exactly.** (G, z) corresponds to G - z coloured by
  adjacency to z, and the rooted card at w corresponds to the coloured card at w. This is also
  reconstruction of graphs with loops allowed. (Weinstein Lemma 5 with X = {z}.)
- **RC implies rooted reconstruction for n >= 4**, by section 2. It fails at n = 3: a root plus an
  edge, against three isolated vertices, one of them the root (coloured order 2).
- **The card at z is not needed**, matching "reconstructible over V - X" in Lemma 5.
- **Converse:** "rooted reconstruction at all orders implies RC" also holds. A plain G is G + z with
  z isolated (one colour).
- So, over all orders, rooted reconstruction is equivalent to RC. Rooted uniqueness is a
  *consequence* of RC; it does not supply the root when only the plain deck is given.

**Published neighbours:**
- Goncalves-Thatte, *A refinement of Kelly's lemma for graph reconstruction for counting rooted
  subgraphs*, arXiv:2312.17022 (2023) [read pp. 1-4]. From the *plain* deck, the number of copies
  of F rooted at the deleted vertex is not determined in general; pseudo-similar vertices are the
  counterexample. The multiset of balls of radius k around all vertices is reconstructible when
  the radius of G exceeds k. This is the known obstruction to getting rooted data from a plain deck.
- Kostochka, Nahvi, West, Zirlin, *3-reconstructibility of rooted trees*, Pure Appl. Math. Q. 18
  (2022) 2479-2509, doi 10.4310/pamq.2022.v18.n6.a7 [abs]. Rooted trees from rooted subtrees with l
  vertices deleted, l <= 3.
- Hartman et al., arXiv:2508.19189 [partly read]: rooted "graphlet" counts at every vertex as data
  richer than the deck. Not a rooted deck in the sense above.
- **N-reconstructibility** (Ramachandran 1981) [sec: arXiv:2305.14401]: a digraph from its cards
  with the degree triple of the deleted vertex. For graphs of order >= 3 it adds nothing. It is
  open for digraphs. It is not about roots.
- **Vertex switching** (Stanley 1985; status as given in arXiv:2611.13901) [sec]: a different deck
  (switch at v, do not delete). Known for n not divisible by 4; open for n >= 5 in general.
- **Labelled partial data:** Thatte, *Combinatorics of pedigrees*, arXiv:math/0609264 [read pp. 1-3]:
  for every n > 3 there are pedigrees with n *labelled* extant vertices that are not determined by
  their sub-pedigrees on n - 1 of them. A sub-pedigree also drops ancestors, so this is not
  vertex deletion. It shows only that labels alone do not guarantee uniqueness.

## 5. Unordered marks

- **Dowd 2016** (M. Dowd, *A variant of reconstructibility of colored graphs*, IJPAM 108 (2016)
  477-482, doi 10.12732/ijpam.v108i2.20) [read]. A V-bar-graph is a graph with an unordered
  partition of the vertices; each card isomorphism may permute the colour names.
  - Thm 7: every V-bar-graph on 3 to 9 vertices is reconstructible. Thm 8: the same for ordinary
    vertex colourings. Both by computer (Nauty); code and data not seen; single author, low-tier
    journal.
  - Edge analogue: false at n = 3 (all three edge partitions of K_3 have the same deck).
  - He notes that the proof for disconnected graphs does not carry over readily to V-bar-graphs.
- **No counterexample found** for a marked pair or for colours up to an involution at order >= 3.
  At order 2 it fails: {same part} and {different parts} have equal decks (also round 38).
- **RC implies the unordered version?** Not found, and the padding does not give it: with unequal pad
  counts, different cards may need different swaps. Partial answers [derived]:
  - For a two-part partition with sizes differing by at least 2, part sizes fix the swap on every
    card, so the pair is an ordinary coloured pair and section 2 applies. Open for sizes
    a, a and a, a + 1.
  - Unordered marks are a special case of node-and-edge colouring: colour pairs "same / swapped" and
    collapse the swapped names. So Weinstein's Prop 2 covers orders 3 to 5, and his Thms 8 and 9 apply.
- **Different deck, do not confuse:** Cavaleri-Donno-Spessato arXiv:2611.13901 (2026) [read section 4]
  treats graphs with an unordered bipartition, but a card *moves* one vertex to the other part
  instead of deleting it.

## 6. Tournaments, digraphs, hypergraphs

- **Plain list, n >= 3** (McKay arXiv:2102.01942 [read]): tournaments: 1 pair at n = 3, 1 at 4,
  1 at 5, 4 at 6, none at 7, 2 at 8; from 9 on only Stockmeyer's families. Digraph search complete
  to 8, and on 9 without 2-cycles; tournaments to 13. No coloured structures are mentioned.
- **Vertex-coloured counterexamples on a single tournament: yes.** Stockmeyer's T_n (order 2^n),
  coloured (odd, even) and (even, odd): all coloured cards match, no colour-exchanging automorphism.
  Round 36, Claim 5 [paper proof there; script for n <= 4]. The underlying tournaments are *equal*,
  so this differs from every plain counterexample. Adding a vertex joined according to colour gives
  Stockmeyer's plain pairs of order 2^n + 1. This is the rooted correspondence of section 4 run on
  tournaments. A published statement in coloured form: not found.
- **Edge-weighted digraphs: yes.** Stockmeyer, *A census of non-reconstructable digraphs II*,
  arXiv:2110.06158 [read the statements and section 5], Thm 1 and the remark after it: for each
  p = 2^n >= 4 the weighted digraphs M_p, M*_p are hypomorphic and not isomorphic. Plain digraphs
  arise by replacing weights with 0 or 1; some replacements give *isomorphic* digraphs. So the
  weighted pair does not reduce to one plain pair.
- **Digraph analogue of section 2** [derived]: the padding works, so vertex-coloured digraph
  counterexamples exist at some order only if plain digraph ones do. A coloured example may sit
  at a smaller order than the plain one it produces.
- **Hypergraphs.** Kocay, JCTB 42 (1987) 46-63 [sec], plain 3-uniform pairs. Round 36 tested their
  natural two-class colourings and found no coloured analogue. K. Hashiguchi, *The double
  reconstruction conjecture about finite colored hypergraphs*, JCTB 54 (1992) 64-76,
  doi 10.1016/0095-8956(92)90066-7 [record only; statement not seen]: the one unread title that
  bears directly on coloured hypergraphs. A LATIN 1992 companion covers coloured digraphs.

## 7. For the r79 frame

1. The coloured statement is safe: equivalent to RC, not stronger. Cite Taylor 1987 and Weinstein 1975.
2. It is not a gain in strength either. The content is all in the core step.
3. The rigid-class form of `pointStep` (Weinstein Lemma 5) is a small true strengthening. It shrinks
   the core only for non-monochrome colourings, so it has no consumer on the plain leaves.
4. Keep edge colours and unordered marks out of the inductive statement unless a proof that RC implies
   them is supplied. That implication is open here.

**Unread and worth getting:** Taylor 1987 (4 pages; his orders and any extension), Hashiguchi 1992,
Manvel-Weinstein 1978, Bondy-Hemminger 1977 section on coloured graphs.
