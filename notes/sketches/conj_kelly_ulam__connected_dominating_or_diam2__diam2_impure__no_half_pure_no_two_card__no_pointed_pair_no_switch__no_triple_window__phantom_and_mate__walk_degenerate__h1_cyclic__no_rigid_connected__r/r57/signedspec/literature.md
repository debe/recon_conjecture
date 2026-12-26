# r57 signedspec: literature pass (one focused pass; sketch-level notes, not results)

Question: signed graphs / symmetric matrices `B`, `B^Q = eps∘B` (entrywise sign change) with
`(B^Q)^k_ii = B^k_ii` for every `k` and `i`, but not switching equivalent (`B^Q != S B S`,
`S` a diagonal ±1 matrix).  Is the pair known, is `G -> G^Q` a named switching, and is anything
known about such pairs being hypomorphic?

Status flags: READ = abstract or text read in this pass; SUMMARY = search-result summary only;
UNVERIFIED = recalled or secondary, primary source not opened.

## 1. The separation side is classical: principal minors on chordless cycles

- G. M. Engel, H. Schneider, "Matrices diagonally similar to a symmetric matrix", Linear Algebra
  Appl. 29 (1980) 131-138.  READ (abstract, PDF).  For `B` symmetric and `A` completely reducible:
  `A` is diagonally similar to `B` iff the principal minors of `A` on the 1- and 2-circuits of the
  graph of `B` and on the chordless circuits of the graph of `A` equal those of `B`.
  Consequence used here (paper level): `Q` is a cut of `M` iff `det B^Q[gamma] = det B[gamma]` on
  every chordless cycle `gamma` of `M`; a shortest `Q`-odd cycle is chordless.  So the invariant
  that separates is an `l`-point quantity on a named cycle, with `l` the twist girth.  Walk
  diagonals are 1-point quantities.  The gap between the two is the whole problem (transport).
- Extensions: Hartfiel, Loewy (1984); Loewy (1986), principal minors and diagonal similarity.
  UNVERIFIED (secondary).  "The fiber of the principal minor map", arXiv:2309.00806: for symmetric
  matrices the fibre is the ±1 diagonal-equivalence orbit.  SUMMARY.

## 2. Walk-blind but not switching equivalent: known phenomenon, no reconstruction theorem

- F. Belardo, M. Brunetti, M. Cavaleri, A. Donno, "Constructing cospectral signed graphs", Linear
  Multilinear Algebra 69 (2021) 2717-2732, arXiv:1908.02220.  READ (abstract).  Godsil-McKay-type
  switching adapted to signed graphs yields cospectral, switching non-isomorphic signed graphs.
  The abstract does not say the pairs share the underlying graph, and says nothing on diagonals of
  powers at each vertex (cospectral = traces only).  Our condition is vertexwise, hence stronger.
- F. Belardo, S. Cioaba, J. Koolen, J. Wang, "Open problems in the spectral theory of signed
  graphs", Art Discrete Appl. Math. 1 (2018), arXiv:1907.04349.  SUMMARY.  Switching isomorphic
  signed graphs are cospectral; the converse fails; determination by spectrum is listed as open.
  Exact wording UNVERIFIED.
- C. Godsil, J. Smith, "Strongly cospectral vertices", Australas. J. Combin. 88 (2024),
  arXiv:1709.07975.  SUMMARY.  Cospectral vertices (`(A^k)_aa = (A^k)_bb` for all `k`), strongly
  cospectral vertices; similar and pseudo-similar vertices are cospectral.  Our tie is cospectrality
  of the SAME vertex in two signatures, i.e. `phi(B \ i) = phi(B^Q \ i)` for every `i` (equal
  vertex-deleted characteristic polynomials), a "signed polynomial deck" statement.
- C. Morfonios, M. Pyzh, M. Röntgen, P. Schmelcher, "Cospectrality preserving graph modifications
  and eigenvector properties via walk equivalence of vertices", Linear Algebra Appl. 624 (2021),
  arXiv:2007.07609.  SUMMARY.  Walk multiplets / walk equivalence; modifications that keep vertex
  cospectrality.  Not about signatures.
- C. Godsil, B. McKay, "Constructing cospectral graphs", Aequationes Math. 25 (1982).  UNVERIFIED
  (standard reference for GM switching).  Round 54 observed that one gadget swap of the necklace
  is a 4-vertex GM block; the twist `G -> G^Q` in general is NOT a GM or WQH switching: it is a
  re-signing of the signed graph whose (decorated) double cover is `G`.  Seidel switching is the
  case of a cut (`Q = delta(S)`), which is exactly the trivial case here.
- Hadamard signatures: `B^2 = 4I` for the 4x4 Hadamard signature of `K_{4,4}` makes every power a
  multiple of `I` or `B`; exchanging two rows gives the walk-blind non-switching pair.  This is the
  project's own t4 section 6.4 example; compiled here as `hadamard_blind`.  A literature name for
  "entrywise sign-tied powers" was not found.

## 3. Hypomorphy of such pairs

- Negative search result: no source found that links GM / WQH / signed cospectral switching to
  vertex-deck hypomorphy, or that states when walk-equivalent or cospectral-switching pairs are
  hypomorphic.  (Searches: signed graph + reconstruction, cospectral + hypomorphic, switching +
  deck.)  Absence of a hit is not a proof of absence.
- Adjacent, different decks, contents UNVERIFIED: "Switching reconstruction of signed graphs:
  net-degree and balance", arXiv:2611.13901 (vertex-switching deck); Silva, UFMG thesis (2024)
  (sign-switching deck); Duncan, Hoffman, Solazzo, arXiv:0810.3189.  None concerns the
  vertex-deleted deck of the double cover.
- Tutte (1979), "All the king's horses": characteristic polynomial reconstructible; Hagos (2000),
  "The characteristic polynomial of a graph is reconstructible from the characteristic polynomials
  of its vertex-deleted subgraphs and their complements", Electron. J. Combin. 7 R12.  UNVERIFIED
  primary; the project's checked `hagos_induction` is the form actually used (round 56).

## 4. Deck data beyond closed walks: colour refinement of the cards

- V. Arvind, J. Köbler, O. Verbitsky, "On the expressibility of the reconstructional color
  refinement", arXiv:2406.09351 (2024).  READ (abstract).  Works with the deck up to
  colour-refinement equivalence, `D-CR(G)`; shows connectedness is recognizable from it.  This is
  the quantity B of the handoff (cards up to fractional isomorphism), taken at each vertex.
- M. Ramana, E. Scheinerman, D. Ullman, "Fractional isomorphism of graphs", Discrete Math. 132
  (1994) 247-265; G. Tinhofer (1986, 1991): colour-refinement indistinguishable iff a doubly
  stochastic intertwiner exists iff common equitable partition.  UNVERIFIED primary (cited through
  Arvind-Köbler-Verbitsky).  Used only to read the script output; the compiled Lean uses the
  matrix condition directly and needs none of these equivalences.
- Z. Dvořák, "On recognizing graphs by numbers of homomorphisms", J. Graph Theory 64 (2010);
  H. Dell, M. Grohe, G. Rattan, "Lovász meets Weisfeiler and Leman", ICALP 2018: fractional
  isomorphism iff equal homomorphism counts from all trees; equal counts from paths iff equal walk
  counts; equal counts from cycles iff cospectral.  UNVERIFIED primary.  Places the handoff's
  hierarchy: paths (walks) < caterpillars (degree-coloured walks) < trees; cycles (the round-56
  closed-walk data) are outside the tree hierarchy.

## 5. Answer to the three literature questions

1. Pairs with equal walk diagonals that are not switching equivalent are known to exist in the
   cospectral-signed-graph literature only in the weaker (trace) sense; the vertexwise form is the
   project's own Hadamard example.  The exact separator (chordless-cycle minors) is classical.
2. `G -> G^Q` is not a known cospectral switching; it is re-signing in a double cover.
3. No theorem on hypomorphy of such pairs was found.
