# Round 96, angle ORDERS: forward-degree words as an invariant of the graphical zonotope

Nothing here is checked. Tags: [local] = local Lean compile (exit 0, no output, no placeholder, axioms propext,
Classical.choice, Quot.sound); [paper] = argument written here, not refereed; [script] = run used as a refuter
only; [cited] = rests on a published theorem whose abstract was read, text not opened; UNVERIFIED = from memory.
Not independently reviewed. FDS (`FwdDegRC`, round 95) stays open: no pair found, no separating mechanism found.

Draft: `lean/Recon/Scratch/r96_orders/Orders.lean` (imports `Mathlib`, `Recon.Basic` only).
Compile: `cd lean && lake env lean Recon/Scratch/r96_orders/Orders.lean` (no output).
Scripts, same directory (gitignored): `ker6.py`, `lin6.py`, `zono.py`, `zrank.py`, `census7.py`,
`census_trees.py`, `enc.py`, `battery.py`, `trees.py`, `run_trees.sh`; exact evaluator `fds` = r95 `fds.c`.

## 1. What compiles [local]

| Name | Statement |
|---|---|
| `sufEdges_step` | `sufEdges G τ i = fwd G τ i + sufEdges G τ (i+1)`; `sufEdges G τ k` = edges inside `{τ j : k ≤ j}` |
| `fwdEq_iff_chainEq` | `FwdEq G H ↔ ChainEq G H` (same map of orderings; `ChainEq` = equal edge-count profiles along maximal chains) |
| `fwdEq_compl` | `FwdEq G H → FwdEq Gᶜ Hᶜ` |
| `fwdEq_degree_count` | `FwdEq G H →` for every d, equally many vertices of degree d |

Statement only (definitions elaborate, no theorem): `InZono`, `ZonoEq`, `ZonoBridge` (section 2). `fwd`, `FwdEq`
are copied from `Scratch/r95_equiv/FwdDeg.lean`. All four theorems are bookkeeping: they hold for any binary
relation in place of adjacency (tournaments) and the chain form for any set function (hypergraphs).

## 2. Dictionary: W(G) is Derksen's G-invariant of the graphical zonotope

Let ρ(S) = e(G) − e(G − S) (edges meeting S). ρ is a polymatroid rank function; its base polytope is the
graphical zonotope Z_G = Σ_{ij∈E} [e_i, e_j]. For an ordering τ the greedy vertex of Z_G has coordinate
ρ(τ(1..i)) − ρ(τ(1..i−1)) = f_i(τ) at τ(i). So W(G) is the multiset of rank-jump sequences over maximal
chains: Derksen's invariant 𝒢(ρ) (Derksen, arXiv:0801.4393, definition UNVERIFIED; chain form [local]).

Equivalent forms of "W(G) = W(H)" (all restatements: invertible linear changes of coordinates):
1. Chain profiles: equal multisets of (e(S_1), …, e(S_n)) over maximal chains of vertex sets [local].
2. Min kernel: P_G(x) = Σ_σ Π_{ij∈E} x_{min(σi,σj)}, the count of G in the weighted complete graph with
   weights x_{min(a,b)}; additively, the distribution over σ of Σ_{ij∈E} max(u_σi, u_σj) for every u [paper].
3. Folded zonotope (`ZonoEq`): for every real vector d, the number of placements of its entries on V with
   d(S) ≥ e(G[S]) for all S and d(V) = e(G) is the same for G and H; i.e. Σ_σ 1_{σZ_G} = Σ_σ 1_{σZ_H}.
   Integer points of tZ_G are the score vectors of orientations of the t-fold multigraph (Hakimi, UNVERIFIED;
   [script `enc.py`]: inequality form = orientation scores for all graphs on 5 vertices, 0 mismatches).
   Direction W ⟹ 3: the vertex in a generic direction is a valuation. Direction 3 ⟹ W: the chain
   (Brianchon–Gram) formula for 1_P. Both are Derksen–Fink, Adv. Math. 225 (2010) 1840–1892: 𝒢 is the
   universal valuative invariant [cited]. `ZonoBridge` is this statement as a Lean Prop; not compiled as a
   theorem. [script `zono.py`]: on the four kernel vectors of section 3 the signed counts of lattice points
   of tZ_G of every sorted type cancel for t = 1, 2, 3. [script `zrank.py`]: rank of G ↦ (lattice counts of
   tZ_G by sorted type, t ≤ T) on 6-vertex graphs is 109 (T = 1), 152 (T = 2), 152 (T = 3) = rank of the
   word map; 32, 34, 34 on 5 vertices. No disagreement with the dictionary.
4. Hopf form [paper]: on graphs with vertex weights c, Δ(G, c) = Σ_S (G − S, c + deg_S) ⊗ (G[S], c); W is the
   morphism to the shuffle algebra on the alphabet ℕ induced by "single vertex ↦ its weight". In particular
   W(A ⊔ B) = W(A) ⧢ W(B), and W(F[v → A]) (A substituted for v as a module) is linear in W(A).
5. Self-similarity [paper]: with x_i = 1 + ε_i the coefficients are Σ_{D ⊆ G spanning} W(D), so the kernel of
   the word map is stable under G ↦ Σ_{D⊆G} D.

Consequences [paper, through 3]: W determines the number of forests with k edges for every k (Ehrhart
polynomial of Z_G, Stanley 1991 UNVERIFIED), the number of components (least number of zeros in a word),
and for every multiset of capacities the number of placements admitting an orientation within capacities.

## 3. Relation to chromatic symmetric function and Tutte polynomial [script `ker6.py`, `lin6.py`]

The kernel of A ↦ W(A) on the 156 graphs with 6 vertices is 4-dimensional (exact arithmetic), one vector for
each edge count 6, 7, 8, 9. The vector with 6 edges is
C6 + 2K3 − 6·(triangle with a tail of length 3) + 6·(triangle, tail 2 and tail 1 at two vertices) − 2·(net).
On every kernel vector: Tutte polynomial ≠ 0, chromatic symmetric function = p_33 − p_6 ≠ 0, det of the
adjacency matrix ≠ 0, acyclic orientations by number of sinks ≠ 0; spanning trees = 0 and Σ_S u^|S| v^e(S) = 0.
So neither the Tutte polynomial nor X_G is a linear function of W (conversely the Tutte polynomial does not
give the degree sequence, which W does [local]). Beyond linear statements the question is a pair, i.e. FDS.
Observation, unexplained: the coefficients (6, −6, 2) on tails (3), (2,1), (1,1,1) are those of 2p_3 in
elementary symmetric functions, and C6, 2K3 are the two double covers of the triangle.

## 4. Search for a pair [script, refuters only; none found]

- Published pairs: Bonin–Kung (Adv. Appl. Math. 2018) and Bonin–Long (arXiv:2106.00046) give non-isomorphic
  matroids with equal 𝒢 [search snippets]. They do not transfer: ρ_G is a matroid only when Δ(G) ≤ 1, and
  the lattice of flats of ρ_G with sizes and ranks (flats = sets S with G − S free of isolated vertices)
  determines the line graph, hence G by Whitney [paper]. No pair of graphs with equal W is in the literature
  found.
- Trees: all trees with n ≤ 17 vertices have pairwise different W (48,629 at n = 17; `run_trees.sh`).
- Constructed pairs, all separated (`battery.py`, 2,214 graphs): P_2l versus C_{l+1} ⊔ P_{l−1} (equal l-decks),
  l = 4..10; 400 + 400 pairs G + pendant (or closed twin) at x versus at y, where G = H − z for H with a
  symmetry of order 3 and G − x ≅ G − y; 300 Godsil–McKay switching pairs, n = 10..13.
- Why gluing gives nothing small [paper]: W of a one-vertex gluing, of a substitution and of a disjoint union
  is multilinear in (pointed) word multisets of the parts. A linear dependence survives with the same number
  of terms. Replacing one part gives a pair only if that part has a two-term relation, which already shows
  on part plus a minimal frame; round 95's exhaustive run (n ≤ 9, not rerun) excludes that size. Replacing
  two parts at once (bilinear) is not excluded and was not searched.
- **Refuted candidate: the score census.** S_1(G) = number of labelled score vectors of orientations of G of
  each sorted type (integer points of Z_G only). It separates all graphs with n ≤ 7 (`census7.py`) but not
  trees: the trees with graph6 `JpCQ?C@?_?_` and `JpCa?C@?GC?` (n = 11, degrees 3,3,2,2,2,2,2,1,1,1,1) are not
  isomorphic and have equal census (two code paths, `census_trees.py`, `enc.py`); a second pair exists at
  n = 11. Their censuses at half-integer points differ and their W differ. So "S_1 determines G" is false
  [script, explicit pair]; FDS needs the non-integer points. Possibly the pairs of Crew's generalized degree
  polynomial (UNVERIFIED).

## 5. Extra structure: what was tried for separation

- Evaluation x_i = 1 + ε_i: item 5 of section 2. Evaluation x_1 = … = x_k = x, rest 1: the polynomial
  Σ_{|S|=k} x^{e(G) − e(G − S)}. Roots of unity: nothing found.
- Lexicographically largest word w_max (greedy maximum forward degree): weakly decreasing; for connected G it
  is larger than each of its proper suffixes and has no border [paper: if a suffix of length k equals the
  prefix, move the last k vertices to the front; maximality forces no edge between the two blocks]. It carries
  n numbers only and cannot separate a degree class.
- Central symmetry of Z_G: f_i(τ) + f_{n+1−i}(τ reversed) = deg τ(i). For a d-regular graph W is invariant
  under w ↦ d − reverse(w). This is the one place found where arity two enters the geometry (a sum of
  triangles is not a zonotope), and it is not yet used by any argument.
- No extremal argument was found that recovers a card for graphs whose vertices share degrees; the blocker of
  round 95 (only degree-class sums) is unchanged.

## 6. Strengthenings of W (item 3): a counting no-go [paper]

Any invariant I with I(G) = Σ_v x^{deg v} ⊗ I'(G − v) and I' linearly independent on graphs with n − 1
vertices is the degree-labelled deck. That map is itself linearly dependent from n = 8: it sends the 12,346
graphs on 8 vertices into a space of dimension at most 8 · 1,044 = 8,352. More generally a multiset of words
over orderings with an alphabet of size n^O(1) has at most n^O(n) coordinates, against 2^(n²/2)/n! graphs.
So "a deck invariant without linear dependence" does not exist from n = 8 on; attaching the final card type
or using words of pairs only moves the first dependent n. Candidate that uses symmetry: two-sided words
((f_i, b_i))_i with b_i the number of earlier neighbours (kernel x_min · y_max). Its deck invariance is known
only for prefixes of length 2 (pair lemma, round 95 section 4); beyond that open, not pursued.

## 7. Checks

- Restatement: forms 1 to 5 of section 2 are FDS in other coordinates. New content: the identification with
  𝒢 and valuations, the kernel at 6 vertices, the refuted census, the no-go of section 6.
- Tournaments: the compiled lemmas hold for any binary relation; W is not a deck invariant there (round 95).
- 3-uniform hypergraphs: the dictionary holds verbatim for hypergraphic polytopes (sums of simplices), and W
  is a deck invariant there, so with the pair of section 9 (n = 5) no argument inside valuation theory can give
  FDS. A proof must use that Z_G is a zonotope.

## 8. Next formal obligation

Exact blocker, unchanged in kind: for n ≥ 3 and G, H on Fin n, `FwdEq G H → Nonempty (G ≃g H)`; in zonotope
form, `ZonoEq G H → Nonempty (G ≃g H)`. No mechanism. If the line is continued, the one formal step that
removes a dependency is `ZonoBridge` (∀ n G H, `FwdEq G H ↔ ZonoEq G H`): direction → needs the valuation
property of the greedy vertex, direction ← the chain formula for indicator functions; neither is in Mathlib.
It is a restatement and does not shorten the distance to the root statement. Recommendation: do not fund it
unless an argument using central symmetry of Z_G (section 5) is proposed first.

## 9. Follow-up sitting: central symmetry (joint data, swaps). Verdict: it gives the pair level and stops at triangles

New [local] in `Orders.lean` (no output, standard axioms): `fwd_add_back` (forward + backward degree = degree) and
**`fwdEq_adj_degree_count`: `FwdEq G H →` for all a, b equally many ordered adjacent pairs (u, v) with
deg u = a, deg v = b.** No deck. Proof: the first two letters give X(a,c) + Y(a,c+1) (X non-adjacent, Y adjacent
pairs), X and Y are symmetric, Y(0,·) = 0, telescope along a + b = const. Scripts: `inv.c`, `gen.py`, and below.

**Step 1, joint data.** J(G) = multiset of (word of τ, degree word of τ) = (word of τ, word of reversed τ).
- Two letters are available (pair lemma; from W alone by the theorem above). Generalisation [paper; `wlin.py`
  consistent at n = 6, 7]: for positions i_1 < i_2 < … with gaps ≥ 2, W determines the joint multiset of
  (word, adj(τ(i_k), τ(i_k + 1)) for all k). Reason: on a line w + t(e_i − e_{i+1}) the multiplicity is μ_0 + μ_1,
  μ_0 symmetric about s/2 and μ_1 about (s+1)/2; two such summands are unique. All of this is linear in W, so it
  carries no information beyond W.
- **Exact break: the third letter.** The degree of the third vertex, two overlapping swap bits, and the triple
  data (degrees, induced pattern, rest) are not linear functions of the degree-labelled deck, and not of W
  [script `dltest.py`, `wlin.py`: non-zero on the kernel at n = 6 (m = 6) and n = 7]. Witness, checked by hand:
  κ = C6 + 2K3 − 6A + 6B − 2·net of section 3 has zero degree-labelled deck (at n = 6 the kernel of W is
  exactly the kernel of the degree-labelled deck, rank 152 both; at n = 7 the deck has rank 900, W 872).
- Local form [script `local3.py`, checked by hand]: for three consecutive positions, with (x_u, x_v, x_w) the
  numbers of later neighbours outside the triple, the six words of each configuration satisfy
  triangle(0,0,0) + 3·edge uw(0,1,1) = 3·path with centre v(0,0,1) + empty(1,1,1).
  Two different non-negative local configurations, same words; for two positions the kernel is 0 (unknowns
  against equations: 4/3 against 1). The relation is (s_uv − T_u)(s_vw − T_v)(s_wu − T_w) = 0 for Minkowski
  products of segments s and translations T: a product of half-open segments along a cycle has Euler
  characteristic 0 [paper]. Hexagons (triangles of G), and cycles in general, produce the kernel; whether
  these cycle relations generate all of it is open.
- Is J a deck invariant? Not refutable (n ≤ 13 is verified), no linear proof. Where J is a complete invariant
  (n ≤ 7 by step 2), "J is a deck invariant" is the root statement itself, not a step.

**Step 2, ranks** [script `rank2.py`; full rank mod a prime is a certificate]. J: 156 of 156 at n = 6 and
1,044 of 1,044 at n = 7; it removes the dependence. (word, all swap bits): 156 and 1,026. W: 152 and 872. Data
available from the deck or from W are linear in them and keep the kernel; the data that remove it are not
available. By section 6, J is dependent for large n as well. The 8-vertex list was built (12,346 classes).

**Step 3, swap graph.** The swap structure can be read off W fibre by fibre iff every swap bit is constant on the
fibres of τ ↦ word, iff the fibres are exactly the orbits of Aut(G) [paper]. For n ≤ 7 only the complete and the
empty graph qualify [script `rigid.py`]. Distant forward degrees do not help: telescoping gives the number of
orderings in a fibre with each bit, never which ones.

**Step 4, hypergraphs** [script `hyper.py`]. The 3-uniform hypergraphs on 5 vertices whose triples are the
complements of the edges of P5 and of K3 ⊔ K2 are hypomorphic, not isomorphic, and have equal W: the analogue
of FDS fails at n = 5. On this pair J and the pairs (deg u, deg v, codegree) differ, so J is not a deck
invariant there and the analogue of `fwdEq_adj_degree_count` is false: a swap changes a letter by a codegree,
and three or more symmetric summands are not unique. The two-letter step is graph-specific and gives nothing
new; the three-letter step, which would, is blocked by a relation that exists because of triangles.

**Odds.** FDS true for all n: about even, unchanged. A proof along this line: below 2%. Every graph-only fact
used acts on two consecutive positions; the first relation among words lives on three. First open statement,
if the line is kept: `FwdEq G H →` equal multisets of (word of τ, deg τ(3)); not linear in W [script].
