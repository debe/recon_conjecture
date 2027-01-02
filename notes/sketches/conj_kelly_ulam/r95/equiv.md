# Round 95, angle EQUIV: statements about graphs with no deck in them

Nothing here is checked. Tags: [local] = local Lean compile (exit 0, no placeholder, axioms propext,
Classical.choice, Quot.sound); [paper] = argument written here, not refereed; [script] = small exhaustive run,
used as a refuter only; UNVERIFIED = literature not opened. Not independently reviewed.

Drafts: `lean/Recon/Scratch/r95_equiv/DeckFree.lean`, `lean/Recon/Scratch/r95_equiv/FwdDeg.lean`.
Compile: `cd lean && lake env lean Recon/Scratch/r95_equiv/<file>.lean` (both: no output).
Scripts (same Scratch directory, gitignored): `checks.py`, `fds.py`, `li.py`, `fds_fast.py`.

## 1. What compiles

| Name | File | Statement | Status |
|---|---|---|---|
| `hypomorphic_iff_countEq` | DeckFree | `Hypomorphic G H ↔ CountEq G H`, where `CountEq` = equal numbers of k-subsets inducing F, all k < n, all F | [local]; forward half is the checked induced Kelly lemma |
| `rc_iff_countRC` | DeckFree | `ReconstructionConjecture ↔ CountRC` | [local] |
| `rc_of_lovaszBelow` | DeckFree | hom counts from patterns on fewer than n vertices determine G ⟹ root statement | [local], uses checked `kelly_hom_count`; converse [paper, standard] |
| `fwdEq_of_hypomorphic` | FwdDeg | n ≥ 3, `Hypomorphic G H → FwdEq G H` | [local], uses checked `kelly_edge_count`, `kelly_card_edges_add_degree` |
| `rc_of_fwdDegRC` | FwdDeg | `FwdDegRC → ReconstructionConjecture` | [local] |
| `anchor_not_fwdEq`, `anchor_fwdEq_refl` | FwdDeg | `FwdEq` is reflexive and separates K3 from the empty graph | [local] |

`CountRC` and `LovaszBelow` are the root statement without `card`, `Hypomorphic` or a bijection of vertices.
They are the items E3 and S1 of `notes/literature/groups_and_harmonic.md` and `hom_counts_and_logic.md`, now in
Lean. They rename the deck (section 2). The statement of another kind is `FwdDegRC` (section 3).

## 2. Every equivalent hypothesis is a linear re-encoding of the deck: dropped

Any statement "P(G, H) ⟹ G ≅ H" that is equivalent to the root statement for a reason has P ⟺ hypomorphic, so
it can only change the coordinates in which the deck is written. All of the following are equivalent to
`Hypomorphic G H` [paper], each holds word for word for tournaments and for 3-uniform hypergraphs, and none
supplies a tool. Starting points (a) to (e) of the brief all land here.

- Counts below n (`CountEq`), hom counts below n (Lovász with n − 1), Walsh orbit sums
  Σ_π (−1)^{|πG ∩ Y|} over Y with an isolated vertex. In notes as E3, S1.
- (a) One graph K, two sets: `#{S ⊆ V(K) : K + S ≅ G} = #{S : K + S ≅ H}` for every K on n − 1 vertices
  ("G and H are equinumerous in every one-vertex re-attachment fibre"). This is the adjoint of the deck map
  (U = D*), the same object as E2 (orbit pushforward). Pure-apex card maps give coloured hypomorphy of (K, S),
  (K, T): round 80. Apex-moving maps: rounds 45 to 47 and 81 to 82.
- Up and down operators on unlabelled graphs satisfy D U = 2 U D + 2^k on level k [paper], so U D on level n has
  eigenvalues (n − j) 2^(n−1) with multiplicity g_j − g_(j−1), and the root statement says that the chain
  "delete a random vertex, re-attach it at random" has pairwise distinct rows. Its spectral pieces are the
  Kelly levels; nothing new. The same relation holds for tournaments.
- (c) Relative card maps are isomorphisms G − {v, a} → G − {b, u}: rounds 81 to 91, not repeated.
- (b) Invariant ring: the deck algebra D_n ⊆ R_n is finite and birational [paper: generic weighted graphs are
  reconstructible], so R_n is its normalisation; weighted reconstruction over ℂ is injectivity of
  Spec R_n → Spec D_n, which normalisation does not give. On 0/1 points this is Oliveira–Thatte (A10).
- Coproduct form: hypomorphic graphs have, for every k, the same multiset of pairs (G[U], G[V∖U]), |U| = k
  [paper, from Kocay's count of disconnected spanning subgraphs, round 53]. So G − H is a primitive element of
  the Hopf algebra of graphs, and the root statement says that K2 − 2K1 is the only primitive difference of
  two graphs. Equivalently a graph on n ≥ 3 vertices is determined by its cut deck {G − δ(U)}. Universal;
  Stockmeyer pairs are primitive differences of tournaments.
- Overlap form (vertex Nash-Williams) [paper; identity checked by script at n = 4]:
  Σ_π [(1+u)^{|πG∩G|} + (1+u)^{|πH∩H|} − 2(1+u)^{|πG∩H|}] = (1/n!) Σ_Z u^{|Z|} (i_G(Z) − i_H(Z))²,
  Z over labelled edge sets, i_G(Z) = #{π : πZ ⊆ G}. For hypomorphic G, H only connected spanning Z
  contribute. u = −1 and u = −2 are Lovász and Müller; for vertices the single unknown Z = G of the edge case
  becomes the whole family of connected spanning Z with alternating signs, and no contradiction follows.
- (d) Logic: no fragment found whose equivalence is "equal counts below n"; no tool. (e) Two-graph detour:
  the root statement follows from two-graph reconstruction plus "G hypomorphic to a Seidel switching G^X
  implies G ≅ G^X"; both are open, two problems for one.

What a proof must add is the point-mass constraint (G is one orbit), as `groups_and_harmonic.md` already
says. The deck is not the obstacle.

## 3. The statement of another kind: forward-degree words (FDS)

**Definition.** For an ordering τ of V(G) let f_i(τ) be the number of neighbours of τ(i) among τ(i+1), …, τ(n)
(the out-degree of τ(i) in the acyclic orientation given by τ; equivalently the increments of the edge
counts along the chain of suffix sets). W(G) is the multiset of words (f_1, …, f_n) over all n! orderings.

**FDS (`FwdDegRC`, open).** For n ≥ 3, W(G) = W(H) implies G ≅ H.

- FDS ⟹ root statement [local]: W(G) = Σ_v (deg v) · W(G − v), and for n ≥ 3 the deck gives deg v. The Lean
  proof maps an ordering τ to π_{τ(0)} ∘ τ, where π_v is the card isomorphism at v extended by v ↦ σ(v).
- No deck, no cards, no subgraph types: only degrees along orderings. It is not a renaming: the deck is not
  recovered linearly from W once n ≥ 7, because the words of the graphs on k vertices are linearly dependent
  for k ≥ 6 (rank 152 of 156 at k = 6, 872 of 1044 at k = 7) [script `li.py`], and for k ≥ 10 there are more
  graphs than words. For n ≤ 6 W(G) and the degree-labelled deck are the same information.
- Refuter [script `fds_fast.py`: hash of Σ_τ Π x_i^{f_i} at two random points mod p over all one-vertex
  extensions; the number of hash classes equals the number of graphs, so distinctness is exact]: no two
  non-isomorphic graphs on n ≤ 9 vertices have the same W (1044, 12346, 274668 classes for n = 7, 8, 9).
  n = 10 (12005168 graphs) was started and stopped: about 6 hours on 12 CPUs with this script; not run.
  This is a refuter only. FDS also holds at n = 2, where the root statement fails.
- Not tested: CE12, W20, G24, C19^5 − v, half-switchings are single graphs; the relevant test is a pair. The
  pair of round 94 (two srg(25,12,5,6) minus a vertex) needs a 2^24 subset recursion; not run.

**Where symmetry and arity enter, exactly.**
1. Tournaments: the recursion needs the degree of the deleted vertex, which is e(G) − e(G − v). A tournament
   has no invariant base point (tournaments are a non-trivial torsor over the S_n-module of graphs), every
   2-vertex count is constant, and the score of the deleted vertex is not in the deck (Stockmeyer pairs have
   different degree-associated decks, `fields_menu.md` §2). So W is not a deck invariant there and FDS for
   tournaments says nothing about Stockmeyer.
2. 3-uniform hypergraphs: the same recursion makes W a deck invariant, so Kocay's pairs (UNVERIFIED) are
   counterexamples to FDS for hypergraphs. A proof of FDS must therefore use that an edge has two ends, i.e.
   that deleting u lowers deg v by adj(u, v) ∈ {0, 1}. Section 4 is the smallest example of such a step.

**Attack and first blocker.**
- P_G(x_1, …, x_n) = Σ_v x_1^{deg v} P_{G−v}(x_2, …, x_n). If the P_A, A on n − 1 vertices, were independent,
  W(G) = W(H) would give the degree-labelled deck and FDS(n) ⟺ root statement at n. They are dependent from
  n − 1 = 6. So FDS(n) = root statement at n plus: no kernel element of A ↦ W(A) on n − 1 vertices is a
  difference of two degree-labelled decks.
- Exact missing lemma (fully quantified): for n ≥ 3, G, H on Fin n, if for every d the formal sums
  Σ_{deg_G v = d} W(G − v) and Σ_{deg_H w = d} W(H − w) coincide, then G and H are hypomorphic. Together with
  the root statement this is FDS. No mechanism known; it is again a two-point statement in a large kernel.
- Prefixes of length k of the words give Σ_{|S|=k} (image of the count vector of k-subgraphs); suffixes give
  Σ_{|S|=k} W(G[S]). So W determines every count of k-vertex subgraphs for k ≤ 5 and a quotient of them above.
- No induction closes: W(G) gives Σ_{deg v = d} W(G − v) per degree class, not the single W(G − v).

## 4. Side product: the adjacency-labelled pair deck

**Lemma [paper; inversion verified on every graph with n ≤ 6 by `checks.py`].** For n ≥ 3 the multiset, over
unordered pairs {u, v}, of (adj(u, v), {deg u, deg v}, isomorphism class of G − u − v) is a deck invariant.

Proof. The deck gives r_F(a, c) = #{(u, v) ordered : deg u = a, deg_{G−u} v = c, G − u − v ≅ F}. With x', y' the
numbers of ordered non-adjacent and adjacent pairs with degrees (a, b) and 2-card F,
r_F(a, c) = x'(a, c) + y'(a, c + 1). Both are symmetric, so r_F(a, c) − r_F(c, a) = y'(a, c + 1) − y'(a + 1, c):
differences along each antidiagonal a + b = s, and y'(0, s) = 0. Telescoping gives y', then x'. ∎

Symmetry of adjacency is used at "x', y' are symmetric"; arity two at "the degree drops by 0 or 1" and at the
boundary value. Compare round 35 Theorem 10 (adjacency, degrees, codegree; n ≥ 8, diameter clauses): this one
is unconditional, carries the 2-card instead of the codegree. Novelty UNVERIFIED. Lean: not drafted.

## 5. Verdict on the brief's question

A deck-free statement equivalent to the root is available in many forms and changes nothing: the linear ones
are the same information and universal. The one formulation found that is both deck-free and of another kind
is FDS, which is stronger than the root statement and whose truth is open beyond n = 9. It moves the problem
from "cards" to "degree words over orderings" but keeps the same wall (separating two point masses in a large
kernel). Odds that FDS is true for all n: about even; odds that it is easier than the root: low.

Differs from rounds 1 to 94: `rc_iff_countRC` is a Lean version of known notes; FDS, the linear dependence of
words, the pair lemma, the coproduct form and the overlap identity are not in the notes (grep: "forward",
"Hopf", "overlap", "pair deck").

## 6. Next formal obligations

1. Propose nothing yet. If a deck-free root is wanted: `hypomorphic_iff_countEq` is gate-shaped.
2. For FDS: the exact lemma of section 3; first the exhaustive run at n = 10 (`fds_fast.py 10 12`, or a C
   version) and the srg(25,12,5,6) minus a vertex pairs; a collision refutes FDS and leaves the root untouched.
3. Pair lemma as a `kelly` step: statement
   `∀ n ≥ 3, Hypomorphic G H → ∀ k F a b, #{(u,v) | G.Adj u v ∧ deg u = a ∧ deg v = b ∧ G − u − v ≅ F} = same for H`.
