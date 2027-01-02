# Round 96, angle MARGINALS: objects determined by their marginals

Thinker handoff, 2027-01-02. **Nothing here is checked**, nothing was gated or proposed, not independently reviewed.
Tags: [local] = local Lean compile (exit 0, no placeholder, standard axioms); [stmt] = a Prop that elaborates; [paper] =
argument of this sitting; [script] = encoding or non-vacuity check; [abs] = abstract or fetched summary; UNVERIFIED = memory.
## 0. Artifacts
- Draft `lean/Recon/Scratch/r96_marginals/ClassIso.lean` (about 480 lines); imports `Mathlib`, `Recon.Basic`,
  `Recon.Checked.L_kelly_weighted_counts` (its `gp_al`, `gp_eval`, `xv_al`, `xv_pos`, `align`, `walk_value_eq`,
  `edge_form_zero`, `dom`, `xv_eq`). Compile from `lean/`:
  `borg schedule run --label r96-marginals -- lake env lean Recon/Scratch/r96_marginals/ClassIso.lean`.
  Last run: exit 0, no error, no warning, standard axioms for `class_rooted`, `walk_class_iso`, `module_classes`
  (whole proofs). `TwoClassContent`, `TwoWalkClasses` are [stmt]. Script `check_example.py` (same folder) [script].
## 1. Grep first
No hit in the notes: Kruskal, Jennrich, tensor decomposition, quantum marginal, graph-state marginals, Gibbs,
star-triangle, global rigidity, turnpike, phase retrieval, Boutin, Gortler. Already there, not redone: bispectrum
(`groups_and_harmonic.md` S8, S9); spin-glass gauge (`fields_menu.md` §9); generic weighted graphs (`r95/equiv.md`
§2); rank conditions on the walk matrix (Godsil–McKay, checked `found_walk_corank_two`, Hong's controllable card in
`walk_move_r77.md`); block sums over walk classes for 2r ≤ n + 1 (`r92/repeated.md` (BR)) and 2r ≤ n + 2D (r94,
local); edges inside a walk class (`class_edges`, r94: the case F = K₂ of section 3); "poles of U_F cost nothing"
(`r92/brief.md`, `r92/h1.md`, for classes of size ≤ 2). Rutz's preprint, §11: "no general deduction for repeated rows".
## 2. The four dictionaries
Notation: x = x(t) = (tI − A)⁻¹1 in the full graph, z = 1/x, walk classes C_1..C_r with values ξ_j, ζ_j = 1/ξ_j,
m_j = |C_j|. WK = checked `kelly_weighted_counts`. N_F(c) = number of induced copies φ of F with φ(a) ∈ C_{c(a)}.
**(a) Tensor decompositions and moments.**
- Dictionary. For a pattern F on k vertices the deck gives the entries T_F[e] = Σ_φ Π_a x_{φ(a)}^{e_a}, e_a ≥ 1,
  Σe ≤ n − 1. T_F = N_F ×₁ V ⋯ ×_k V: a Tucker form with core N_F ∈ ℕ^{r^k} (unknown) and the Vandermonde factor
  V = (ξ_j^e) (known: the multiset of walk values is in the deck, `walk_value_eq`). Unlabelled vertices = only the
  class of a vertex is visible. The budget Σe ≤ n − 1 means the tensor is observed on a simplex, not on a box.
- Theorems. Kruskal (Linear Algebra Appl. 18 (1977) 95–138): T = Σ_{i≤R} a_i⊗b_i⊗c_i with Kruskal ranks
  k_A + k_B + k_C ≥ 2R + 2 has a unique decomposition up to permutation and scaling. Jennrich (in Harshman 1970;
  Leurgans–Ross–Abel, SIAM J. Matrix Anal. Appl. 14 (1993)): A, B of full column rank and C with pairwise
  non-parallel columns suffice, by simultaneous diagonalisation of two slices. Both UNVERIFIED.
- Can the hypothesis hold? No, for a structural reason: as a CP sum T_F has one term per copy, and two copies
  through one vertex repeat a column, so every Kruskal rank is 1. Kruskal matches rank-one terms; here the factor
  is known and the problem is linear in the core. What transfers is the confluent (repeated node) side: a class of
  size m is a node of multiplicity m in U_F(c) = Σ_φ Π_a 1/(z_{φ(a)} + c), and the coefficient of its pole of maximal
  order needs no budget. Results: section 3 [local]; N_F(c) agrees for all F with k·r ≤ n − 1 [paper: exponents
  1..r at each position, Vandermonde on each mode; k = 2 is (BR) without its exponent 0]; r = 2: section 4.
- Free parameters: t and the affine parameter c at one function (`r92/mwk.md`). No parameter splits a walk class.
**(b) Quantum marginals and graph states.**
- Dictionary. |G⟩ = Π_{uv∈E} CZ_uv |+⟩^{⊗n}, amplitude (−1)^{e(G[S])} on the subset S. Partial trace over v:
  ρ_{V−v} = ½(|G−v⟩⟨G−v| + Z_{N(v)}|G−v⟩⟨G−v|Z_{N(v)}) (Hein–Eisert–Briegel, Phys. Rev. A 69 (2004) 062311, UNVERIFIED).
- [paper] The labelled marginal determines (G − v, N(v)): its stabiliser group contains an element with a single X
  exactly at the vertices outside N[v], with Z-part the neighbourhood, and for u, w ∈ N(v) the product of the two
  generators shows N(u) Δ N(w) and, by a Y at u, the adjacency of u and w. So the unlabelled marginal is the card
  with N(v) marked, which is G. The marginal problem for graph states is trivial and is not the deck. The card is
  the post-selected state ⟨0_v|G⟩ ∝ |G − v⟩: a conditional, not a marginal.
- Theorems. Generic pure states are determined among all states by the marginals of just over half the parties
  (Linden–Wootters, PRL 89 (2002) 277906; Jones–Linden, PRA 71 (2005) 012324); the n-qubit pure states not determined
  by their (n−1)-body marginals are of GHZ type (Walck–Lyons, PRL 100 (2008) 050501). All UNVERIFIED. The hypothesis
  is genericity; a graph state is one point. LU versus LC concerns local complementation, not deletion.
- What stays: "determined among pure states" against "among all states" is the point-mass constraint of
  `r95/equiv.md` §2 (on mixtures the deck map is not injective: deck(K₂ + K₁) = ⅓ deck(K₃) + ⅔ deck(3K₁)). Dropped.
**(c) Gibbs and Ising models with one spin summed out.**
- Dictionary. Summing out s_v gives exp(β Σ_{E(G−v)} s_u s_w)·2cosh(β Σ_{u∈N(v)} s_u + h): again the card with N(v)
  marked (star-triangle is deg v = 3, h = 0, where the new term is pairwise; Baxter, UNVERIFIED). In occupation
  variables, conditioning on n_v = 0 is the model on G − v: the deck is the family of conditionals. Uniqueness in
  the field: mean parameters determine the interaction of a minimal exponential family (Wainwright–Jordan 2008,
  Thm 3.3, UNVERIFIED), for labelled sites.
- Verdict. Unlabelled and conditional, the statement is: Σ_S (−1)^{e(G[S])} λ^S is determined up to permutation by
  its restrictions λ_v = 0. That is the Walsh form of `r95/equiv.md` §2, and it reads the same for 3-uniform
  hypergraphs. Generic couplings change the problem (generic weighted graphs are reconstructible). Dropped.
**(d) Unlabelled rigidity and distance geometry.**
- Dictionary. Configuration v ↦ p_v = (x_v(t_1), …, x_v(t_d)). WK for F = K₂ gives, for each coordinate separately,
  the moments of total degree ≤ n − 1 of the multiset of pairs {x_u(t_i), x_v(t_i)}, uv ∈ E: both ends are measured,
  not a distance, but no moment mixes two coordinates (one parameter per position is not available, `mwk.md`).
- Theorems. Boutin–Kemper (Adv. Appl. Math. 32 (2004) 709–735, UNVERIFIED): configurations outside the zero set of a
  polynomial are determined by the multiset of distances. Gortler–Theran–Thurston (Forum Math. Sigma 7 (2019) e21,
  arXiv:1806.08688 [abs]): for a generic configuration in dimension d ≥ 2, being determined by the unlabelled lengths
  is equivalent to being determined by the labelled ones (generic global rigidity).
- Can the hypothesis hold? No: p is a function of G, and equal walk sequences are coincident points for every
  choice of t_1..t_d, the locus these theorems exclude. With distinct points the labelling is free here (an edge
  shows both ends) and the whole difficulty is the budget, which is Rutz's theorem (checked `found_distinct_walks`).
  A matrix whose entry (i, j) depends only on G[{i, j}] is aA + bJ + cI [paper], so this route has no further
  generic parameter (A + sD fails: its principal submatrix at a card is not a datum of the card). Dropped.

## 3. Pushed: a walk class as a node with multiplicity [local]
`gp_al` (checked file): for aligned hypomorphs G, K and |F| < n the polynomial
P_F(c) = Σ_φ Π_a x_{φ(a)} · Π_{i ∉ im φ} (1 + x_i c) is the same. At c = −1/ξ every copy missing a vertex of the class
{x = ξ} has a zero factor. Compiled statements (`class_rooted` is in the file; it is the aligned identity below):

```lean
theorem walk_class_iso : ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), Recon.Hypomorphic G H →
    ∀ t : ℝ, (n : ℝ) < t → ∀ x y : Fin n → ℝ,
    (∀ v : Fin n, t * x v = 1 + ∑ u : Fin n, Set.indicator (G.neighborSet v) x u) →
    (∀ v : Fin n, t * y v = 1 + ∑ u : Fin n, Set.indicator (H.neighborSet v) y u) →
    ∀ ξ : ℝ, (∃ v, x v ≠ ξ) → Nonempty (G.induce {v | x v = ξ} ≃g H.induce {v | y v = ξ})
theorem module_classes : Recon.ClassReconstructible (fun n G => ∃ t : ℝ, (n : ℝ) < t ∧ ∃ x : Fin n → ℝ,
    (∀ v : Fin n, t * x v = 1 + ∑ u : Fin n, Set.indicator (G.neighborSet v) x u) ∧ (∃ u v, x u ≠ x v) ∧
    (∀ u v w, x u = x v → x w ≠ x u → (G.Adj u w ↔ G.Adj v w)) ∧ 2 * (Finset.univ.image x).card ≤ n + 1)
```

- **`walk_class_iso`: hypomorphic graphs induce isomorphic subgraphs on each walk class** (class not all of V).
  Proof: F = G[C], |F| = |C| < n; at c = −1/ξ only the copies with image exactly C survive, each with the same
  nonzero weight ξ^{|C|} Π_{i∉C}(1 − x_i/ξ); the count is ≥ 1 in G, hence in K. No budget, no distinctness, any
  class size. For classes of size 2 it is (D) of r92; for F = K₂ it is `class_edges` of r94.
- `class_rooted`: the same evaluation for every F: Σ over the copies containing C of Π_{a : φ(a) ∉ C} 1/(z_{φ(a)} − ζ)
  is common. It is an evaluation of a known polynomial and adds no identity to `gp_al`; the content is which
  copies survive. It counts copies containing C as a set; it gives no card map sending C to C (empty for F = G − v).
- `module_classes`: every walk class a module, G not regular, 2r ≤ n + 1 ⟹ reconstructible, for every n ≥ 3.
  Proof: tensor Vandermonde on `edge_form_zero` (exponents 0..r−1 on both sides) gives equal edge counts between
  classes; a block between two modules is complete or empty, so the blocks of K agree; inside the classes use
  `walk_class_iso`, then glue. Twin classes (r94 `twin_mid_class`: 2r ≤ n + 2D, n ≥ 14, local) are the case of
  complete or empty classes; here any regular graph may sit inside a class.
  [script] P₄[K₂, K₁, K₁, C₄] (n = 8) and P₄[C₅, K₁, K₂, C₄] (n = 12) satisfy the hypothesis with walk-sequence
  classes, G and its complement connected, and a class that is not a twin class.
  Literature: probably mostly inside Brignall–Georgiou–Waters, J. Comb. 3 (2012) 123–134, arXiv:1112.1509, Thm 4.1
  (a module I with I − u not among the modules of its orbit; a regular class that is neither complete nor empty has
  this) [abs, fetched summary; overlap UNVERIFIED]. A formal by-product, not a claim of novelty.
- Comparison with distinct walk sequences. `found_distinct_walks` is r = n (n ≥ 14), `found_one_twin_pair` is
  r = n − 1 (n ≥ 20); both treat a repeated value as an exception. Here a repeated value is a node with multiplicity:
  inside the class the top pole gives the isomorphism type for free; between classes the rank condition is the
  tensor Vandermonde bound 2r ≤ n + 1, the opposite end of the range. In between (few repeats, or blocks that are
  not complete or empty) nothing is gained: the fold can vanish with K ≇ G (H1 twists, `r94/classes.md` §3).
- Restatement check. `walk_class_iso` holds for a trivial reason when H ≅ G; it is a necessary condition, not the
  conjecture (one isomorphism per class, nothing between classes; empty when all classes are single vertices).
  `module_classes`: hypothesis on G only. Tournaments: `xv_al` and `gp_al` rest on Lemma 2.1 and the symmetric step
  of Lemma 2.2 (A = Aᵀ); the tournament analogue of the statement was not tested. 3-uniform hypergraphs: no matrix,
  no walk value, nothing transfers.

## 4. Two walk values: the curve fills the line [paper], [stmt]
r = 2 means two degrees and an equitable degree partition (for example a strongly regular graph minus a vertex). Then
P_F(c) = Σ_j N_F(j) ξ₁^j ξ₂^{k−j} (1 + ξ₁c)^{m₁−j} (1 + ξ₂c)^{m₂−k+j}, N_F(j) = number of copies with exactly j vertices
in C₁, and these polynomials have pairwise different orders of vanishing at c = −1/ξ₁. So
**`TwoClassContent` [stmt]: N_F(j) is a deck invariant for every F with |F| < n and every j.** For r ≥ 3 the argument
needs that no form of degree k vanishes on the curve t ↦ (ξ_j(t)) in P^{r−1}: false by dimension for large k, an
arithmetic condition of the kind of CR (r93: refuted as stated) for small k, automatic for r = 2. At order n − 2
these counts are the pair lemma of `r95/equiv.md` §4; below that they are new.
**`TwoWalkClasses` [stmt, open]:** graphs with at most two walk values are reconstructible. Trivial unless the two
degrees differ by exactly one. Then G and an aligned K have a common equitable partition with equal quotients and
zero row-block sums, so this is (N3) of `r94/classes.md` §3 in its smallest form, with no involution: a card map
that keeps the two classes gives K ≅ G. New inputs that see cycles: G[C₁], G[C₂] and the content counts. Not
attempted further. The srg(25,12,5,6) minus a vertex graphs of r94 are in this class [not computed].

## 5. Verdict, odds, next obligations
- Fields (b), (c), (d): the marginal of the natural state or measure is the pointed card and the deck is a
  conditional; the generic hypotheses exclude exactly repeated walk data. No tool. Do not redo.
- Field (a): Kruskal-type uniqueness does not apply (repeated columns); the confluent Vandermonde does and gives
  section 3. It moves nothing through the transport wall: all of it is class-wise or count-wise.
- Odds (estimates): `walk_class_iso` as a filter on noH1 members with a walk class of size ≥ 3: fair; closing a
  leaf with it: under 3 %. `TwoWalkClasses` provable from content counts and class isomorphisms alone: 10 %.
Next formal obligations, in order:
1. `walk_class_iso` as a root `kelly_walk_class_iso`: proposal, two fidelity passes, human approval; the draft needs
   the usual reshaping (namespace, no `#` commands, no quotes). The draft is only in gitignored Scratch: archive it.
2. Builder: `TwoClassContent`. Missing lemma, fully quantified: for aligned G, K as in `gp_al`, x = xv t G with
   values in {ξ₁, ξ₂}, ξ₁ ≠ ξ₂, F on W with |W| < n, every j:
   #{φ : IsInd F G φ ∧ #{a : x(φ a) = ξ₁} = j} = #{φ : IsInd F K φ ∧ #{a : x(φ a) = ξ₁} = j}. Plan: write `gp F X x` as
   Σ_j N_X(j) C(ξ₁^j ξ₂^{k−j}) (1 + C ξ₁ X)^{m₁−j} (1 + C ξ₂ X)^{m₂−k+j} (split `out φ` by class), then downward
   induction on j: cancel (1 + C ξ₁ X)^{m₁−j} in ℝ[X] and evaluate at −1/ξ₁.
3. Thinker: `TwoWalkClasses` with consecutive degrees, from section 3 and `TwoClassContent`.
