# Round 96, angle LADDER: degree-labelled k-sets above the pair lemma

Nothing here is checked. Tags: [local] = local Lean compile (exit 0, no placeholder, axioms propext,
Classical.choice, Quot.sound); [paper] = argument of this session, not refereed; [script] = exact or mod-p
computation, used as a refuter or as a test of an identity; [stmt] = a Lean Prop that elaborates, not a theorem.
Not independently reviewed. The plain level-2 lemma is the proposed step `kelly_adjacent_pair_deck`
(another agent); it is taken as a hypothesis throughout and called T2.

Lean: `lean/Recon/Scratch/r96_ladder/Ladder.lean`; `cd lean && lake env lean Recon/Scratch/r96_ladder/Ladder.lean`
prints only the six axiom lists (no error, no warning). Scripts in the same directory (gitignored):
`kernel3.py` (section 1), `ladder.py N [deg]`, `certs.py`, `n9.py`/`n9b.py` (section 3), `blind.py` (section 5).

## 0. Verdict

- **L(3) is not decided, and the ladder route cannot decide it.** The seed is right: the k = 3 system has a
  kernel, free of rank 2, explicit (two cyclic orientations of the triple); it survives every datum of the three
  cards at the vertices of S. Linear elimination from the deck at fixed edge count is refuted for T3 by an
  exact certificate on 7 vertices. L(n − 1) at order n is the root statement.
- **One new level-2 statement survives every refuter and has a paper proof:** the multiset over pairs of
  (adjacency, deg u, deg v, codegree) is a deck invariant for n ≥ 3, with no side condition (Ξ2, section 4).
  It does not combine with T2: (adjacency, degrees, codegree, 2-card) is refuted as a linear consequence.
- **No stronger vertex label works at level 2.** Degree sums, neighbour degrees, walk classes, card types and
  rooted views are refuted as linear consequences of the deck at fixed edge count; walk classes, card types and
  views also at fixed degree sequence (n = 8, exact). Section 4 states what blocks them.
- **Core:** on H1 twists the part of T2 that can be computed is blind on an explicit family (section 5).

## 1. Level 3: the kernel, exactly

Fix F on n − 3 vertices. For a triple S with G − S ≅ F write f_x = |N(x) ∩ F| (so deg x = f_x + deg_A x) and
let Y_A(f) count ordered triples with induced graph A and outside degrees f. The deck gives, for a root u and
the pair {v, w}: deg u, adj(v, w), f_v, f_w (this is level 2 inside the card G − u, and it is equivalent to the
sequential degrees of the seed). In generating functions (x^f, root in position 1), with p, q, h, g the
counts of empty triples, edges, paths (centre first) and triangles:

    D_0 = p + x1 q(x1,x2;x3) + x1 q(x1,x3;x2) + x1² h(x1;x2,x3)
    D_1 = q(x2,x3;x1) + x1 h(x2;x1,x3) + x1 h(x3;x1,x2) + x1² g

- **Kernel [paper; `kernel3.py` (a), sympy].** D_1 = 0 gives q; D_0 = 0 and the symmetry of p give three
  equations in (h_1, h_2, h_3, g) of rank 2. The solution module is free on
  k₊ = (−x3, −x1, −x2, 1) and k₋ = (−x2, −x3, −x1, 1); equivariant solutions are
  (s₂ + Δ s₁) k₊ + (s₂ − Δ s₁) k₋ with s₁, s₂ symmetric, Δ the Vandermonde product. So 6 equations for 8 unknown
  functions, kernel of rank 2, as the seed says.
- **Meaning.** Orient S cyclically, 1 → 2 → 3 → 1. The toggle τ_{i→j} deletes the edge ij and gives the head j
  one new neighbour z_j in F. Then deg j and the labelled card G − j do not change
  (`rot_card`, `rot_degree` [local]): the head cannot tell "i is my neighbour" from "someone else is". Each
  vertex of S is blind to the arc that enters it, so k₊ = Π_arcs (1 − τ_arc) is killed by all three roots; k₋ is
  the other orientation. In degrees: **triangle (d,d,d) + 3 × edge with ends d, d−1 and third vertex d−1** has the
  same views as **3 × path with centre d and leaves d−1, d + empty triple (d−1,d−1,d−1)**.
- **Data sets the route cannot separate [paper; `kernel3.py` (b), 200 random instances, labelled equality].**
  For any F, N_i ⊆ V(F), z_i ∉ N_i let G_B be F plus the triple with the arcs of B toggled. M_even = {G_B : |B|
  even} and M_odd = {G_B : |B| odd} are multisets of four graphs with a marked triple. For every root j the pairs
  (deg j, labelled card G_B − j) agree between them, as do the 2-cards at pairs of S with both degrees; T3 differs.
- **So the kernel survives:** sequential degrees; types of the intermediate graphs G − u and G − u − v; level 2
  inside the cards and level 2 of G on the pairs of S; the full labelled cards at u, v, w; non-negativity and
  integrality (M_even, M_odd are honest multisets); finite support (the generators are polynomials). Boundary:
  the kernel needs two degrees d and d − 1 in the triple; if no two degrees of G differ by one it is zero, and
  then G is reconstructible for the trivial reason that every card shows the neighbours of its deleted vertex.
- **What could kill it:** only cards G − z with z in F, that is relations between different F. The Kelly sum of
  T3 over those cards needs the number of z with each adjacency pattern to S, which is level 4. The checked step
  `kelly_weighted_counts` gives the multiset over triples of (A, walk classes of the three vertices), without F,
  when 3r ≤ n − 1 for r walk classes [paper, moment count as in round 94]; it never carries F.
- **A failure of L(3)** would be two hypomorphic graphs with different T3, hence a counterexample to the root
  statement (T3 is an isomorphism invariant); none exists below n = 14.

## 2. Ladder facts

- `LadderEq k G H`, `LadderAt k n` [stmt]: a bijection of k-sets preserving G[S] with degree labels and the type
  of G − S; `ladderEq_refl` [local]. LadderAt 1 n is the degree-labelled deck (classical), LadderAt 2 n is T2,
  LadderAt (n − 1) n and LadderAt n n are the root statement at n [paper: the degree labels on G − w show N(w)].
  So L(k) is a restatement only at the top; L(3) for n ≥ 5 is implied by the root and not known to imply it.
- Tournaments and 3-uniform hypergraphs: T2 fails there (round 95), and nothing below claims a level that holds
  there. The toggle of section 1 is where "an edge has two ends, each blind to it" enters.

## 3. Refuter: is a statistic a linear function of the deck?

X is deck-linear on a stratum if every integer combination of graphs of the stratum with zero deck has zero X.
T2 and every telescoping argument are deck-linear at fixed edge count m (deg u = m − e(G − u)). Kernel
dimensions of the deck map: n = 6: 4; n = 7: 144; n = 8: 4661 (13 values of m); at fixed degree sequence: none
for n ≤ 7, three one-dimensional kernels at n = 8 (degree sequences d⁴(d+1)⁴, d = 2, 3, 4).

| statistic over pairs or triples | fixed m, n = 6, 7, 8 | fixed degree sequence, n = 8 |
|---|---|---|
| T2 = (adj, degrees, 2-card) | zero | zero |
| Ξ2 = (adj, degrees, codegree) | zero | zero |
| (adj, degrees, codegree, 2-card) | nonzero | nonzero |
| labels (deg, sum of neighbour degrees), or neighbour degree multiset, no 2-card | nonzero | zero |
| labels = walk sequences, with or without 2-card | nonzero | nonzero |
| labels = card types G − u, G − v, with or without 2-card; paired rooted views | nonzero | nonzero |
| T3, and T3 without F, and triangles with degrees | nonzero | zero |

- Exact certificates [script `certs.py`]: n = 7, m = 7, an integer vector on 19 graphs (sum of |coefficients| 52)
  with deck 0, T2 0, Ξ2 0 and T3 ≠ 0 on 58 labels. n = 6: the signed sum over B ⊆ ℤ₆ of C₆ with the edge
  {i, i+1} moved to {i, i+2} for i ∈ B (five classes, coefficients 6, 1, 1, −2, −6) has deck 0, T2 0, Ξ2 0 and
  T3, walk, card and view statistics ≠ 0. The three kernel vectors at n = 8 are exact integers; the other entries
  of the table are mod 2³¹ − 1 with hashed labels ("nonzero" is reliable, "zero" is no evidence for all n).
- n = 9, fixed degree sequence [script `n9b.py`, mod p; enumeration gives 274668 graphs]: see section 6.
- Reading: "nonzero at fixed m" rules out every telescoping or Kelly-sum argument that uses only the cards and
  the edge count. Arguments that are nonlinear in the degree sequence or use the walk vector are not tested.

## 4. Stronger labels at level 2

- **Ξ2 [paper; identity tested on 300 random graphs by `certs.py`; survives section 3].** For e ∈ {0, 1} let
  N_j(d1, d2) = Σ C(codeg(u,v), j) over ordered pairs with adjacency e and degrees d1, d2. Deleting z ∉ {u, v}:
  a common neighbour lowers both degrees and the codegree, a private neighbour one degree. Summing over cards,

      Σ_z N_j^{G−z}(d) = (n − 2 − d1 − d2 + 2e + j) N_j(d) + (d1 + 1 − e − j) N_j(d + e1) + (d2 + 1 − e − j) N_j(d + e2)
                         + (j + 1) [N_{j+1}(d) − N_{j+1}(d + e1) − N_{j+1}(d + e2) + N_{j+1}(d + e1 + e2)].

  The left side is a deck quantity, N_0 is T2 summed over F, and the mixed difference is injective on finitely
  supported functions: induction on j gives all N_j, and binomial moments give the codegree distribution.
  Round 35 Theorem 10 had this for n ≥ 8 under two diameter clauses; here n ≥ 3, no clause. Novelty UNVERIFIED.
  Not a restatement (strongly regular graphs with equal parameters share Ξ2); fails for tournaments at the
  first step, as T2. It is two-walk information and adds nothing on the H1 leaves.
- **General form of the mechanism [paper].** The deck gives the multiset of views V(u,v) = (deg u, rooted type
  of v in G − u) over ordered pairs. A pair statistic is the pairing {V(u,v), V(v,u)}: a symmetric matrix m on
  view types with known row sums, supported on the graph Γ of compatible views. m is determined for all row
  sums iff every component of Γ is a tree or has exactly one cycle, of odd length (a loop counts). For degree
  labels the components are the paths (0,s) − (s,0) − (1,s−1) − (s−1,1) − … with one loop in the middle: this is the
  telescoping. A view-computable symmetric refinement can only be (F, deg u + deg_{G−u} v) [paper], which T2 has.
- **What blocks (adj, type G − u, type G − v, type G − u − v), exactly.** (i) The rule "the label of v in G − u
  is a function of its label in G, adj(u,v) and known labels" fails: the type of G − u − v is not a function of
  (type G − v, type G − u, adj). (ii) With card labels Γ has even cycles; the missing object is the pairing of
  rooted views, i.e. which vertex of the card G − u is the vertex v whose card is G − v: a card map, the wall of
  rounds 45 to 47. (iii) The statistic is refuted as a linear function of the deck even at fixed degree sequence
  (n = 8, exact). With labels (walk vector x_v, R_vv) and R = (t − A)⁻¹ the rule becomes
  x_v^{G−u} = x_v − (R_uv / R_uu) x_u with R_uv² = R_uu R_vv − φ(G−u−v)/φ(G): one unknown series R_uv per pair in
  place of one bit; the pairing is forced only if no third vertex v' satisfies
  2 R_uv (x_v' − x_v)/x_u + R_uu (x_v' − x_v)²/x_u² = R_v'v' − R_vv, a genericity condition with no proof.

## 5. Core: aligned pairs and H1 twists

- For hypomorphic G, H, T2 gives a bijection of pairs preserving adjacency, both degrees and the 2-card type.
  It bears on M = A_G − A_H only if the alignment also matches 2-cards, which is not known. Summed over F it is
  the zero block sum of M on degree classes, weaker than the fold of round 94.
- **Blind statement [paper].** Let K = G^Q be an H1 twist (notation of `r92/h1.md`), R = (t − A)⁻¹. R splits as
  the τ-symmetric part, equal for G and K, plus (t − B)⁻¹ resp. (t − B^Q)⁻¹ on the pairs. If
  (t − B^Q)⁻¹ = ε ∘ (t − B)⁻¹ entrywise with signs ε_jk = ±1 and ε_jj = 1, then the map of pairs that crosses
  {u_j, u_k} to {u_j, u'_k} when ε_jk = −1 preserves adjacency, both walk classes and R_uu, R_vv, R_uv. Every pair
  statistic that is a function of these (degrees, codegree, φ and the walk series of the 2-card and of the
  cards) is then equal for G and K. The condition holds whenever B² = (B^Q)² = c·I, in particular for two
  Hadamard signings of K₄,₄. The part (adjacency, two walk classes) is blind for every Q.
- **Exact example [script `blind.py`].** Pairs j < 8, matching graph K₄,₄, Sylvester signing H (parallel for +,
  crossed for −); a vertex c_j joined to u_j, u'_j with j pendant leaves names the pair; K uses H with rows 0, 1
  swapped. n = 52, 23 walk classes, G ≇ K, and the multisets over pairs of (adjacency, walk and closed-walk
  sequences of both ends, (A^k)_uv for all k < n) coincide. The decks differ (refinement hashes of the cards),
  so this is no statement about hypomorphic pairs; T2 with the 2-card replaced by its refinement hash differs
  too. T2 sees the twist only through the 2-card beyond its spectrum and walks, i.e. through the named system
  (S) of `r92/h1.md`: no new tool on the H1 leaves.

## 6. Lean and open items

| Name | Kind | Content |
|---|---|---|
| `PairCodegDeck` | [stmt] | Ξ2 in the shape of `kelly_adjacent_pair_deck` |
| `pairMoment`, `CardSumIdentity`, `PairMomentBase`, `PairMomentDeck` | [stmt] | N_j; the card-sum identity; base; all moments |
| `mixed_diff_zero`, `recursion_unique`, `binomial_moments_zero` | [local] | the algebra of the induction on j |
| `pairMoment_iso` | [local] | N_j is invariant under isomorphism (any vertex types) |
| `rot_card`, `rot_degree` | [local] | the blind toggle of section 1 |
| `LadderEq`, `LadderAt`, `ladderEq_refl` | [stmt], [local] | the ladder |

**Next obligation (fully quantified, one graph, no hypomorphism): `CardSumIdentity`.** For all n,
G : SimpleGraph (Fin n), e, j, d1, d2: the identity of section 4 with `pairMoment (Recon.card G z)` on the left
(for a fixed pair and j-set W of common neighbours, count the z outside {u, v} ∪ W by adjacency to u and v).
Then `PairMomentDeck` from `pairMoment_iso`, the card bijection, `PairMomentBase` (`kelly_adjacent_pair_deck`
summed over F) and `recursion_unique`; then `PairCodegDeck` by `binomial_moments_zero`. Consumer: a `kelly`
step replacing round 35 Theorem 10; a side result for the core.

N9_PLACEHOLDER
