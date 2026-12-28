# r79 cross-field pass: Combinatorics and Convex/metric geometry

Thinker note, 2026-12-28. **Nothing here is a result.** Every openai/math item is an
"openai/math manuscript, UNVERIFIED"; paths are under `/home/db/repositories/math/preprints/`.
Tags: [ms] = what the manuscript says; [derived] = my own paper argument, not refuter-checked;
[script] = a script showed it; [lean] = compiled locally (statement only unless said).

## 0. Verdict

**No idea from these two fields passes all five filters.** Six mechanisms were run on the
transport step; each fails at a named step (§2). One by-product is recorded as a near miss
with a Lean statement probe (§4): an F₂ "dual graph" whose star at the deleted vertex is
visible in the card. It fails filter 2 (one-card data, symmetric under card automorphisms)
and is listed so that nobody re-derives it as if it were an opening.

The common failure, in one line: every mechanism either (a) needs a positivity, planarity or
thin-interface structure that the pair (G, K) does not have, or (b) produces data that is
canonical in a single card, and such data cannot tell a hypomorph map from a card symmetry
(the r78 lesson, reconfirmed four more times here).

## 1. Manuscripts read

| # | Catalogue | Folder | Read |
|---|---|---|---|
| 1 | 168 KL combinatorial invariance | `Combinatorial-Invariance-of-Kazhdan-Lusztig-Polynomials-September-24-2026/build/` | `01-introduction.tex` whole; `03-dihedral.tex` 160–357 (graph reconstruction theorem and dihedral transport, with proofs) |
| 2 | 173 Seymour second neighbourhood | `A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/build/source/` | `00-introduction.tex` whole; `01-reduction.tex` 1–120 (subset-deficit lemma, proof) |
| 3 | 180 Barnette | `Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/build/paper.tex` | 40–200 (strategy; the cancellation section itself not read) |
| 4 | 087 symmetric Mahler, equality cases | `The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/build/sections/introduction.tex` | 120–215 (proof overview only) |
| 5 | 089 planar L1 embedding | `Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/build/sections/introduction.tex` | 100–200 (construction overview only) |
| 6 | 174 strong thin tree | `The-strong-thin-tree-conjecture-September-23-2026/build/source/sections/fixedpoint.tex` | 1–75 (Brouwer via subdivision; opening only) |

Proof level: 1 and 2. Strategy level only: 3–6. Opened by grep and dropped: 172 (Euclidean
Ramsey; its "synchronization" is about path weights, not maps).

## 2. Mechanisms and where each fails

Notation used below. H = G − v, N = N_G(v), d = |N|. For X ∈ {G, K} the **rebuild family**
is R_v(X) = {T ⊆ V(H), |T| = d : H +_T ≅ X} (H +_T = H plus a new vertex joined to T). A
**door** at v into X is an isomorphism g : G − v → X − w. For a bijection φ : V(G) → V(K)
its mismatch graph is the set of pairs where adjacency differs.

### 2.1 KL invariance: transported schedule and reciprocal squeeze (ms 1)
- [ms] Mechanism. An unlabelled isomorphism ι preserves (i) a richer relation that is the
  closure of the visible one under a rule stated in the abstract structure (all reflection
  edges from covers, by a six-vertex four-layer rule), and (ii) every rank-two (dihedral)
  sub-interval. Labels are **not** transported. The labels of the second system are used
  only to *order* the first ("transported schedule"); this gives a one-sided bound per edge.
  The bounds multiply to a product of nonnegative unitriangular matrices; running the
  argument in both directions (reciprocity) forces every bound to be an equality.
- Field-neutral: do not make the map structured; transport only small-rank pieces, get an
  inequality in each direction, and let positivity turn two inequalities into structure.
- [derived] Run. Small-rank pieces are transported here too (anything inside one card). The
  squeeze needs a quantity Q(G; K) with Q(G; K) ≤ Q(G; G) by local transport and the reverse
  by symmetry, plus termwise positivity. The only two-sided quantity available is the
  spanning-subgraph count vector s(F, ·), F on n vertices. It satisfies
  s(F, G) = s(F, K) for disconnected F (Kocay, r53) and carries **no sign** on connected F:
  the inclusion–exclusion that would compare top terms alternates (O7 in
  `options_combinatorial.md`). **Failing step:** "the product of elementary matrices has
  nonnegative entries and unit diagonal". There is no grading in which a card map gives an
  inclusion I ⊆ f·J. Also the mechanism transfers verbatim to tournaments, so filter 1 fails.
- The closure-rule half ("ι preserves more than it seems") is vacuous here: a card map
  preserves every card-definable relation already, and N(v) is not card-definable.

### 2.2 Seymour: minimal counterexample → uniform set inequality → product extremum (ms 2)
- [ms] Mechanism. Choose a counterexample of minimum order, then minimum arc number. Deleting
  a chosen arc set must create a good vertex; bookkeeping of what that vertex gained and lost
  gives a strict inequality for *every* proper subset. A blow-up cleans it. Then an extremal
  objective over pairs of families in V × V, with a pruning lemma whose cost is charged to
  slack, strictly improves: contradiction.
- [derived] Run. **Failing step: the first one.** Minimality bites only if a smaller or
  sparser object is again an instance. For a non-isomorphic hypomorphic pair (G, K): the
  cards are isomorphic pairs (not instances); G − e and K − e′ are not hypomorphic; the only
  hypomorphism-preserving functor is complementation (`fields_menu.md` §10; cones do not
  work, since the deck of the cone contains G itself). So "delete and re-apply the
  hypothesis" has nothing to re-apply to. The blow-up step fails for the same reason
  (lexicographic products of a hypomorphic pair are not hypomorphic: f_v does not respect
  adjacency to the fibre over v).

### 2.3 Barnette: signed sum over pairs of local-choice systems (ms 3)
- [ms] Mechanism. Existence of a global object (a forest state) from a finite weighted sum
  over *pairs* of local-choice systems, evaluated twice: fixing the second system, bad pairs
  cancel under a cycle reversal; regrouping by the superposition of the two systems, the sum
  factors over cycles and is nonzero by positivity of a circulation.
- [derived] Run. Local-choice systems = doors. A signed sum over bijections φ whose
  nonvanishing means "an isomorphism exists" is Σ_φ Π_pairs [adjacency agrees] = |Iso(G, K)|;
  its expansion is the hom-count inclusion–exclusion with unknown top layer. **Failing
  step:** the second evaluation. The factorisation over superposition cycles uses that states
  are matchings of a *planar* incidence structure (disk identity, Kasteleyn-type phase). Two
  doors g, g′ at v superpose to g′⁻¹g ∈ Aut(G − v), which has no cycle-local weight.
- A parity variant (thin-tree ms 6 uses Brouwer/Sperner): rooms = bijections with star
  mismatch graph, doors = (z, g). [derived] A non-isomorphism has 0 or 1 door (the star has
  ≥ 2 edges, so its centre is unique); an isomorphism has n. **Failing step:** no room has
  exactly two doors, so there is no path to follow, and the two natural involutions fail:
  g ↦ g⁻¹ stays inside G → G doors (it only gives the deck-trivial congruence on involutions
  of card automorphism groups), and g ↦ f_z g⁻¹ f_{σ⁻¹w} on G → K doors does not preserve
  extendability.

### 2.4 Mahler equality cases: zero deficit ⇒ 3-point medians ⇒ classification (ms 4)
- [ms] Mechanism. Equality in a global inequality forces a three-point property (every triple
  has a metric median in the norm with unit ball K°), and a classification theorem
  (Hansen–Lima) turns the three-point property into a recursive global structure.
- Field-neutral: pairwise/triple compatibility + a Helly-type classification ⇒ global object.
- [derived] Run. Let I_z = {φ : φ restricted to G − z is an isomorphism onto K − φ(z)}.
  For n ≥ 3 and z ≠ z′: I_z ∩ I_z′ = Iso(G, K) (all pairs but {z, z′} are checked, the last
  by edge count). The I_z are vertex sets of faces of the QAP polytope conv{P_φ ⊗ P_φ}
  (zero sets of the nonnegative functionals "mismatches off z"), so
  conv I_z ∩ conv I_z′ = conv Iso(G, K). **Failing step:** "equality forces the 3-point
  property". Pairwise compatibility *is* the conclusion; there is no weaker k-point
  property to feed a classification. Producing two distributions on I_z, I_z′ with equal
  pair marginals is a restatement (filter 3). Relaxing to Sherali–Adams level 2 gives an
  approximate solution with defect O(k/n) from the averaged doors; an approximate solution
  of an infeasible LP is not a solution (this is Prop AV and the order budget K12 again).

### 2.5 Planar L1: charts that agree exactly on thin interfaces (ms 5)
- [ms] Mechanism. A monotone invariant preserved by every local update gives the global
  upper bound for free; local formulas live on charts and are made to agree *exactly* at
  interfaces, which is possible because noncrossing links leave at most two portals.
- [derived] Run. Charts = cards, local formulas = f_z. **Failing step:** the two-portal
  property. The interface of two cards is G − u − v, with n − 2 of n − 1 points; exact
  agreement there is the conclusion (`iso_iff_comp_one`). Thin interfaces exist only below
  3-connectivity (separable graphs, Yang), which is already outside the leaves.
- Metric reading tried: G as a {1,2}-metric (the path metric on the D-leaves). [derived]
  Every {1,2}-valued function is a Katětov function, so one-point extensions are
  unconstrained; isometry extension in an ultrahomogeneous ambient space (Rado graph,
  Euclidean Gram frame) is a restatement and uses no finiteness, so it would also "work"
  for infinite graphs. Dead on filter 1.

### 2.6 Equality case of Minkowski's determinant inequality (direction from the brief)
- [derived] For PD X, Y with det X = det Y: det((X + Y)/2) ≥ det X, equality iff X = Y. With
  X = λ − A_G, Y = λ − A_K relabelled by a door at z, and cospectrality, this collapses to
  ⟨1_T, r 1_N⟩ ≤ ⟨1_N, r 1_N⟩ with r = (λ − A_H)⁻¹, T ∈ R_z(K): Cauchy–Schwarz for the form r,
  since all cospectral rebuild sets have the same r-norm. **Failing step:** no reverse
  inequality. The statement holds verbatim for T ∈ R_z(G) (a card symmetry applied to N), so
  it is one-card walk data (dead, r78).

## 3. Small derived identities (bookkeeping, no claim)

- **Door count.** Let c_v be the multiplicity of the card G − v in the deck. For X ∈ {G, K}:
  #doors at v into X = c_v·|Aut(G − v)|, and #extending doors = |Iso(G, X)|. Hence
  |Aut G| − |Iso(G, K)| = NE_v(K) − NE_v(G) for every v (NE = non-extending doors), and
  |R_v(X)| = c_v·|Aut(G − v)| / |Aut X|. In a counterexample R_v(G) ∩ R_v(K) = ∅.
- **Degree profile.** N and every T ∈ R_v(K) meet each H-degree class in the same number of
  vertices (already in the repo as the pure/half-pure analysis).
- Both are symmetric in G and K or are restatements; neither is an obligation.

## 4. Near miss: the F₂ dual graph (fails filter 2; recorded, not proposed)

Setting: n even, A = A_G invertible over F₂ (equivalently G has an odd number of perfect
matchings; recognisable for n ≥ 3 by Tutte's theorems, UNVERIFIED here). B = A⁻¹ over F₂ is
again symmetric with zero diagonal: the adjacency matrix of a graph G* with (G*)* = G.

[derived], confirmed by [script] on 300 random graphs, n ∈ {6, 8}
(`/tmp/claude-1000/s/425738153279/scratchpad/f2dual.py`, output `300 300 300 300`;
evidence for the encoding only):
1. ker_{F₂} A_{G−z} = {0, B e_z}. So **the card G − z sees N_{G*}(z)**, and every card
   isomorphism f : G − z → K − w maps N_{G*}(z) onto N_{K*}(w).
   Dually, ker B_{−z} = {0, 1_{N_G(z)}}: the dual card G* − z sees the hidden set N_G(z).
2. u ~* v iff A_{G−u−v} is invertible over F₂ iff G − u − v has an odd number of perfect
   matchings (Jacobi). So G* is the "2-card property graph" for Π = odd pm, and unlike the
   codegree typings (O3) it determines G.
3. For T with |T ∩ N*(z)| odd, the rebuild H +_T is F₂-invertible and
   (H +_T)* − z = (G* − z) + (ω bᵀ + b ωᵀ), where b = 1_{N*(z)} and A_H ω = 1_N + 1_T.
   So a card map extends iff it also preserves the dual graph off z (`DualCardCriterion`).

Why it is not an opening.
- **Filter 2 fails.** Items 1–3 are functions of one card, hence invariant under
  Aut(G − z): they hold verbatim with K replaced by G and f by a non-extending card
  automorphism. More sharply, [derived]: *any* relation defined by a property of the 2-card
  G − u − v is preserved by (u, v) ↦ (σu, g(v)) for every door g, so "u ~* v is visible from
  both u and v" puts no constraint on the system (σ, f). The symmetry of B, which looked like
  a two-card tie, is automatic.
- B is a polynomial in A mod 2, so this is walk data mod 2 at one card; it sits beside R4
  (`gauss_sum_char2`) as a per-card object, not as a new invariant.
- **Filter 3.** The hypothesis of `DualCardCriterion` is equivalent to "f extends".
- The only non-restatement form, `DualHypomorphic` (G*, K* hypomorphic), follows from
  G ≅ K, has no proof route, and cannot be tested on a genuine pair (none is known).
- Filter 1, for the record: the steps "odd-order alternating matrices over F₂ are singular"
  and "the inverse of an alternating matrix is alternating" break for tournaments (M + Mᵀ =
  J + I, not alternating); 3-uniform hypergraphs have no bilinear form; infinite graphs have
  no inverse; at n = 2 invertibility is not recognisable (K₂ vs 2K₁).

[lean] Statement probe, **statement only, no proofs**:
`lean/Recon/Scratch/r79_combconvex/dual_card.lean` (imports `Mathlib`, `Recon.Basic`).
Defs: `IsDualOf`, `DualStarTransport`, `DualCardCriterion`, `DualHypomorphic` (all `Prop`).
Command: `cd lean && borg schedule run --label r79combconvex -- lake env lean
Recon/Scratch/r79_combconvex/dual_card.lean` → `finished status=0`, no diagnostics. Control:
a copy with three `#check`s and a deliberate `1 = 2` printed the three `Prop` types and the
expected type-mismatch error, so the compiler was really elaborating.
The first two Props are believed true (paper argument in item 1; about 100–150 lines of
`Matrix.mulVec` over `ZMod 2` plus subtype plumbing). They feed nothing at present.

## 5. Other directions from the brief, checked briefly

| Direction | Outcome |
|---|---|
| Extremal choice (min n, then min rewiring k = \|T ∖ N\|) | k′ ≥ k for a second card only yields a permutation ψ with G Δ ψ(G) inside two stars: Kocay's partial automorphisms (`card_maps_beyond_counts.md` §1.1); no descent, since intermediate rewirings are not hypomorphic |
| Switching / flip chains from G to K | intermediate graphs leave the hypomorphism class; the k = 1 case is the general problem in edge-rotation form |
| Matroid exchange on R_v(G), R_v(K) | no exchange axiom; the families are unions of Aut(H)-orbits with the mass formula of §3 only |
| Absorption | an almost-spanning embedding exists (every door); an absorber is a cyclic shift φ = ĝ∘π, i.e. composition with a partial automorphism (dead, r14/r30/r77) |
| Canonical decompositions stable under deletion (Gallai–Edmonds at A-vertices, Kotzig–Lovász) | card-canonical, so filter 2 fails as in §4; and trivial on dense prime graphs (bicritical or factor-critical) |
| Polynomial method on rebuild sets | the Kelly constraints on 1_T are multilinear of unbounded degree; the quadric part is cospectrality (Wang level-2 / Hadamard blocks, already r66) |
| Helly / convex hulls of door sets | §2.4 |

## 6. What a later pass should not repeat

1. One-card canonical structure, however exotic (F₂ inverse, kernel vectors, matching
   decompositions, resolvent inequalities), cannot separate R_v(G) from R_v(K).
2. Any relation that is a property of the 2-card G − u − v is automatically compatible with
   every system (σ, f). A two-card tie must involve the *identification* of the two cards'
   common part, not a symmetric invariant of it.
3. Squeeze arguments need a sign on the spanning layer; none is known and Kocay's identities
   are sign-free.

Stop: budget reached with no surviving idea. No ledger, gate, desk, git or borg action taken.
