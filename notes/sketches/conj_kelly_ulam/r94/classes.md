# r94 classes: the fold of M = A_G − A_H over arbitrary walk classes

Status: sketch plus local compiles. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch, axioms `propext, Classical.choice, Quot.sound`, no placeholder; [stmt] a Prop that
elaborates, not a theorem; [paper] argument of this sitting, not formalized; [unverified] not reread or not derived.

Setting. G, H aligned nonisomorphic hypomorphs on `Fin n`, n ≥ 14 (`Recon.BR1.Pair`), M = `dM G H`, x = `xs G`. Walk
classes C_1..C_r with values ξ_k, sizes m_k, D = number of degrees, **κ = n − r** (total excess Σ(m_k − 1)).
Fold M̄_kl = Σ_{i∈C_k, j∈C_l} M_ij (`blk G H a η`); row-block sums R_il = Σ_{j∈C_l} M_ij.

## 0. Files and commands

`lean/Recon/Scratch/r94_classes/` (gitignored). From `lean/`:
`borg schedule run --label r94-classes -- sh Recon/Scratch/r94_classes/lc.sh <File> [olean]`, order `Fold olean`,
`Twin olean`, `Mid`, `Heavy`, `Next`. `lc.sh` reads `BR1Lib` (`r93_br1/olib`), `PoleLib.PoleK` (`r93_br1_pole/olib`),
`BR1End.{Rows,Window,QEnd}` (`r93_br1_end/olib`), all read only; own oleans in `r94_classes/olib/ClsLib`.
Last ordered run (2 Jan 2027): five files, exit 0, 0 errors, no `sorryAx`; every `#print axioms` gives the three standard
axioms. Proof compilation for everything except `Next.lean` (two candidate Props, statement only).

| File (lines) | Content | State |
|---|---|---|
| `Fold.lean` (424) | `fold_alg`, `class_edges`, `recip_class`, `p_ge_classes`, `fold_vanish` | [local] |
| `Twin.lean` (135) | `TwinClasses`, `twin_const`, `twin_dM_zero`, `twin_many`, `twin_many_class` | [local] |
| `Mid.lean` (303) | `blk`, `blk_moment`, `low_moments`, `nontrivial_count`, **`single_blk_zero`**, **`fold_vanish2`**, **`twin_mid`**, **`twin_mid_class`**, `twin_rank` | [local] |
| `Heavy.lean` (156) | `wl_count_w`, `fold_A_n`, **`window_heavy`**, `window_one_heavy` (abstract quotient) | [local] |
| `Next.lean` (39) | `OneTwinClassStatement`, `RigidityTwin` | [stmt] |

## 1. What survives for arbitrary class sizes

Base (`r93_br1/Base.lean`) needs no distinctness; `pow_form`, `deg_balance`, `prof_pairing`, `tree_total`, `hom_weighted`,
`pair_ker_wc` hold for every `Pair`. New here, all for `hP : Pair G H` only:

- **Merged reciprocal identity, any multiplicities** [local]. `fold_alg` (any infinite field, no symmetry, no char
  condition): if the edge polynomial Σ m_ij x_i x_j Π_{l≠i,j}(1 + x_l c) vanishes for all c, then for every class
  {i : x_i = ξ}: Σ_{i,j in the class} m_ij = 0 and Σ_{i in, j out} (m_ij + m_ji) x_j/(ξ − x_j) = 0. Proof: multiply by
  Π_{values v}(1 + vc)² / Π_l(1 + x_l c); value and first derivative at c = −1/ξ. No derivative of order m_k is needed.
  - `class_edges hP a : ∑ i, ∑ j, (if xs G i = xs G a ∧ xs G j = xs G a then dM G H i j else 0) = 0` ((D): M̄_kk = 0).
  - `recip_class hP a : ∑ i, ∑ j, (if xs G i = xs G a ∧ xs G j ≠ xs G a then (dM G H i j : ℝ*) / (xs G a - xs G j) else 0) = 0`
    ((S) for every folded row; `recip_off`, `pair_entry`, `recip_merged` of r93 are the case of one pair).
- **Budget n against r nodes** [local]. `p_ge_classes hP p (hpn : p < n) (hv : ∃ a, ∑ i, (if xs G i = xs G a then mxp G H p i
  else 0) ≠ 0) : n + D ≤ p + r`. So the first fold defect has p̄ ≥ κ + D (`p_ge1` is κ = 1). Uses `pow_form`,
  `deg_balance`, `sign_test_classes` on the r class nodes.
- **Vanishing fold** [local]. `fold_vanish2 hP (hr : 2 * r ≤ n + 2 * D) a b : blk G H a (xs G b) = 0`. Two steps:
  (a) `single_blk_zero`: a vertex alone in its class has row weight ≤ n − 1, and a nonzero folded row has weight
  ≥ 2(n + D − r) (`weight_test`); (b) a nontrivial class then meets only nontrivial classes, at most n − r − 1 others
  (`nontrivial_count`), fewer than its n + D − r vanishing moments (Vandermonde). (b) needs (a) only for the columns
  of single vertices; its own count holds for every r.
  r92 had (BR): 2r ≤ n + 1. In the discrete case r = n this is "n ≤ 2D".
- Unchanged, by regrouping only [paper]: power sums Σ M̄_kl ξ_kᵃ ξ_lᵇ = 0 (a + b < n); the profile pairing
  Σ ξ_k U_k M̄_kl ξ_l V_l = 0 **for class-constant common U, V only**. Tree profiles are constant on the cells of the
  coarsest equitable partition, not on walk classes, so for general classes the pairing sees the row-block sums R,
  not M̄. Not available in any row of a nontrivial class: (3), power sums and `p_ge` for single rows (swap model, r93).

Restatement check. M̄ = 0 is necessary for H ≅ G under alignment (an isomorphism preserves x) and not sufficient
(§3), so `fold_vanish2` is not the conjecture on its range. Tournaments: every input is weighted Kelly with A symmetric.

## 2. All walk classes are twin classes

`TwinClasses G`: walk-equal distinct vertices are twins (adjacent or not), any number and size of classes.

- **The fold is faithful** [local]. `twin_const`: adjacency is constant on each block C_k × C_l (off the diagonal).
  So every block of M has one sign, |M̄_kl| = number of changed pairs in the block, and
  `twin_dM_zero hT (hfold : ∀ a b, block sum = 0) a b : dM G H a b = 0`. Under alignment H ≅ G iff H = G here.
- **Class, many twins** [local]. `twin_mid hP hT (hr : 2 * r ≤ n + 2 * D) : False`, and
  `twin_mid_class : ClassReconstructible (fun n G => 14 ≤ n ∧ ∀ w, (walk recursion) → (walk-equal ⇒ twins) ∧
  ∃ R : Finset (Fin n), (∀ i, ∃ j ∈ R, ∀ k, w k i = w k j) ∧ 2 * R.card ≤ n + 2 * (univ.image G.degree).card)`.
  In words: n ≤ 2κ + 2D. Nonempty (K_{1,2,3,4,5}; Q[2K₁] for Q with distinct walk sequences). Not a restatement
  (G-only hypothesis). A gate version should write the degree with `ncard`. Literature: no general theorem on twins
  found in one search, UNVERIFIED.
- **Full walk rank** [local]. `twin_rank hP hT (hfull : every integer f ⊥ all walk vectors has zero sum on each walk
  class) : False`. No budget: rows of M are ⊥ walk vectors of every length. With classes of size ≤ 2 this is integral
  H1 for the product of the twin swaps with an empty matching graph, so it is presumably inside checked H1 classes
  [unverified which]; with a class of size ≥ 3 it is new and on the noH1 side (§3).
- **What is left:** κ ≤ (n − 2D − 1)/2 and walk-corank ≥ 1 on the quotient. So the count works for many twins, not
  for few: "at most k twin pairs, n ≥ f(k)" is the wrong direction for counting and needs the pole-form rerun.

**The rerun on the weighted quotient** (r nodes, weights |M̄_kl| ≤ m_k m_l, budget n = r + κ):
- Gains, formal: p̄ ≥ κ + D (`p_ge_classes`); (A) becomes `fold_A_n : 3 n ≤ 2 m̄ + 3 q + 1`, i.e.
  m̄ + 3ē + 3κ ≤ 3q + 1 [local, abstract; `lam_q` of r93 never used `card ι + 1 = n`].
- Loss, formal: a row of a light node has support ≥ 2·wl − κ (`wl_count_w`). A row of a class of size m_k loses a
  factor m_k (support ≥ 2·wl/m_k − κ) [paper]: heavy rows are useless for counting, as rows a, b were in r93.
- **The ending closes at once for κ ≥ 2** [local, abstract]. `window_heavy`: `WRow` rows with s ≥ 2, (3), q ≤ p,
  q ≤ 2s + 1, (A) for n = card ι + Σ c, |M i j| ≤ (1 + c i)(1 + c j), **one light end row e** (c e = 0, at most one
  support node on one side), and 2 ≤ Σ c give `False`: 2(p + s − 1) ≤ m̄ − 1 + κ against m̄ + 3κ ≤ 3q + 1 forces
  2κ ≤ 3. `window_one_heavy`: with one heavy node the light end row exists. So for one twin class of ≥ 3 vertices
  there is no window W3 and Sections 8–10 are not needed. The hypotheses (`WRow`, moments of v̄, ρ ≠ 0) are **not
  derived** for such a quotient; `fold_zero_q` (pole at 0) was not redone.
- **First step that fails with weights above 2: Lemma 4.2 (`RowSys2Card`, `r93_br1_card`).** Its proof reads a row in
  unit steps and excludes the orders 2p + 2, 2p + 3 by shape; each unit of excess in a row costs one support node and
  adds shapes (one pair: 2p + 5 became 2p + 3, two sittings, 2700 lines). Crude count [paper, unverified]: a light
  changed row gives |T0| ≥ 2p̄ + 3 − κ − κ′ (κ′ heavy nodes), the binary and rational-form steps need
  |T0| > 2(rQ + d) with rQ = p̄ − κ − κ′ − ē + 1, so the crude count suffices when κ + κ′ + 1 + 2ē > 2d; with d = 3 and
  one heavy node: κ ≥ 5. For κ ∈ {2, 3, 4} the shape analysis is needed again.
- **Second blocker: Lemma 3.1 with a twin class** (`no_quadratic` on G[Rᶜ] when the class lies in Rᶜ):
  `RigidityTwin` [stmt, untested, may be false as stated]. The pair case took 3000 lines (`r93_br1_rig`).
- With several heavy nodes the end rows of S̄ can all be heavy; `window_heavy` then has no row to use [open].

**Best next class** [stmt, `Next.lean`]: `OneTwinClassStatement` — n ≥ 20, exactly one nontrivial walk class C, a class
of pairwise twins of any size. |C| = 2 is `twins_class` (r93, local); 2|C| + 2D ≥ n + 2 is inside `twin_mid_class`.
Open: 3 ≤ |C| < (n + 2)/2 − D. Restatement check: G-only hypothesis; H ≅ G iff H = G on this class.

## 3. The vanishing fold in general (M̄ = 0, no twins)

- **Ladder** [paper]. (i) If also R = 0 (every row of M sums to zero on every walk class), then A xᵉ = A′xᵉ for all
  e with no budget, and the same question returns one refinement round deeper (classes of (x, neighbour counts in
  classes)). The ladder ends at a common equitable partition π of G and H with equal quotients; then every tree
  profile is common at every cost and every tree identity is 0 = 0 (r92 §4). (ii) If R ≠ 0, a class-preserving
  relabelling of H with R = 0 is wanted; for one pair this is `one_pair_anti_graph` (r92), in general joint moments of
  the vectors (|N(i) ∩ C_l|)_l over a class cost about μ·r ≥ n: the separation cost of r92 §3, unchanged.
- **Test: no tree-level identity can turn M̄ = 0 into an involution or an isomorphism.** Two nonisomorphic
  srg(25,12,5,6), one vertex deleted (the family of G24; 15 such graphs, literature, UNVERIFIED): walk classes N(v)
  and its complement (12 + 12), r = 2, common equitable partition with quotient [[5,6],[6,6]], M̄ = 0, R = 0 under any
  class-preserving labelling, not isomorphic, classes of size 12, so no involution with these orbits. They are not
  hypomorphic; they pass every tree-profile identity at every cost. What separates them are weighted counts of
  patterns with cycles (`hom_weighted`, F not a tree), which no step of the skeleton uses on the fold.
- **What would be needed, exactly.** (N1) the relabelling of (ii) within budget; (N2) the ladder with a cost bound per
  round; (N3) for aligned hypomorphs with a common equitable partition π and equal quotients: some card map
  G − v → H − v preserves π. (N3) gives H ≅ G by the regular-graph argument (u ~ v iff u is short of one neighbour in
  the cell of v) [paper]. For cells of size ≤ 2 and τ-orbits (N3) is `CardOrbitwiseOn`, the common blocker of the H1
  leaves (round 41); for larger cells it is the same statement with no involution. So the implication asked for is
  **at least as hard as the H1 core**, and the cell-preserving card map, not H1, is the object.
- **Link to the noH1 leaves** [paper; first line is `walk_class_orbit`, r92, local]. Three vertices with equal walk
  sequences exclude every integral-H1 involution (τ would swap each two of them). So a graph with a walk class of
  size ≥ 3 lies on the noH1 side, and graphs with all classes of size ≤ 2 can be on either side. With cells ≤ 2, zero
  R and an equitable G, `twist_of_common_equitable` (r92, local) gives τ ∈ Aut(G) ∩ Aut(H) and a crossing-matching
  twist also without the integral clause: such a noH1 member meets the same twist problem as the H1 leaves.
- W20, CE12: H1 graphs; their mates are twists with M̄ = 0 and R = 0, every statement above is 0 = 0 there, nothing
  is refuted or confirmed. Half-switchings (`half(6)`, `hz(4,8)`): not evaluated.

## 4. Verdict, odds (estimates, not results), next obligations

- Survive for any classes and compile: (D), (S) for folded rows, the budget p̄ ≥ κ + D, the vanishing fold for
  2r ≤ n + 2D. Twin classes: reconstructible for n ≤ 2κ + 2D, and for full walk rank on the classes (local compiles).
- First blocker for few twins: Lemma 4.2 on a weighted quotient (`RowSys2Card` with weight m), then `RigidityTwin`.
- `OneTwinClassStatement` for n ≥ 20 by a port of r93: about 30% (ending free for |C| ≥ 3; card bound 50%,
  rigidity 45%, Sections 5–7 with a node of weight m 60%). All twin classes, any number: under 10% without a way
  to use heavy end rows. General classes through the fold: under 5%; (N3) is the H1 blocker.
- Leaves: no leaf member is known and none is known to have twins (r35: twin-freeness of the leaf undecided). The
  classes here can at most be split off the two noH1 leaves as side classes; the remainder keeps every
  counterexample. Nothing here closes a leaf.

Next formal obligations, in order: (1) `RowSys` count for one node of weight 3 (port of `r93_br1_card/Card.lean`:
`rowsys2_ge` with |M i k| ≤ 3), to decide whether the crude bound 2p̄ + 3 − κ − κ′ can be raised; (2) `RigidityTwin`
for |C| = 3 or a counter-model; (3) derive `WRow` and the moments of v̄ for one heavy node from a pole form
(`poleQ_abs` of r93 with `flat` over a class), then `window_one_heavy` ends the class.
