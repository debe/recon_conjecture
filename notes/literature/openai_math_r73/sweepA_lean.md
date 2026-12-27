# Sweep A (r73): the openai/math Lean library `lean/OAI` against the transport wall

Librarian sweep, 2026-12-27. Read-only survey of `/home/db/repositories/math` (HEAD `0364b3e06d`,
update of 12-25). **Nothing here is checked, and nothing is claimed for the wall.**
Paths are relative to `/home/db/repositories/math/lean/OAI/`.

Tags: [lean] read in source; [tex] read in `preprints/<dir>/build/sections/*.tex`; [probe] compiled locally.

## 0. Provenance and porting risk

- The OAI toolchain is `leanprover/lean4:v4.34.1`, with Mathlib pinned at `d13f23b7…`. Ours is
  v4.36.0 / Mathlib v4.36. All OAI files are model-written. It is a read-only reference: never
  import it.
- **What changed since the 12-12 survey** (`git show --stat` of the 12-14/19/25 merges): in
  Combinatorics only `WeakComposition.lean`; the rest is number theory, algebraic geometry and ring
  theory (BSD, Sha, Beal, blow-ups). So the graph library is the 12-12 one; this sweep reads it in
  depth, beyond the `ParityLifts/LiftCounts` file flagged then.
- **Porting risk is low for the self-contained lemmas, high for the families.**
  - [probe] `lean/Recon/Scratch/oai_r73_sweepA/probe.lean` compiles verbatim under v4.36, with
    axioms `propext, Classical.choice, Quot.sound`. It holds:
    `color_indicator_mem_of_separation`, `binary_alternative` and the `walkSum`/`exact_of_closed_zero` block.
  - Every API it uses exists in our Mathlib: `Submodule.exists_dual_map_eq_bot_of_notMem`
    (`Mathlib/LinearAlgebra/Dual/Lemmas.lean:350`), `CharTwo.add_self_eq_zero`
    (`Mathlib/Algebra/CharP/Two.lean:116`), `Subalgebra.prod_mem`
    (`Mathlib/Algebra/Algebra/Subalgebra/Basic.lean:189`), and `push Not` (`Mathlib/Tactic/Push`).
  - The families cannot be lifted as they stand. VariableWL, ParityLifts and WLIdentification each
    define their own `Graph` structure, use universe-polymorphic nested colour types (`Color k s`),
    carry long import chains, and use `local instance`/`attribute`, which our gate forbids in proof
    files. A port must be a restatement on `SimpleGraph (Fin n)` in our style.

## 1. Ranked findings

### F1. Test algebra + finite interpolation: count ties ⇒ colour-histogram ties (Dvořák direction)

- **Where.** `Combinatorics/ParityLifts/`:
  - `Interpolation.lean:13` `color_indicator_mem_of_separation` [lean, probe]; `:49`
    `count_map_as_sum`; `:78` `testSpan_replacementSum`; `:116` `testSpan_jointReplacementSum`
  - `TestAlgebra.lean:104` `testSpan`, `:137` `testSpan_mul`, `:156` `testAlgebra`;
    `RootedTests.lean:15` `RootedTest`
  - `ColorSpan.lean:109` `joint_indicator_mem`, `:142` `separate_indicator_mem`,
    `:200` `histograms_eq_of_tests`, `:213` `no_choice_equivalent`
- **Statement** (exact, Interpolation:13):
  `(A : Subalgebra ℚ (X → ℚ)) (c : X → D) (hsep : ∀ x y, c x ≠ c y → ∃ f ∈ A, (∀ z w, c z = c w → f z = f w) ∧ f x ≠ f y) (d : D) : (fun x => if c x = d then (1:ℚ) else 0) ∈ A`.
  - `histograms_eq_of_tests`: if every colour indicator lies in `testSpan G H k t`, and every
    rooted test has equal summed counts over the two index families, then the colour histograms
    agree.
  - Paper form, lem. hom-implies-wl [tex, `Parity-lifts-…-September-25-2026`, §2]: equal
    hom(F, ·) for all F of bag size ≤ t ⇒ k-WL equivalent.
- **Mapping.**
  - Interpolation:13 is the general Subalgebra form of our Lagrange helper `prod_mem_span`
    (`r60_colhagos_ind.lean:156`, copied into `r63_bigsep`/`r65_avg`).
  - The test algebra realises the WL update as operations on rooted counts:
    - gluing at roots gives products;
    - summing a root gives the replacement sum.

    It is the formal counterpart of our `rh`/`pend`/`wedge` rooted-count calculus (`r71_odd.lean:20-385`).
- **Bearing on the wall: none.** The interpolation glues |Y| rooted tests at the roots, so pattern
  order grows with colours and rounds: the order budget K12 (Kelly ties only ≤ n − 1 vertices).
  - Under H1 the target statement is "hypomorphic ⇒ C³-equivalent" (fields_menu §1.1, W2b).
    F1 formalises why counting alone cannot reach it, and it does not supply the spanning layer.
- **Cost.** Interpolation:13 costs 0 (compiled verbatim, 35 lines). The test algebra is about 600
  lines plus the RankedTree/bag-tree machinery (`RankedTrees.lean`, `Rerooting.lean`), which is
  high.
- **Verdict.**
  - Port Interpolation:13 when the next file needs class indicators from a separating algebra.
    It replaces `prod_mem_span` and its bookkeeping.
  - Cite the rest.

### F2. ZMod 2 walk sums and the generic coboundary criterion

- **Where.** `Computability/WLIdentification/LocalImages.lean` [lean, probe]: `:116` `walkSum`,
  `:149` `exact_of_closed_zero`, `:171` `walkSum_of_exact`, `walkSum_add`, `walkSum_smul`.
- **Statement** (`:149`): for any `G : SimpleGraph V` (no finiteness, no connectedness),
  `(m : V → V → ZMod 2) (hm : ∀ u v, G.Adj u v → m u v = m v u) (hc : ∀ u (p : G.Walk u u), walkSum m p = 0) : ∃ s : V → ZMod 2, ∀ u v, G.Adj u v → m u v = s u + s v`.
  The root of each component is `(G.connectedComponentMk v).out`.
- **Mapping.**
  - This is the 𝔽₂-additive form of our `cut_iff_cycles_even` (`r67_toral.lean:4498`; and in
    `r67_span`/`r65_avg`).
  - Ours is tied to `MG G τ` and `CUTS`, and uses ±1 products over cycles (`dp`, `IsCycle`).
  - Theirs works on closed walks, is additive, and is linear in m (`walkSum_add`/`_smul`).
- **Bearing on the wall.** None directly. It only matters if a future argument must be
  𝔽₂-*linear* in Q, for example:
  - line R4 `gauss_sum_char2`;
  - fields_menu §6.1, chain-level gluing of card maps over 𝔽₂;
  - an F₂-rank statement rank[δ | Q] = rank δ.

  Our sign form is not linear.
- **Cost.** 0 (compiled verbatim, 60 lines). A bridge `CUTS ↔ ∃ s` would need roughly 40 more lines.
- **Verdict.** Port on demand, for a consumer that needs linearity. Otherwise cite.

### F3. Parity-lift hom counts: per-projection affine dichotomy and 𝔽₂ duality

- **Where.** `Combinatorics/ParityLifts/`: `Model.lean:92` `Tag`, `:103` `liftGraph`;
  `LiftCounts.lean:75` `homogeneousTranslate`, `:134` `homCount`, `:138` `homCount_lift`,
  `:146` `homCount_lift_le`, `:162` `homCount_lift_strict_iff`, `:236` `binary_alternative`
  [lean, probe]; `Witnesses.lean:96` `homCount_lift_strict_iff_witness`;
  `WeightedDual.lean:153` `WeightedWitness`.
- **Statement.**
  - `homCount_lift_le`: `homCount F (liftGraph T G τ b) ≤ homCount F (liftGraph T G τ 0)`.
  - The `_strict_iff` form: strict iff `∃ φ : F →g G, ¬ Nonempty (Solutions T G F τ φ b)`.
  - `binary_alternative`: `(¬ ∃ z, L z = c) ↔ ∃ f : H →ₗ[ZMod 2] ZMod 2, (∀ z, f (L z) = 0) ∧ f c = 1`.
  - Paper lem. lift-duality [tex §3]: the dual certificate (s, r) of eq:dual.
- **Mapping.**
  - These are CFI tag lifts: each vertex gets an even/odd vector over its neighbour set, not the
    matching twist `TW G τ Q`.
  - The proof pattern carries over to 2-lifts: hom(F, lift_σ) = Σ_φ |Sol(φ*σ)|, where each Sol
    is a coset of one kernel, so it has size 0 or 2^{c(F)}.
  - Our signed closed-walk ties are the case F = cycle.
- **Bearing on the wall.** Dead, as fields_menu §1.2 and K9/K12 already record. The monotone
  comparison needs an untwisted reference lift, but G itself is not the zero lift of M_τ, and
  neither side is deck-visible as such.
- **Cost.**
  - `binary_alternative`: 0 (compiled).
  - A 2-lift `homCount` dichotomy on our `TW`: about 250 lines. A cover type with fixed points
    would be needed, since our TW lives on `Fin n`.
- **Verdict.** Cite. Port `binary_alternative` only for an F₂-rank consumer, alongside F2.

### F4. k-WL refinement and the bijective pebble game (VariableWL)

- **Where.** `Combinatorics/VariableWL/Model.lean:84` `Color`, `:88` `color`, `:95` `histogram`,
  `:98` `Equivalent`; `Refinement.lean:22` `color_iso`, `:51` `equivalent_of_iso`, `:94`
  `iso_of_equivalent_large`, `:209` `exists_stable_round`, `:282` `equivalent_iff_bounded_round`,
  `:704` `Game.equivalent_iff_winning`, `:789` `wl_iff_announced_strategy`. Variants:
  `ParityLifts/Model.lean:139-186` (joint/separate) and `Computability/WLIdentification/Model.lean:42-51`
  (`Identifies`, `WLdim`).
- **Statement** (`:704`):
  `(hk : 2 ≤ k) (hG : 0 < G.order) : Equivalent G H k ↔ Winning (fun _ : Fin (k+1) => none)`.
  That is, folklore k-WL equivalence holds iff Duplicator wins the bijective (k+1)-pebble game.
  - `:94`: k ≥ |V(G)| makes equivalence equal to isomorphism.
- **Mapping.**
  - This is the formal home for fields_menu W2 consequences 1–2: under H1, 2-WL identifies G and
    separates it from K when Q is not a cut.
  - Our `CRS`/`CR`/`CRp` (`r71_odd.lean:926-1100`) are 1-WL only, seeded and matrix-weighted.
    Our `crs_orbit` and `crs_psi` are the "automorphisms preserve colours" part of `color_iso`.
- **Bearing on the wall.** None: separation is solved and transport is the problem
  (fields_menu §0).
- **Cost.**
  - Reading: high (about 800 lines plus the `Affine`/`Game` imports, and their own `Graph` structure).
  - Restating `Color`/`Equivalent` on `SimpleGraph (Fin n)`: about 150 lines.
  - The pebble-game equivalence: about 600 more.
- **Verdict.** Cite. Port only when a C^k statement acquires a consumer. None exists today.

### F5. CFI mates and the "non-wrapping ⇒ locally exact" mechanism (WLIdentification)

- **Where.** `Computability/WLIdentification/`: `MateReconstruction.lean:462`
  `graph_arbitrary_mate`, `:301` `tagged_arbitrary_mate`, `:114` `private_leaf_reconstruction`;
  `GlobalSolvability.lean:15` `exists_cuts`, `:319` `nonwrapping_exact`; `CycleSums.lean:129`
  `cycle_lifting`.
- **Statements.**
  - `graph_arbitrary_mate` (`:462`): `(hk : 2 ≤ k) (hbound : ∀ b, card (D.Piece 0 b) ≤ k) (h : Equivalent k (D.graph 0) H) : ∃ β, Isomorphic H (D.graph β)`.
    Every k-WL mate of an affine-block graph is one of its 𝔽₂-shifts.
  - `nonwrapping_exact` (`:319`): on a support U that is not `Wrapping`, the corner marker is a
    coboundary. Proof: `exact_of_closed_zero`.
  - `exists_cuts` (`:15`): a support with < n blocks misses some middle link on every wire.
  - `cycle_lifting` (`:129`): on a cyclic chain of fibres, if every closed section sums to 0,
    then `g i u v = Y i u + Y (i+1) v`.
- **Mapping.**
  - `graph_arbitrary_mate` is their analogue of our alignment step: an aligned hypomorph is
    K = G^Q. We already have it, and the mate theorem adds nothing to it.
  - `nonwrapping_exact` + `exists_cuts` are the formal CFI blindness. Small supports never wrap
    the twist, so local exactness is automatic and says nothing.
  - Our deck differs in kind. Every non-spanning cycle of M_τ lies in some card, so wrapping
    supports exist. What fails is moving the card isomorphisms (rounds 68–71:
    `card_map_dichotomy`, `TransportTarget`, `OddSplitTarget`).
- **Bearing on the wall.** It is a filter, not a tool. Any route whose local data are
  "consistency on supports smaller than the shortest wrap" is CFI-blind. ✔ Every recorded kill
  agrees.
- **Cost.** Very high (67 files of hardness gadgets). `cycle_lifting` alone is about 130 lines.
- **Verdict.** Cite as the formal CFI-blindness control. Irrelevant for porting.

### F6. Coboundary expanders (𝔽₂ simplicial cochains; Garland-type local corrections)

- **Where.** `Combinatorics/Coboundary/`: `Complex.lean:19` `Complex`, `:48` `Cochain`, `:60`
  `coboundary`, `:64` `coboundaries`, `:86` `MainStatement`, `:240`
  `cocycle_mem_coboundaries_of_expansion`; `Expansion.lean:110` `linkCorrection_of_links`, `:592`
  `local_global_difference`, `:603` `nearMinimal_repair_step`; `Chains.lean:192`
  `boundary_exact_of_cone`. Paper `Bounded-degree-coboundary-expanders-…-September-24-2026`,
  doc `lean/docs/177.md`.
- **Statement.** `MainStatement`: for each d ≥ 3 there are D and ε > 0 and complexes X m (pure,
  connected, vertex counts → ∞, top degree ≤ D) with
  `ε·dist(f, B^i) ≤ ‖δf‖` for every i < d and every f ∈ C^i(X m; 𝔽₂).
  - `linkCorrection_of_links`: if each link (a face s with |s| ≤ r) admits a local correction b
    with `‖f + δb‖_link ≤ C·‖δf‖_link`, then the global `LinkCorrection` holds.
- **Mapping.**
  - The shape "locally a coboundary ⇒ globally" is right, but every ingredient is different:
    - their local pieces are *links of faces* in complexes of dimension ≥ 2, with quantitative norms;
    - our Q is a 1-cochain on a graph. Every 1-cochain of M_τ is a cocycle (there are no
      triangles in the 1-complex), so expansion in degree 1 is vacuous. H¹(M_τ) ≠ 0 in general,
      and the question is about one class;
    - our local pieces are vertex-deleted subgraphs, known only up to isomorphism.
- **Bearing on the wall.** None. Garland's method needs H¹ of the links to vanish and gives
  vanishing of global H¹. We need a specific class to vanish, given transported data.
- **Cost.** About 11k lines. Not portable in any useful piece.
- **Verdict.** Irrelevant. At most a framing citation.

### F7. Minor items (cite or ignore)

- `Combinatorics/MatchingPSD/Involutions.lean:70` `simultaneous_sign_eigenvector`: a commuting
  family of involutions on a real space that preserves W ≠ 0 has a common ±1 eigenvector in W.
  - Standard; Mathlib-level.
  - Possible use: the dihedral card-map algebra (τ plus a card involution ζ, round 69
    `residual_dichotomy`). There it gives a common sign eigenvector of τ and ζ on the walk span.
  - No consumer yet. Verdict: cite; port in about 60 lines if one appears.
- `Combinatorics/Sidorenko/Basic.lean:25` `homCount` (`Nat.card (F →g G)`), and
  `ParityLifts/LiftCounts.lean:134` (`Fintype.card`).
  - Duplicates of our hom-count conventions. Only the definition differs. Ignore.
- `Combinatorics/TriangleRemoval/Spectral/{ClosedWalkPattern,CountClosedWalk}.lean`: asymptotic
  embedding bounds, `bridge_count_closedWalk` (a bridge is crossed ≥ 2 times). Ignore.
- `Topology/CoarseAssembly/CocyclePathLifting.lean:89` `closed_walk_lift` (Rips graphs). Ignore.
- Not relevant to the core (headers or statements checked): `GraphSpectrum` (Colin de Verdière
  μ); `Graphs/Coverage` (`exists_crossing_cut`, probabilistic); `StableGraphs`,
  `SecondNeighborhood`, `Chromatic`, `Hamiltonian`, `PerfectMatching`, `MatchingCount`,
  `Sidorenko` (bilinear-form discriminants); `LinearAlgebra/Hadamard` (complex 6×6);
  `RepresentationTheory/{GraphModels,PartialPermutation}` (von Neumann bundles; Thorp shuffle);
  `GroupTheory/GroupCohomology`; `AlgebraicTopology/IntegralHomology/{MayerVietoris,GraphCover}`
  (singular homology; ℂ-linear graphs); `Logic/Equiv` (16 lines); `ModelTheory`.
- Library-wide greps found **no** declarations for any of: reconstruction, hypomorphism, deck
  or Kelly in our sense; signed adjacency or switching classes; Lovász-type hom/inj inversion;
  partial automorphisms of graphs.
  - The grep for `reconstruct|hypomorph|deck|Kelly` hit only `Hierarchy/` (machine encodings)
    and trace/channel reconstruction.

## 2. Typed first obligations (only where a consumer exists)

The sweep found no OAI result that bears on `TransportTarget` / `OddSplitTarget` /
`MirrorTarget` / `RoomTarget66`. So no root is proposed (the side-class and fields-menu rules
apply). Two API obligations have a concrete consumer *if* the next round goes 𝔽₂-linear
(fields_menu §6.1 or R4):

- **O-F2 (bridge, G-only).** Package our cut criterion in 𝔽₂-linear form:
  `∀ G τ Q, (Q ⊆ (MG G τ).edgeSet) → ((∃ S, Q = CUTS G τ S) ↔ ∃ s : Fin n → ZMod 2, ∀ a b, (MG G τ).Adj a b → (if s(a,b) ∈ Q then 1 else 0) = s a + s b)`.
  - Proof: `cut_iff_cycles_even` with `exact_of_closed_zero`/`walkSum_of_exact` from the probe.
  - Consumer: any F₂-rank statement rank[δ | Q] = rank δ.
- **O-F1 (API swap).** Replace `prod_mem_span` with `color_indicator_mem_of_separation` the next
  time class indicators are extracted from a separating set of functions.
  - It is a tactic-level helper, not a root.

Neither is a step on the wall.

## 3. Bottom line

- Sorting rule (fields_menu §0): separation is solved and transport is the problem. The
  openai/math graph library is entirely on the separation side, and formalises it well: WL ⇔
  pebble games (F4), bounded-treewidth counts ⇒ WL (F1), CFI lift dichotomies and 𝔽₂ duality (F3),
  and the CFI-blindness mechanism (F5).
- Nothing in it moves deck data past order n − 1, and nothing uses card isomorphisms as maps.
- The 12-12 memory verdict stands, with one refinement. Three generic lemmas
  (Interpolation:13, LiftCounts:236 and the LocalImages:116-191 block) are portable verbatim, and
  are compiled at `lean/Recon/Scratch/oai_r73_sweepA/probe.lean`.
- No field from this library needs to be added to the menu.
