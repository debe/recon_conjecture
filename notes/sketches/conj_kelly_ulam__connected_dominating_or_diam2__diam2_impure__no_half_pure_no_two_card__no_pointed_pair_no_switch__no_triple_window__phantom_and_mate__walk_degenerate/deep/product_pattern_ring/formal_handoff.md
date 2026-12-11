# Formal handoff r25d_1: product-pattern ring residual, F empty

Status: Scratch only. Nothing here is checked; local compilation is a development artifact.

- Draft: `lean/Recon/Scratch/<step>/deep_product_pattern_ring_r25d_1.lean` (namespace `ProductPatternRing`)
- Compile: `cd lean && lake env lean Recon/Scratch/<step>/deep_product_pattern_ring_r25d_1.lean`
- Last output (2026-12-11): no errors, no warnings, exit 0. `#print axioms` (scratchpad copy) for all nine
  theorems: `[propext, Classical.choice, Quot.sound]`. No `sorry`.
- Imports: `Mathlib`, `Recon.Basic`. No checked `Recon.Checked.*` import is used yet.
- Consumer: `PureCoreTarget.PureCoreFixedPointFree` (pure_core_target.lean), via the ring residual of
  arf_card_sums C4.4(c) / C4.10(e). No kernel-checked implication to the consumer exists yet.

## Statements only (elaborate; not theorems)

- `RingSettingFEmpty P K`: binders verbatim from `PureCoreFixedPointFree` (n >= 3, G, tau involutive, no fixed
  point, tau in Aut G, integral H1, rep, M, twist), plus `cut` as in the checked normal form, Q ⊆ M.edgeSet,
  card alignment, `∀ S, Q ≠ cut S`, and a ring R(p,q;e,f) in M given by walks
  `A : Bool → M.Walk a b`, `C : Bool → M.Walk c d`, `E : M.Walk b c`, `F : M.Walk d a`,
  `W s t := (A s).append (E.append ((C t).append F))`, with: side condition `P p q e f`; equal lengths of the
  two A-routes and of the two C-routes; p, q >= 2; both digons `(A true).append (A false).reverse`,
  `(C true).append (C false).reverse` and all four `W s t` are `IsCycle` (this is exactly internal
  disjointness of the six routes); every `W s t` is Q-odd (`Odd ((W s t).edges.toFinset ∩ Q).card`); no Q-odd
  cycle of M is shorter; every Q-odd cycle of that length has the edge set of some `W s t`.
  Conclusion `K n G τ Q suppA suppC e f` (vertex lists of the routes).
- `RingResidualFEmptyAt P := RingSettingFEmpty P (… => False)`;
  `RingResidualFEmpty` (P = True, the requested obligation);
  `RingResidualFEmptyK24` (p = q = 2, e = f = 0; the l = 4 instance, an explicit WEAKENING of the residual).
- Not a weakening: the sign pattern sigma(W_st) = eps x_s y_t is NOT assumed (on paper it follows from (V)).
- `twinDiff τ R`, `RingJointMoments range` (C4.10(a) is `range = fun e f => min e f + 2`),
  `RingWalkProducts` (C4.10(c)); both restricted to p = q = 2 (explicit restriction), in terms of
  `G.adjMatrix ℝ` on `Fin n` (delta · A_G^m · delta = 2 Delta(Abar^m) for F empty).
- `KrylovWindow`, `K24SpectralCore`, `SpectralCoordinates`: graph-free linear algebra, statement only.

## Complete proofs (compile)

- `ringResidual_K24_of_all : RingResidualFEmpty → RingResidualFEmptyK24`.
- `moment_vanish` (C4.10(d) core): positive weights on N distinct nodes, natDegree u ≤ m₀ < N, moments
  `∑ i, ν i * θ i ^ m * u.eval (θ i) = 0` for m ≤ m₀ ⟹ u = 0.
- `moment_window`: uA, uC ≠ 0 and joint moments vanish up to m₀ < N ⟹ m₀ < natDegree uA + natDegree uC.
- `no_point_mass_moments` (C4.10(e), r = N − 1): Σν = w, Σνθ = wθ₀, Σνθ² = wθ₀² impossible for positive ν
  on ≥ 2 distinct nodes.
- `dual_vandermonde`: x ≠ 0 with `∑ i, θ i ^ k * x i = 0` for k < κ ⟹ ∃ u ≠ 0, natDegree u + κ + 1 ≤ N,
  `u.eval (θ i) = x i * ∏ j ∈ univ.erase i, (θ i - θ j)` (Mathlib `Lagrange.coeff_eq_sum`).
- `diag_window` (C4.10(d) in an eigenbasis): θ injective, c_i ≠ 0, a, b ≠ 0, walk-blind to depth κA, κC, joint
  moments `∑ i, θ i ^ m * (a i * b i) = 0` for m ≤ m₀ < N ⟹ `κA + κC + m₀ + 2 < 2 * N`.
- `walk_depth_sum` (C4.10(c) core): symmetrized products vanish for i + j ≤ B ⟹ B < κA + κC.
- `k24_diag_core` (C4.10(e), case r = N, complete in eigen-coordinates): N ≥ 3, θ injective, c_i ≠ 0,
  a, b ≠ 0, walk products for i + j + 5 ≤ 2N and joint moments m ≤ 2 ⟹ False. Assembles
  `dual_vandermonde`, `walk_depth_sum`, `diag_window`.
- `k24_diag_core_defect` (C4.10(e), case r = N − 1, complete in eigen-coordinates): r ≥ 2 simple eigenvalues,
  both twin differences blind to depth r − 1, one complementary eigenvector (θv, α, γ), moments
  `∑ i, θ i ^ m * (a i * b i) + θv ^ m * (α * γ) = 0` for m ≤ 2 ⟹ False. Assembles `dual_vandermonde`,
  `no_point_mass_moments`.

## Next obligation (one)

Prove `ProductPatternRing.SpectralCoordinates` (statement compiles; graph-free): for real symmetric B and a
vector e, with r = finrank of the Krylov space W = span {B^k e}: ∃ θ c : Fin r → ℝ and a linear
Φ : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) with θ injective, c_i ≠ 0,
`δ ⬝ᵥ (B ^ k).mulVec e = ∑ i, θ i ^ k * (c i * Φ δ i)` for all δ, k, and
`δ ⬝ᵥ (B ^ m).mulVec δ' = ∑ i, θ i ^ m * (Φ δ i * Φ δ' i)` for δ ∈ W. Route: `LinearMap.IsSymmetric`
eigenbasis of B restricted to W; cyclicity of e gives simple eigenvalues and c_i ≠ 0.
With it, `k24_diag_core` gives the case W = V of `K24SpectralCore` (statement only), and one further
eigenvector of V ⊓ Wᗮ gives the case finrank W = N − 1 through `k24_diag_core_defect`;
`walk_depth_sum` excludes finrank W < N − 1. `KrylovWindow` (statement only) is the general-m₀ form of
the case W = V.

## Remaining unformalized graph dependencies (not assumed anywhere)

1. `RingJointMoments (fun e f => min e f + 2)` and `RingWalkProducts`: need Lemma X (hom-count difference of
   G and twist Q on unicyclic/theta test graphs) on top of checked `kelly_hom_count`. Paper only.
2. H1 ⟹ `∃ k, twinDiff ⬝ᵥ (A_G ^ k).mulVec 1 ≠ 0` (integral H1 applied to the tau-symmetric vector twinDiff;
   a degree-class sum ≠ 0 is the k = 1 case). Not written in Lean.
3. finrank of the tau-symmetric subspace = n / 2 (F empty) and its A_G-invariance.

## Window plan (O4.1), in Lean terms

For R(2,2;e,f), r = N: `walk_depth_sum` gives κA + κC ≥ 2N − 4 − e − f and `diag_window` gives
κA + κC + m₀ + 2 < 2N, a contradiction iff m₀ ≥ e + f + 2. C4.10(a) supplies m₀ = min e f + 2. The candidate
that closes the case is `RingJointMoments (fun e f => e + f + 2)`: OPEN, and probably needs correction
terms from longer Q-odd cycles for m > min e f + 2 (state those terms before attacking). For r < N and for
p or q > 2 there is no paper route; `RingResidualFEmpty` beyond p = q = 2 has no formal chain yet.
