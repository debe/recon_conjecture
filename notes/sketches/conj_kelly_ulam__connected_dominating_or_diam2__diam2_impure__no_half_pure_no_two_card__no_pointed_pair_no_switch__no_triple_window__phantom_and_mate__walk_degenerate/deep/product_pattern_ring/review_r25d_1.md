# Red-team review r25d_1 (product-pattern ring, F empty)

Reviewer: red team (carrier-deep). Scratch review only. Nothing here is checked.

## Reproduction

- I copied `deep_product_pattern_ring_r25d_1.lean` to the scratchpad and appended `#print axioms` for
  `k24_diag_core`, `k24_diag_core_defect`, `ringResidual_K24_of_all` and `diag_window`. Then I ran
  `lake env lean`. The file compiles with exit 0 and no errors. All four theorems depend only on
  `[propext, Classical.choice, Quot.sound]`. The file contains no `sorry`.
- Imports: `Mathlib` and `Recon.Basic` only. No checked module is used, and no consumer link exists.
  The handoff says the same.

## Statement fidelity (`RingSettingFEmpty`, `RingResidualFEmpty`)

- The binders are verbatim from `PureCoreFixedPointFree`: n >= 3, an involutive tau with no fixed
  point, tau in Aut G, integral H1, rep, M and twist. `cut` is taken verbatim from the checked normal
  form. Q ⊆ M.edgeSet, identical card alignment and `∀ S, Q ≠ cut S` are all present. I found no
  missing binders.
- The ring is encoded as six walks. Two digons being `IsCycle` and all four `W s t` being `IsCycle`
  is equivalent to the six routes of R(p,q;e,f) being internally disjoint. I checked every pair
  of routes: A_s vs C_t, E and F are covered by `W s t`; A_1 vs A_2 by digon D_1; C_1 vs C_2 by
  D_2; E vs F by `W`. Length 0 forces the two ends to coincide, as in C4.4.
- "Minimal Q-odd cycles are exactly the four winding cycles" is encoded as three hypotheses: every
  `W s t` is Q-odd; no Q-odd cycle is shorter; every Q-odd cycle of that length has the edge set of
  some `W s t`. All four W have equal length, because of the length equalities. This is the
  case 𝒵 = 𝒵_0 of C4.4(c)/(d), and it is exactly what the task requests.
- Vacuity: the hypotheses are combinatorially consistent. In K_{2,4} take Q = {a x_1, a x_2}. Then
  every W_st is Q-odd, both digons are Q-even, and Q is not a cut. The only thing that could make
  the setting empty is the absence of an aligned non-cut twist. That is the reconstruction content,
  not a Lean artefact. The checked iso_cut makes every instance a counterexample to the conjecture.
- `RingResidualFEmptyK24` restricts P to p = q = 2, e = f = 0. It is correctly labelled a WEAKENING.
  `ringResidual_K24_of_all` goes in the right direction and is trivial.

## Graph-free lemmas

I checked each lemma by hand against the paper's C4.10(c)–(e). They are correct (and the compiler agrees):
- In `k24_diag_core`, `walk_depth_sum` with B = 2N − 5 gives κA + κC >= 2N − 4. `diag_window` with
  m₀ = 2 gives κA + κC <= 2N − 5. The two bounds are contradictory.
- In `k24_diag_core_defect`, κ = r − 1 forces constant u_A and u_C. `no_point_mass_moments` then
  works even when θv equals some θ_i.
- `K24SpectralCore` (statement only) is true on paper. κ <= r − 1 (Krylov) together with
  κA + κC >= 2N − 4 gives r >= N − 1. The case r = N goes to `k24_diag_core`. For r = N − 1,
  V ⊓ Wᗮ is one-dimensional and B-invariant, and the case goes to `k24_diag_core_defect`.
- `SpectralCoordinates` (statement only) is true. It includes e = 0, where r = 0.
- `RingJointMoments` is restated in `G.adjMatrix` on Fin n. For tau-symmetric lifts, A_G acts as
  Ā, so δ_A·A_G^m·δ_C = 2Δ(Ā^m). The m = 0 case is automatic, since the four middle orbits are
  distinct. `RingWalkProducts` has the range i + j + l + 1 <= n, which matches Kelly's lemma
  (the test graph has l + i + j <= n − 1 vertices; checked `kelly_hom_count` needs k < n).
- Dependency 2 of the handoff holds for twinDiff specifically. twinDiff is ±1 on two distinct
  orbits of size 2, so a nonzero degree-class sum is equivalent to a nonzero k = 1 walk product.
  twinDiff is tau-symmetric and nonzero, so H1 cannot make it antisymmetric.

## Findings (no concrete flaw)

1. The handoff says "Next obligation (one)" and names `SpectralCoordinates`. That obligation does
   not by itself give the case r = N − 1 of `K24SpectralCore`. Its joint-moment clause requires
   δ ∈ W, and in that case δ_A, δ_C ∉ W in general. A second graph-free obligation is needed: a
   unit eigenvector v of B in V ⊓ Wᗮ, and the decomposition
   δ_A·B^m δ_C = Σ_W θ^m a b + θv^m ⟨δ_A,v⟩⟨δ_C,v⟩. The case r = N also needs W = V, which follows
   from W ≤ V and equal finrank. The handoff mentions "one further eigenvector", so this is a scope
   understatement, not an error.
2. All the graph content is still paper-only and carries all the weight: `RingJointMoments` and
   `RingWalkProducts` (Lemma X on top of `kelly_hom_count`), H1 ⇒ seen, and dim V = n/2. Without
   these, the compiled lemmas say nothing about graphs. Even with them, only the ℓ = 4 instance of
   one residual (𝒵 = 𝒵_0, β = 3) of the F-empty target would be covered.
3. Nothing is misreported: statements are labelled as statements and proofs as proofs.

Recommendation: build (graph-free). Next steps: `SpectralCoordinates`, then the defect-eigenvector
decomposition, then `K24SpectralCore`. The load-bearing graph bridge (Lemma X) remains open and is
the real blocker. This review is a development handoff, not acceptance.
