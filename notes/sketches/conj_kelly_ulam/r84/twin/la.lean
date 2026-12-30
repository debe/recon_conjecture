import Mathlib

/-!
# Round 84, line TWIN: the linear-algebra core "LA" of arf_card_sums C4.10(d), (e)

Compiler artifact only; nothing here is a gate verdict or a checked result.

Setting: a real vector space `E` of finite dimension `N`, a positive definite symmetric bilinear
form `B`, a `B`-self-adjoint operator `L`, and vectors `w`, `x`, `y`.  The *walk depth* of `x` is the
least `κ` with `B x (L^κ w) ≠ 0`.

`krylov_count` is basis-free and uses no spectral theory: the vectors `L^i x` (`i < a`), `L^j y`
(`j < b`) and `L^k w` (`k < c`) are linearly independent whenever `a + c ≤ κx + 1`, `b + c ≤ κy + 1`
and the mixed moments `B x (L^m y)` vanish for `m ≤ a + b - 2`.

Consequences:
* `depth_lt_finrank`: `κx + 1 ≤ N`;
* `moment_window`: `κx + κy + m₀ + 3 ≤ 2 N` (i.e. `d_x + d_y ≥ m₀ + 3` with `d = N - κ`), for every
  walk rank.  This is C4.10(d) without the hypothesis `r = N`;
* `ring_core`: three vanishing moments and `2 N ≤ κx + κy + 4` are contradictory.  This is the
  linear-algebra step of C4.10(e) (`F = ∅`, `ℓ = 4`), with no case split on the walk rank;
* `moment_window_matrix`, `ring_core_matrix`: the same for a matrix on a finite type that is
  self-adjoint for a positive weight (the orbit quotient with the orbit sizes as weights).
-/

namespace Recon.Scratch.R84Twin

open Finset

/-- Triangular lemma: a moment sequence that vanishes below `κ` and not at `κ` has no
non-trivial relation among fewer than `κ + 2` consecutive shifts. -/
theorem tri_zero {a κ : ℕ} (ha : a ≤ κ + 1) (m : ℕ → ℝ)
    (hm0 : ∀ k < κ, m k = 0) (hm1 : m κ ≠ 0) (p : Fin a → ℝ)
    (h : ∀ t : ℕ, ∑ i : Fin a, p i * m (i + t) = 0) : p = 0 := by
  have key : ∀ d : ℕ, ∀ i : Fin a, (i : ℕ) + d + 1 = a → p i = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      have ht := h (κ - i)
      rw [Finset.sum_eq_single i] at ht
      · have hik : (i : ℕ) + (κ - i) = κ := by omega
        rw [hik] at ht
        rcases mul_eq_zero.mp ht with h0 | h0
        · exact h0
        · exact absurd h0 hm1
      · intro j _ hji
        rcases lt_or_gt_of_ne (fun hEq => hji (Fin.ext hEq)) with hlt | hgt
        · have : m ((j : ℕ) + (κ - i)) = 0 := hm0 _ (by omega)
          rw [this, mul_zero]
        · have hj : p j = 0 := ih (a - 1 - j) (by omega) j (by omega)
          rw [hj, zero_mul]
      · intro hni
        exact absurd (Finset.mem_univ i) hni
  funext i
  exact key (a - 1 - i) i (by have := i.2; omega)

section Abstract

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Self-adjointness passes to powers. -/
theorem adj_pow (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hL : ∀ u v, B (L u) v = B u (L v)) (i : ℕ) (u v : E) :
    B ((L ^ i) u) v = B u ((L ^ i) v) := by
  induction i generalizing u v with
  | zero => simp
  | succ i ih =>
    calc B ((L ^ (i + 1)) u) v = B ((L ^ i) (L u)) v := by rw [pow_succ]; rfl
      _ = B (L u) ((L ^ i) v) := ih _ _
      _ = B u (L ((L ^ i) v)) := hL _ _
      _ = B u ((L ^ (i + 1)) v) := by rw [pow_succ']; rfl

theorem adj_pow_pow (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hL : ∀ u v, B (L u) v = B u (L v)) (i t : ℕ) (u v : E) :
    B ((L ^ i) u) ((L ^ t) v) = B u ((L ^ (i + t)) v) := by
  rw [adj_pow B L hL, pow_add]; rfl

theorem bil_sum_left (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (u : ι → E) (v : E) :
    B (∑ i, p i • u i) v = ∑ i, p i * B (u i) v := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

theorem bil_sum_right (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {κ : Type*} [Fintype κ]
    (u : E) (q : κ → ℝ) (v : κ → E) :
    B u (∑ j, q j • v j) = ∑ j, q j * B u (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem bil_sum (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (u : ι → E) (q : κ → ℝ) (v : κ → E) :
    B (∑ i, p i • u i) (∑ j, q j • v j) = ∑ i, ∑ j, p i * q j * B (u i) (v j) := by
  rw [bil_sum_left]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [bil_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- **Krylov count.**  See the file header. -/
theorem krylov_count [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hsymm : ∀ u v, B u v = B v u)
    (hL : ∀ u v, B (L u) v = B u (L v))
    (w x y : E) (κx κy : ℕ)
    (hx0 : ∀ k < κx, B x ((L ^ k) w) = 0) (hx1 : B x ((L ^ κx) w) ≠ 0)
    (hy0 : ∀ k < κy, B y ((L ^ k) w) = 0) (hy1 : B y ((L ^ κy) w) ≠ 0)
    (a b c : ℕ) (hac : a + c ≤ κx + 1) (hbc : b + c ≤ κy + 1)
    (hmom : ∀ m, m + 2 ≤ a + b → B x ((L ^ m) y) = 0) :
    a + b + c ≤ Module.finrank ℝ E := by
  classical
  -- the three families
  let X : (Fin a → ℝ) →ₗ[ℝ] E :=
    { toFun := fun p => ∑ i : Fin a, p i • (L ^ (i : ℕ)) x
      map_add' := by intro p q; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r p; simp [Finset.smul_sum, smul_smul] }
  let Y : (Fin b → ℝ) →ₗ[ℝ] E :=
    { toFun := fun q => ∑ j : Fin b, q j • (L ^ (j : ℕ)) y
      map_add' := by intro p q; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r p; simp [Finset.smul_sum, smul_smul] }
  let W : (Fin c → ℝ) →ₗ[ℝ] E :=
    { toFun := fun r => ∑ k : Fin c, r k • (L ^ (k : ℕ)) w
      map_add' := by intro p q; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r p; simp [Finset.smul_sum, smul_smul] }
  have hXY : ∀ p q, B (X p) (Y q) = 0 := by
    intro p q
    show B (∑ i : Fin a, p i • (L ^ (i : ℕ)) x) (∑ j : Fin b, q j • (L ^ (j : ℕ)) y) = 0
    rw [bil_sum]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    rw [adj_pow_pow B L hL, hmom _ (by have := i.2; have := j.2; omega), mul_zero]
  have hXW : ∀ p r, B (X p) (W r) = 0 := by
    intro p r
    show B (∑ i : Fin a, p i • (L ^ (i : ℕ)) x) (∑ k : Fin c, r k • (L ^ (k : ℕ)) w) = 0
    rw [bil_sum]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun k _ => ?_))
    rw [adj_pow_pow B L hL, hx0 _ (by have := i.2; have := k.2; omega), mul_zero]
  have hYW : ∀ q r, B (Y q) (W r) = 0 := by
    intro q r
    show B (∑ j : Fin b, q j • (L ^ (j : ℕ)) y) (∑ k : Fin c, r k • (L ^ (k : ℕ)) w) = 0
    rw [bil_sum]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
    rw [adj_pow_pow B L hL, hy0 _ (by have := j.2; have := k.2; omega), mul_zero]
  -- injectivity of each family
  have hXinj : ∀ p, X p = 0 → p = 0 := by
    intro p hp
    refine tri_zero (κ := κx) (by omega) (fun k => B x ((L ^ k) w)) hx0 hx1 p (fun t => ?_)
    have h0 : B (∑ i : Fin a, p i • (L ^ (i : ℕ)) x) ((L ^ t) w) = 0 := by
      have : X p = ∑ i : Fin a, p i • (L ^ (i : ℕ)) x := rfl
      rw [← this, hp]; simp
    rw [bil_sum_left] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => by rw [adj_pow_pow B L hL])
  have hYinj : ∀ q, Y q = 0 → q = 0 := by
    intro q hq
    refine tri_zero (κ := κy) (by omega) (fun k => B y ((L ^ k) w)) hy0 hy1 q (fun t => ?_)
    have h0 : B (∑ j : Fin b, q j • (L ^ (j : ℕ)) y) ((L ^ t) w) = 0 := by
      have : Y q = ∑ j : Fin b, q j • (L ^ (j : ℕ)) y := rfl
      rw [← this, hq]; simp
    rw [bil_sum_left] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun j _ => by rw [adj_pow_pow B L hL])
  have hWinj : ∀ r, W r = 0 → r = 0 := by
    intro r hr
    refine tri_zero (κ := κx) (by omega) (fun k => B x ((L ^ k) w)) hx0 hx1 r (fun t => ?_)
    have h0 : B ((L ^ t) x) (∑ k : Fin c, r k • (L ^ (k : ℕ)) w) = 0 := by
      have : W r = ∑ k : Fin c, r k • (L ^ (k : ℕ)) w := rfl
      rw [← this, hr]; simp
    rw [bil_sum_right] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun k _ => by rw [adj_pow_pow B L hL, add_comm])
  -- the combined map is injective
  let Φ : ((Fin a → ℝ) × (Fin b → ℝ) × (Fin c → ℝ)) →ₗ[ℝ] E :=
    X.comp (LinearMap.fst ℝ _ _) + Y.comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
      + W.comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _))
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, q, r⟩ h
    have hsum : X p + Y q + W r = 0 := h
    have hX : X p = 0 := by
      apply hdef
      have h1 : B (X p) (X p + Y q + W r) = 0 := by rw [hsum]; simp
      simpa [map_add, hXY, hXW] using h1
    have hY : Y q = 0 := by
      apply hdef
      have h1 : B (Y q) (X p + Y q + W r) = 0 := by rw [hsum]; simp
      have h2 : B (Y q) (X p) = 0 := by rw [hsymm]; exact hXY p q
      simpa [map_add, h2, hYW] using h1
    have hW : W r = 0 := by simpa [hX, hY] using hsum
    rw [hXinj p hX, hYinj q hY, hWinj r hW]
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  simpa [Module.finrank_prod, add_assoc] using hle

/-- A finite walk depth is smaller than the dimension. -/
theorem depth_lt_finrank [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hsymm : ∀ u v, B u v = B v u)
    (hL : ∀ u v, B (L u) v = B u (L v))
    (w x : E) (κx : ℕ)
    (hx0 : ∀ k < κx, B x ((L ^ k) w) = 0) (hx1 : B x ((L ^ κx) w) ≠ 0) :
    κx + 1 ≤ Module.finrank ℝ E := by
  have h := krylov_count B L hdef hsymm hL w x x κx κx hx0 hx1 hx0 hx1 1 0 κx
    (by omega) (by omega) (fun m hm => by omega)
  omega

/-- **Moment window, for every walk rank** (arf_card_sums C4.10(d) without `r = N`):
if the mixed moments `B x (L^m y)` vanish for `m ≤ m₀`, then `d_x + d_y ≥ m₀ + 3`, where
`d = N - κ`.  The side condition `N ≤ κx + κy + 1` holds in the ring setting
(`κ_A + κ_C ≥ n - ℓ ≥ N`). -/
theorem moment_window [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hsymm : ∀ u v, B u v = B v u)
    (hL : ∀ u v, B (L u) v = B u (L v))
    (w x y : E) (κx κy m₀ : ℕ)
    (hx0 : ∀ k < κx, B x ((L ^ k) w) = 0) (hx1 : B x ((L ^ κx) w) ≠ 0)
    (hy0 : ∀ k < κy, B y ((L ^ k) w) = 0) (hy1 : B y ((L ^ κy) w) ≠ 0)
    (hmom : ∀ m ≤ m₀, B x ((L ^ m) y) = 0)
    (hN : Module.finrank ℝ E ≤ κx + κy + 1) :
    κx + κy + m₀ + 3 ≤ 2 * Module.finrank ℝ E := by
  have hdx := depth_lt_finrank B L hdef hsymm hL w x κx hx0 hx1
  have hdy := depth_lt_finrank B L hdef hsymm hL w y κy hy0 hy1
  by_contra hcon
  have h := krylov_count B L hdef hsymm hL w x y κx κy hx0 hx1 hy0 hy1
    (Module.finrank ℝ E - κy) (Module.finrank ℝ E - κx) (κx + κy + 1 - Module.finrank ℝ E)
    (by omega) (by omega) (fun m hm => hmom m (by omega))
  omega

/-- **The linear-algebra step of C4.10(e).**  Three vanishing mixed moments and
`κx + κy ≥ 2N - 4` are contradictory (`N ≥ 3`), whatever the walk rank. -/
theorem ring_core [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hsymm : ∀ u v, B u v = B v u)
    (hL : ∀ u v, B (L u) v = B u (L v))
    (w x y : E) (κx κy : ℕ)
    (hx0 : ∀ k < κx, B x ((L ^ k) w) = 0) (hx1 : B x ((L ^ κx) w) ≠ 0)
    (hy0 : ∀ k < κy, B y ((L ^ k) w) = 0) (hy1 : B y ((L ^ κy) w) ≠ 0)
    (hmom : ∀ m ≤ 2, B x ((L ^ m) y) = 0)
    (h3 : 3 ≤ Module.finrank ℝ E)
    (hbud : 2 * Module.finrank ℝ E ≤ κx + κy + 4) : False := by
  have h := moment_window B L hdef hsymm hL w x y κx κy 2 hx0 hx1 hy0 hy1 hmom (by omega)
  omega

/-- **Merged-pair count.**  If the Krylov space of `x` is orthogonal to a subspace `W`, and a
second vector `b` first sees `x` at length `κ` (`B x (L^j b) = 0` for `j < κ`, `≠ 0` at `κ`),
then `dim W + κ + 1 ≤ dim E`.
Reading (fixed-vertex card): `E` = orbit functions of `G − f`, `L` = its quotient matrix,
`W` = the span of the stable colour classes of `G − f`, `x` = the difference of a twin pair that
is merged in `G − f`, `b` = the neighbourhood of `f`; then `κ + 1` is the first walk length
separating the twins in `G`. -/
theorem merged_count [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hL : ∀ u v, B (L u) v = B u (L v))
    (W : Submodule ℝ E) (x b : E) (κ : ℕ)
    (hW : ∀ w ∈ W, ∀ j, B ((L ^ j) x) w = 0)
    (hb0 : ∀ j < κ, B x ((L ^ j) b) = 0) (hb1 : B x ((L ^ κ) b) ≠ 0) :
    Module.finrank ℝ W + (κ + 1) ≤ Module.finrank ℝ E := by
  classical
  let X : (Fin (κ + 1) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun p => ∑ i : Fin (κ + 1), p i • (L ^ (i : ℕ)) x
      map_add' := by intro p q; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro r p; simp [Finset.smul_sum, smul_smul] }
  have hXW : ∀ p, ∀ w ∈ W, B (X p) w = 0 := by
    intro p w hw
    show B (∑ i : Fin (κ + 1), p i • (L ^ (i : ℕ)) x) w = 0
    rw [bil_sum_left]
    exact Finset.sum_eq_zero (fun i _ => by rw [hW w hw, mul_zero])
  have hXinj : ∀ p, X p = 0 → p = 0 := by
    intro p hp
    refine tri_zero (κ := κ) (le_refl _) (fun k => B x ((L ^ k) b)) hb0 hb1 p (fun t => ?_)
    have h0 : B (∑ i : Fin (κ + 1), p i • (L ^ (i : ℕ)) x) ((L ^ t) b) = 0 := by
      have : X p = ∑ i : Fin (κ + 1), p i • (L ^ (i : ℕ)) x := rfl
      rw [← this, hp]; simp
    rw [bil_sum_left] at h0
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => by rw [adj_pow_pow B L hL])
  let Φ : (W × (Fin (κ + 1) → ℝ)) →ₗ[ℝ] E :=
    W.subtype.comp (LinearMap.fst ℝ _ _) + X.comp (LinearMap.snd ℝ _ _)
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, p⟩ h
    have hsum : (w : E) + X p = 0 := h
    have hX : X p = 0 := by
      apply hdef
      have h1 : B (X p) ((w : E) + X p) = 0 := by rw [hsum]; simp
      simpa [map_add, hXW p w w.2] using h1
    have hw : (w : E) = 0 := by simpa [hX] using hsum
    have hw' : w = 0 := Subtype.ext hw
    rw [hXinj p hX, hw']
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ
  simpa [Module.finrank_prod] using hle

end Abstract

section Matrix

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The weighted pairing `Σ μ f g` as a bilinear form. -/
noncomputable def wform (μ : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∑ o, μ o * f o * g o)
    (by intro f f' g; simp [mul_add, add_mul, Finset.sum_add_distrib])
    (by intro c f g; simp [Finset.mul_sum, mul_assoc, mul_left_comm])
    (by intro f g g'; simp [mul_add, Finset.sum_add_distrib])
    (by intro c f g; simp [Finset.mul_sum, mul_assoc, mul_left_comm])

theorem wform_apply (μ : Ω → ℝ) (f g : Ω → ℝ) : wform μ f g = ∑ o, μ o * f o * g o := rfl

theorem wform_def (μ : Ω → ℝ) (hμ : ∀ o, 0 < μ o) (f : Ω → ℝ) (h : wform μ f f = 0) : f = 0 := by
  rw [wform_apply] at h
  have hnn : ∀ o ∈ (Finset.univ : Finset Ω), 0 ≤ μ o * f o * f o := fun o _ => by
    have := mul_nonneg (hμ o).le (mul_self_nonneg (f o))
    simpa [mul_assoc] using this
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  funext o
  have h1 := h0 o (Finset.mem_univ o)
  rcases mul_eq_zero.mp h1 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (hμ o).ne'
    · exact h4
  · exact h3

theorem wform_symm (μ : Ω → ℝ) (f g : Ω → ℝ) : wform μ f g = wform μ g f := by
  simp only [wform_apply]
  exact Finset.sum_congr rfl (fun o _ => by ring)

theorem wform_adj (μ : Ω → ℝ) (M : Matrix Ω Ω ℝ) (hM : ∀ o o', μ o * M o o' = μ o' * M o' o)
    (f g : Ω → ℝ) : wform μ (Matrix.mulVecLin M f) g = wform μ f (Matrix.mulVecLin M g) := by
  simp only [wform_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  have lhs : ∑ o, μ o * (∑ o', M o o' * f o') * g o = ∑ o, ∑ o', μ o * M o o' * f o' * g o := by
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun o' _ => by ring)
  have rhs : ∑ o, μ o * f o * (∑ o', M o o' * g o') = ∑ o, ∑ o', μ o * M o o' * f o * g o' := by
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun o' _ => by ring)
  rw [lhs, rhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun o' _ => Finset.sum_congr rfl (fun o _ => ?_))
  first | (rw [hM o o']; ring) | rw [hM o o']

/-- `moment_window` for a matrix that is self-adjoint for a positive weight `μ`
(the orbit quotient `Ā` with `μ` the orbit sizes; `w` the all-ones vector, `x = δ_A`, `y = δ_C`). -/
theorem moment_window_matrix (μ : Ω → ℝ) (hμ : ∀ o, 0 < μ o) (M : Matrix Ω Ω ℝ)
    (hM : ∀ o o', μ o * M o o' = μ o' * M o' o)
    (w x y : Ω → ℝ) (κx κy m₀ : ℕ)
    (hx0 : ∀ k < κx, ∑ o, μ o * x o * ((M ^ k).mulVec w) o = 0)
    (hx1 : ∑ o, μ o * x o * ((M ^ κx).mulVec w) o ≠ 0)
    (hy0 : ∀ k < κy, ∑ o, μ o * y o * ((M ^ k).mulVec w) o = 0)
    (hy1 : ∑ o, μ o * y o * ((M ^ κy).mulVec w) o ≠ 0)
    (hmom : ∀ m ≤ m₀, ∑ o, μ o * x o * ((M ^ m).mulVec y) o = 0)
    (hN : Fintype.card Ω ≤ κx + κy + 1) :
    κx + κy + m₀ + 3 ≤ 2 * Fintype.card Ω := by
  have hpow : ∀ (k : ℕ) (v : Ω → ℝ), ((Matrix.mulVecLin M) ^ k) v = (M ^ k).mulVec v := by
    intro k v
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      have h1 : ((Matrix.mulVecLin M) ^ (k + 1)) v = ((Matrix.mulVecLin M) ^ k) (Matrix.mulVecLin M v) := by
        rw [pow_succ]; rfl
      rw [h1, ih, pow_succ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have h := moment_window (wform μ) (Matrix.mulVecLin M) (wform_def μ hμ) (wform_symm μ)
    (wform_adj μ M hM) w x y κx κy m₀
    (fun k hk => by rw [hpow, wform_apply]; exact hx0 k hk)
    (by rw [hpow, wform_apply]; exact hx1)
    (fun k hk => by rw [hpow, wform_apply]; exact hy0 k hk)
    (by rw [hpow, wform_apply]; exact hy1)
    (fun m hm => by rw [hpow, wform_apply]; exact hmom m hm)
    (by simpa using hN)
  simpa using h

/-- The C4.10(e) step in matrix form: `F = ∅`, so `n = 2N`, `ℓ = 4`, `κ_A + κ_C ≥ n - ℓ = 2N - 4`,
and the three moments `m = 0, 1, 2` vanish. -/
theorem ring_core_matrix (μ : Ω → ℝ) (hμ : ∀ o, 0 < μ o) (M : Matrix Ω Ω ℝ)
    (hM : ∀ o o', μ o * M o o' = μ o' * M o' o)
    (w x y : Ω → ℝ) (κx κy : ℕ)
    (hx0 : ∀ k < κx, ∑ o, μ o * x o * ((M ^ k).mulVec w) o = 0)
    (hx1 : ∑ o, μ o * x o * ((M ^ κx).mulVec w) o ≠ 0)
    (hy0 : ∀ k < κy, ∑ o, μ o * y o * ((M ^ k).mulVec w) o = 0)
    (hy1 : ∑ o, μ o * y o * ((M ^ κy).mulVec w) o ≠ 0)
    (hmom : ∀ m ≤ 2, ∑ o, μ o * x o * ((M ^ m).mulVec y) o = 0)
    (h3 : 3 ≤ Fintype.card Ω)
    (hbud : 2 * Fintype.card Ω ≤ κx + κy + 4) : False := by
  have h := moment_window_matrix μ hμ M hM w x y κx κy 2 hx0 hx1 hy0 hy1 hmom (by omega)
  omega

end Matrix

end Recon.Scratch.R84Twin

#print axioms Recon.Scratch.R84Twin.krylov_count
#print axioms Recon.Scratch.R84Twin.moment_window
#print axioms Recon.Scratch.R84Twin.ring_core
#print axioms Recon.Scratch.R84Twin.merged_count
#print axioms Recon.Scratch.R84Twin.moment_window_matrix
#print axioms Recon.Scratch.R84Twin.ring_core_matrix
