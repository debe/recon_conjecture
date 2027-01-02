import Mathlib
import Recon.Basic
import Recon.Checked.L_kelly_weighted_counts
import Recon.Checked.L_found_distinct_walks__walk_rigidity
import Recon.Statements.S_found_one_twin_pair__pair_rigidity

open Recon.Checked.L_found_distinct_walks__walk_rigidity.P1 (aE natCast_lt_omega)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P1.P2 (wc wc_one)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P1.P3 (walk_unique)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P1.P4 (Xv xs xs_isWalkVec)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P58 (Asym Xf)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P59.P60 (asym_C asym_X asym_add asym_mul asym_sub asym_sum asym_unique)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P63.P64 (xs_eq_of_wc)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P66 (FRel Yf)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P67.P68 (Pw Pw_const Pw_eq Pw_ne Pw_walk Yf_eq exists_factor lin_inj order_of_wronskian regular_walks rel_Pw)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P69.P70 (asym_Pw omega_xs rigid_walks)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P75.P76 (Pw_subst_eq Pw_subst_walk)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P81 (Xf_inj affine_walks case_pos cc_Xf cc_eq pair_eq pow_sub_one_split quad_dvd quad_lift scale_sq subst_cong)
open Recon.Checked.L_found_distinct_walks__walk_rigidity.P83.P84 (Xf_coeff Xf_const Xf_dvd_iff slope_unit subst_slope two_lead)
namespace Recon.Checked.L_found_one_twin_pair__pair_rigidity
open Classical Polynomial
variable {V : Type} [Fintype V]
theorem frel_ne_eps1 (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (a1 a2 : V) (hda : G.degree a1 = G.degree a2) (hwa : Pw G a1 ≠ Pw G a2)
    (b1 b2 : V) (hdb : G.degree b1 ≠ G.degree b2) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0) :
    A2 ≠ ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) := by
  intro hA
  obtain ⟨b0, c0, hrel⟩ := rel_Pw G B hw A0 A1 A2 h
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  set e : LaurentSeries ℝ := ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) with he
  have he0 : e ≠ 0 := fun h0 => PowerSeries.X_ne_zero (hinj (h0.trans (map_zero _).symm))
  set b := b0 / e with hb
  set c := c0 / e with hc
  have hb' : b0 = e * b := by rw [hb]; field_simp
  have hc' : c0 = e * c := by rw [hc]; field_simp
  have h1 : ∀ i, e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 =
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) + c := by
    intro i
    have h2 := hrel i
    rw [hA, hb', hc'] at h2
    refine mul_left_cancel₀ he0 ?_
    linear_combination h2
  have h2 : ∀ i, ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) = 1 +
      e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    conv_lhs => rw [Pw_walk G B hw i]
    simp only [map_add, map_one, map_mul, map_sum, he]
  have h3 : ∀ i, PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i = Pw G i +
      PowerSeries.X * ∑ j, PowerSeries.C (B i j) *
        (PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j) := by
    intro i
    have h4 := congrArg PowerSeries.derivative (Pw_walk G B hw i)
    rw [map_add, Derivation.leibniz, map_sum] at h4
    simp only [PowerSeries.derivative_one, PowerSeries.derivative_X, Derivation.leibniz,
      PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one] at h4
    have h5 : ∑ j, PowerSeries.C (B i j) *
        (PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j) = PowerSeries.X *
        ∑ j, PowerSeries.C (B i j) * PowerSeries.derivative (Pw G j) +
        ∑ j, PowerSeries.C (B i j) * Pw G j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h5]
    linear_combination PowerSeries.X * h4
  have h3' : ∀ i, ((PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i : PowerSeries ℝ) :
      LaurentSeries ℝ) = ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) +
      e * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((PowerSeries.X * PowerSeries.derivative (Pw G j) + Pw G j : PowerSeries ℝ) :
          LaurentSeries ℝ) := by
    intro i
    conv_lhs => rw [h3 i]
    rw [map_add, map_mul, map_sum]
    simp only [map_mul, he]
  have h4 := lin_inj B PowerSeries.X PowerSeries.constantCoeff_X
    (fun i => ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 + b *
      ((PowerSeries.X * PowerSeries.derivative (Pw G i) + Pw G i : PowerSeries ℝ) :
        LaurentSeries ℝ) + c * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ)) (by
    intro i
    have e1 : ∀ p t q : V → LaurentSeries ℝ, ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) :
        LaurentSeries ℝ) * (p j + b * t j + c * q j) =
        ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * p j +
        b * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * t j +
        c * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * q j := by
      intro p t q
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    linear_combination (-1 : LaurentSeries ℝ) * h1 i + b * h3' i + c * h2 i)
  set q : V → PowerSeries ℝ := fun i => (Pw G i)⁻¹ with hq
  have hPq : ∀ i, Pw G i * q i = 1 := fun i =>
    PowerSeries.mul_inv_cancel _ (by rw [Pw_const]; exact one_ne_zero)
  have h5 : ∀ i, b * ((PowerSeries.X * PowerSeries.derivative (q i) - q i : PowerSeries ℝ) :
      LaurentSeries ℝ) = 1 + c * ((q i : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    have h6 := congrFun h4 i
    simp only [Pi.zero_apply] at h6
    have h7 : ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) *
        ((q i : PowerSeries ℝ) : LaurentSeries ℝ) = 1 := by
      rw [← map_mul, hPq, map_one]
    have h8 : PowerSeries.derivative (q i) = -(q i) ^ 2 * PowerSeries.derivative (Pw G i) :=
      PowerSeries.derivative_inv' _
    rw [h8]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow] at h6 ⊢
    set P := (HahnSeries.ofPowerSeries ℤ ℝ) (Pw G i)
    set Q := (HahnSeries.ofPowerSeries ℤ ℝ) (q i)
    linear_combination (-Q ^ 2) * h6 + (P * Q + 1 + b * Q + c * Q) * h7
  have hqinj : ∀ i j, q i = q j → Pw G i = Pw G j := by
    intro i j hij
    calc Pw G i = Pw G i * (Pw G j * q j) := by rw [hPq, mul_one]
      _ = Pw G j * (Pw G i * q i) := by rw [hij]; ring
      _ = Pw G j := by rw [hPq, mul_one]
  have hb0 : b ≠ 0 := by
    intro h0
    have h6 := h5 a1
    have h7 := h5 a2
    rw [h0, zero_mul] at h6 h7
    have h8 : c * (((q a1 : PowerSeries ℝ) : LaurentSeries ℝ) -
        ((q a2 : PowerSeries ℝ) : LaurentSeries ℝ)) = 0 := by linear_combination h7 - h6
    rcases mul_eq_zero.mp h8 with h9 | h9
    · rw [h9] at h6; simp at h6
    · exact hwa (hqinj _ _ (hinj (sub_eq_zero.mp h9)))
  have hu1 : q a1 - q a2 ≠ 0 := fun h0 => hwa (hqinj _ _ (sub_eq_zero.mp h0))
  have hu2 : q b1 - q b2 ≠ 0 := by
    intro h0
    have h7 := congrArg (PowerSeries.coeff 1) (hqinj _ _ (sub_eq_zero.mp h0))
    simp only [Pw, PowerSeries.coeff_mk, wc_one] at h7
    exact hdb (by exact_mod_cast h7)
  have hwr : PowerSeries.derivative (q a1 - q a2) * (q b1 - q b2) =
      (q a1 - q a2) * PowerSeries.derivative (q b1 - q b2) := by
    refine hinj (mul_left_cancel₀ (mul_ne_zero hb0 he0) ?_)
    have g1 := h5 a1
    have g2 := h5 a2
    have g3 := h5 b1
    have g4 := h5 b2
    simp only [map_sub, map_mul] at g1 g2 g3 g4 ⊢
    rw [← he] at g1 g2 g3 g4
    set Q1 := (HahnSeries.ofPowerSeries ℤ ℝ) (q a1)
    set Q2 := (HahnSeries.ofPowerSeries ℤ ℝ) (q a2)
    set Q3 := (HahnSeries.ofPowerSeries ℤ ℝ) (q b1)
    set Q4 := (HahnSeries.ofPowerSeries ℤ ℝ) (q b2)
    linear_combination (Q3 - Q4) * (g1 - g2) - (Q1 - Q2) * (g3 - g4)
  have hq0 : ∀ i, PowerSeries.coeff 0 (q i) = 1 := by
    intro i
    have := congrArg PowerSeries.constantCoeff (hPq i)
    rw [map_mul, Pw_const] at this
    simpa using this
  have hq1 : ∀ i, PowerSeries.coeff 1 (q i) = -(G.degree i : ℝ) := by
    intro i
    have h6 := congrArg (PowerSeries.coeff 1) (hPq i)
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h6
    simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons,
      Finset.sum_singleton] at h6
    have h7 : PowerSeries.coeff 1 (Pw G i) = (G.degree i : ℝ) := by simp [Pw, wc_one]
    have h8 : PowerSeries.coeff 0 (Pw G i) = 1 := by simp [Pw, wc]
    simp [h7, h8, hq0, PowerSeries.coeff_one] at h6
    linarith
  obtain ⟨r, u, hr, hu, hru⟩ := exists_factor hu1
  obtain ⟨s, v, hs, hv, hsv⟩ := exists_factor hu2
  have hrs := order_of_wronskian r s u v hr hs hu hv hwr
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact hu (by rw [← hru, map_sub, hq0, hq0, sub_self])
    · exact hu (by rw [← hru, map_sub, hq1, hq1, hda, sub_self])
  have h9 : PowerSeries.coeff 1 (q b1 - q b2) = 0 := by
    rw [hs, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [map_sub, hq1, hq1] at h9
  exact hdb (by exact_mod_cast (by linarith : (G.degree b1 : ℝ) = G.degree b2))
theorem rigid_bridge1 (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (p q r : V) (hpq : Xf G p ≠ Xf G q) (hpr : Xf G p ≠ Xf G r) (hqr : Xf G q ≠ Xf G r)
    (B : V → V → ℝ)
    (hB : ∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j)
    (h : ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ) : FRel G B := by
  obtain ⟨α, β, γ, hrel⟩ := h
  have hw := rigid_walks G B hB
  set y : V → Hyperreal := fun i => ∑ j, (B i j : Hyperreal) * (Hyperreal.omega * xs G j) ^ 2
    with hy
  have hYa : ∀ i, Asym (y i) (Yf G B i) := by
    intro i
    rw [Yf_eq G B hw]
    refine asym_sum Finset.univ _ _ fun j _ => asym_mul (asym_C (B i j)) ?_
    rw [pow_two, pow_two]
    exact asym_mul (asym_Pw G j) (asym_Pw G j)
  have hyrel : ∃ a2 a1 a0 : Hyperreal, ∀ i, y i = a2 * Xv G i ^ 2 + a1 * Xv G i + a0 := by
    refine ⟨α * Hyperreal.epsilon ^ 2, 2 * α * Hyperreal.epsilon + β,
      α + β * Hyperreal.omega + γ * Hyperreal.omega ^ 2, fun i => ?_⟩
    have h1 : y i = Hyperreal.omega ^ 2 * ∑ j, (B i j : Hyperreal) * xs G j ^ 2 := by
      rw [hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := omega_xs G i
    have h3 : Hyperreal.omega ^ 2 * xs G i = Xv G i + Hyperreal.omega := by unfold Xv; ring
    rw [h1, hrel i]
    linear_combination α * (Hyperreal.omega * xs G i + 1 + Hyperreal.epsilon * Xv G i) * h2 +
      β * h3
  obtain ⟨a2, a1, a0, hyr⟩ := hyrel
  have hdet : ∀ i, Yf G B i * ((Xf G p - Xf G q) * (Xf G p - Xf G r) * (Xf G q - Xf G r)) =
      Yf G B p * ((Xf G i - Xf G q) * (Xf G i - Xf G r) * (Xf G q - Xf G r)) -
      Yf G B q * ((Xf G i - Xf G p) * (Xf G i - Xf G r) * (Xf G p - Xf G r)) +
      Yf G B r * ((Xf G i - Xf G p) * (Xf G i - Xf G q) * (Xf G p - Xf G q)) := by
    intro i
    have hd : ∀ a b, Asym (Xv G a - Xv G b) (Xf G a - Xf G b) :=
      fun a b => asym_sub (asym_X G a) (asym_X G b)
    have hl := asym_mul (hYa i) (asym_mul (asym_mul (hd p q) (hd p r)) (hd q r))
    have hr := asym_add (asym_sub
      (asym_mul (hYa p) (asym_mul (asym_mul (hd i q) (hd i r)) (hd q r)))
      (asym_mul (hYa q) (asym_mul (asym_mul (hd i p) (hd i r)) (hd p r))))
      (asym_mul (hYa r) (asym_mul (asym_mul (hd i p) (hd i q)) (hd p q)))
    refine asym_unique hl ?_
    convert hr using 1
    rw [hyr i, hyr p, hyr q, hyr r]
    ring
  have hLinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  have hne : ∀ {a b : V}, Xf G a ≠ Xf G b → ((Xf G a : PowerSeries ℝ) : LaurentSeries ℝ) -
      ((Xf G b : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
    fun hab h0 => hab (hLinj (sub_eq_zero.mp h0))
  have n1 := hne hpq
  have n2 := hne hpr
  have n3 := hne hqr
  have hdL := fun i => congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (hdet i)
  simp only [map_add, map_sub, map_mul] at hdL
  set P := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G p)
  set Q := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G q)
  set R := (HahnSeries.ofPowerSeries ℤ ℝ) (Xf G r)
  set yp := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B p)
  set yq := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B q)
  set yr := (HahnSeries.ofPowerSeries ℤ ℝ) (Yf G B r)
  have hD : (P - Q) * (P - R) * (Q - R) ≠ 0 := mul_ne_zero (mul_ne_zero n1 n2) n3
  set D := (P - Q) * (P - R) * (Q - R) with hDd
  refine ⟨(yp * (Q - R) * (Q * R) - yq * (P - R) * (P * R) + yr * (P - Q) * (P * Q)) / D,
    -(yp * (Q - R) * (Q + R) - yq * (P - R) * (P + R) + yr * (P - Q) * (P + Q)) / D,
    (yp * (Q - R) - yq * (P - R) + yr * (P - Q)) / D, fun i => ?_⟩
  refine mul_right_cancel₀ hD ?_
  have h9 : ∀ u v w x : LaurentSeries ℝ, (w / D * x ^ 2 + v / D * x + u / D) * D =
      w * x ^ 2 + v * x + u := by
    intro u v w x
    field_simp
  rw [h9, hdL i]
  ring
theorem frel_subst1 (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (a1 a2 : V) (hda : G.degree a1 = G.degree a2) (hwa : Pw G a1 ≠ Pw G a2)
    (b1 b2 : V) (hdb : G.degree b1 ≠ G.degree b2) (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ))
    (A0 A1 A2 : LaurentSeries ℝ)
    (h : ∀ i, ((Yf G B i : PowerSeries ℝ) : LaurentSeries ℝ) =
      A2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        A1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + A0)
    (ψ : PowerSeries ℝ) (hψ0 : PowerSeries.constantCoeff ψ = 0)
    (hψ : ((ψ : PowerSeries ℝ) : LaurentSeries ℝ) * A2 =
      ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2) :
    ∃ U0 U1 U2 : LaurentSeries ℝ, ∀ i,
      (((Xf G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) =
        U2 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
          U1 * ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) + U0 := by
  have hA := frel_ne_eps1 G hV a1 a2 hda hwa b1 b2 hdb B hw A0 A1 A2 h
  obtain ⟨b0, c0, hrel⟩ := rel_Pw G B hw A0 A1 A2 h
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℝ) :=
    HahnSeries.ofPowerSeries_injective
  set e : LaurentSeries ℝ := ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) with he
  set p : LaurentSeries ℝ := ((ψ : PowerSeries ℝ) : LaurentSeries ℝ) with hp
  have he0 : e ≠ 0 := fun h0 => PowerSeries.X_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hψ
    exact pow_ne_zero 2 he0 hψ.symm
  have hpe : p ≠ e := by
    intro h0
    rw [h0, pow_two] at hψ
    exact hA (mul_left_cancel₀ he0 hψ)
  set b := p * b0 / e ^ 2 with hb
  set c := p * c0 / e ^ 2 with hc
  set s := 1 - p / e with hs
  have hs0 : s ≠ 0 := by
    intro h0
    have : p / e = 1 := (sub_eq_zero.mp h0).symm
    exact hpe ((div_eq_one_iff_eq he0).mp this)
  have hb' : p * b0 = e ^ 2 * b := by rw [hb]; field_simp
  have hc' : p * c0 = e ^ 2 * c := by rw [hc]; field_simp
  have hse : p = e * (1 - s) := by rw [hs]; field_simp; ring
  have h1 : ∀ i, p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 =
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
        b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) + c := by
    intro i
    refine mul_left_cancel₀ (pow_ne_zero 2 he0) ?_
    linear_combination p * hrel i + ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 * hψ +
      ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) * hb' + hc'
  have h2 : ∀ i, p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
      ((Pw G j : PowerSeries ℝ) : LaurentSeries ℝ) =
      (1 - s) * (((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) - 1) := by
    intro i
    have h3 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_walk G B hw i)
    simp only [map_add, map_one, map_mul, map_sum] at h3
    rw [← he] at h3
    rw [hse]
    linear_combination (-(1 - s)) * h3
  have h3 : ∀ i, (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) = 1 +
      p * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) *
        (((Pw G j).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro i
    have h4 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_subst_walk G B hw ψ hψ0 i)
    simpa only [map_add, map_one, map_mul, map_sum] using h4
  set κ := b * (1 - s) - c * s with hκ
  have h4 := lin_inj B ψ hψ0
    (fun i => s * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
      b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) -
      κ * (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ)) (by
    intro i
    have e1 : ∀ f g q : V → LaurentSeries ℝ, ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) :
        LaurentSeries ℝ) * (s * f j + b * g j - κ * q j) =
        s * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * f j +
        b * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * g j -
        κ * ∑ j, ((PowerSeries.C (B i j) : PowerSeries ℝ) : LaurentSeries ℝ) * q j := by
      intro f g q
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    linear_combination (-s) * h1 i - b * h2 i - κ * h3 i)
  have h5 : ∀ i, s * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 +
      b * ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) =
      κ * (((Pw G i).subst ψ : PowerSeries ℝ) : LaurentSeries ℝ) :=
    fun i => sub_eq_zero.mp (congrFun h4 i)
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h6 : ∀ i, ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) = -b / s := by
      intro i
      have h7 := h5 i
      rw [h0, zero_mul] at h7
      have h8 : ((Pw G i : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 :=
        fun h9 => Pw_ne G i (hinj (h9.trans (map_zero _).symm))
      rw [eq_div_iff hs0]
      refine mul_left_cancel₀ h8 ?_
      linear_combination h7
    exact hwa (hinj ((h6 a1).trans (h6 a2).symm))
  refine ⟨(s + b - κ) / (κ * p), (2 * s + b) * e / (κ * p), s * e ^ 2 / (κ * p), fun i => ?_⟩
  have h6 := h5 i
  have h7 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_eq G i)
  have h8 := congrArg (HahnSeries.ofPowerSeries ℤ ℝ) (Pw_subst_eq G ψ hψ0 i)
  simp only [map_add, map_one, map_mul] at h7 h8
  rw [h7, h8, ← he, ← hp] at h6
  refine mul_left_cancel₀ (mul_ne_zero hκ0 hp0) ?_
  have h9 : ∀ u v w x : LaurentSeries ℝ, κ * p * (w / (κ * p) * x ^ 2 + v / (κ * p) * x +
      u / (κ * p)) = w * x ^ 2 + v * x + u := by
    intro u v w x
    field_simp
  rw [h9]
  linear_combination -h6
lemma case_neg1 {ι : Type} (σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ) (s : PowerSeries ℝ)
    (hσ : σ PowerSeries.X = PowerSeries.X * s) (hs : PowerSeries.constantCoeff s = -1)
    (x : ι → PowerSeries ℝ) (t : Fin 3 → ι)
    (ht : ∀ i j, i ≠ j →
      PowerSeries.constantCoeff (x (t i)) ≠ PowerSeries.constantCoeff (x (t j)))
    (U0 U1 U2 : PowerSeries ℝ) (hU : ∀ i, σ (x i) = U2 * x i ^ 2 + U1 * x i + U0)
    (a b c : ℝ) (ha : a ≠ 0)
    (hl : ∀ i, PowerSeries.coeff 1 (x i) = a * PowerSeries.constantCoeff (x i) ^ 2 +
      b * PowerSeries.constantCoeff (x i) + c) :
    ∃ R0 R1 R2 R3 k : ℝ, R3 ≠ 0 ∧
      (∀ i, R3 * PowerSeries.constantCoeff (x i) ^ 3 + R2 * PowerSeries.constantCoeff (x i) ^ 2 +
        R1 * PowerSeries.constantCoeff (x i) + R0 = 0) ∧
      ∀ i j, x i ≠ x j → PowerSeries.constantCoeff (x i) = PowerSeries.constantCoeff (x j) →
        ∃ (r : ℕ) (v : PowerSeries ℝ), 1 ≤ r ∧ PowerSeries.constantCoeff v ≠ 0 ∧
          x i - x j = PowerSeries.X ^ r * v ∧ 3 * R3 * PowerSeries.constantCoeff (x i) ^ 2 +
          2 * R2 * PowerSeries.constantCoeff (x i) + R1 = r * k := by
  have hX1 : ∀ f, PowerSeries.X ∣ σ f - f := fun f => by
    simpa using subst_cong σ 1 ⟨s - 1, by rw [hσ]; ring⟩ f
  have hcc := cc_eq σ s hσ
  have hsplit : ∀ f : PowerSeries ℝ, ∃ g, f =
      PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * g := fun f => by
    obtain ⟨g, hg⟩ : PowerSeries.X ∣ f - PowerSeries.C (PowerSeries.constantCoeff f) := by
      rw [PowerSeries.X_dvd_iff]; simp
    exact ⟨g, by rw [← hg]; ring⟩
  have hσC : ∀ r : ℝ, σ (PowerSeries.C r) = PowerSeries.C r := fun r => σ.commutes r
  obtain ⟨⟨u0, hu0⟩, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := quad_dvd (fun i => x (t i)) ht U0 (U1 - 1) U2
    PowerSeries.X (fun i => by
      have := hX1 (x (t i))
      rw [hU (t i)] at this
      convert this using 1; ring)
  obtain ⟨b1, hb1⟩ := hsplit s
  rw [hs, map_neg, map_one] at hb1
  obtain ⟨e, he⟩ := hsplit b1
  obtain ⟨w0, hw0⟩ := hsplit u0
  obtain ⟨w1, hw1⟩ := hsplit u1
  obtain ⟨w2, hw2⟩ := hsplit u2
  set β : ℝ := PowerSeries.constantCoeff b1 with hβ
  set v0 : ℝ := PowerSeries.constantCoeff u0 with hv0
  set v1 : ℝ := PowerSeries.constantCoeff u1 with hv1
  set v2 : ℝ := PowerSeries.constantCoeff u2 with hv2
  have hv2a : v2 = -2 * a := by
    have hq : ∀ i, v2 * PowerSeries.constantCoeff (x i) ^ 2 +
        v1 * PowerSeries.constantCoeff (x i) + v0 =
        -2 * (a * PowerSeries.constantCoeff (x i) ^ 2 +
          b * PowerSeries.constantCoeff (x i) + c) := by
      intro i
      rw [← hl i]
      obtain ⟨g, hg⟩ : PowerSeries.X ^ 2 ∣ x i - PowerSeries.C (PowerSeries.constantCoeff (x i)) -
          PowerSeries.X * PowerSeries.C (PowerSeries.coeff 1 (x i)) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp
        · simp
      have hg' := congrArg σ hg
      rw [map_sub, map_sub, hσC, map_mul, map_mul, map_pow, hσC, hσ] at hg'
      have h1 : u2 * x i ^ 2 + u1 * x i + u0 =
          (s - 1) * PowerSeries.C (PowerSeries.coeff 1 (x i)) +
            PowerSeries.X * (s ^ 2 * σ g - g) := by
        apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
        linear_combination hg' - hg - hU i - x i ^ 2 * hu2 - x i * hu1 - hu0
      have h2 := congrArg PowerSeries.constantCoeff h1
      simp only [map_add, map_mul, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X,
        PowerSeries.constantCoeff_C, hs] at h2
      linear_combination h2
    have h0 := quad_dvd (fun i => PowerSeries.C (PowerSeries.constantCoeff (x (t i))))
      (fun i j h => by simpa using ht i j h) (PowerSeries.C (v0 + 2 * c))
      (PowerSeries.C (v1 + 2 * b)) (PowerSeries.C (v2 + 2 * a)) 0 (fun i => by
        rw [zero_dvd_iff, ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add]
        rw [show (v2 + 2 * a) * PowerSeries.constantCoeff (x (t i)) ^ 2 +
          (v1 + 2 * b) * PowerSeries.constantCoeff (x (t i)) + (v0 + 2 * c) = 0 by
            linear_combination hq (t i), map_zero])
    have h1 := congrArg PowerSeries.constantCoeff (zero_dvd_iff.mp h0.2.2)
    rw [PowerSeries.constantCoeff_C, map_zero] at h1
    linarith
  have hσw : ∀ (v : ℝ) (u w : PowerSeries ℝ), u = PowerSeries.C v + PowerSeries.X * w →
      σ u = PowerSeries.C v + PowerSeries.X * (s * σ w) := by
    intro v u w h
    rw [h, map_add, map_mul, hσC, hσ]; ring
  have hσU2 : σ U2 = PowerSeries.X * s * (PowerSeries.C v2 + PowerSeries.X * (s * σ w2)) := by
    rw [hu2, map_mul, hσ, hσw _ _ _ hw2]
  have hσU1 : σ U1 = 1 + PowerSeries.X * s * (PowerSeries.C v1 + PowerSeries.X * (s * σ w1)) := by
    rw [show U1 = 1 + PowerSeries.X * u1 by rw [← hu1]; ring, map_add, map_one, map_mul, hσ,
      hσw _ _ _ hw1]
  have hσU0 : σ U0 = PowerSeries.X * s * (PowerSeries.C v0 + PowerSeries.X * (s * σ w0)) := by
    rw [hu0, map_mul, hσ, hσw _ _ _ hw0]
  let q : Polynomial (PowerSeries ℝ) := C u2 * X ^ 2 + C u1 * X + C u0
  let F : Polynomial (PowerSeries ℝ) :=
    (C w2 * X ^ 2 + C w1 * X + C w0) +
    C b1 * (C (PowerSeries.C v2) * X ^ 2 + C (PowerSeries.C v1) * X + C (PowerSeries.C v0)) +
    C s * (q * (C (PowerSeries.C v2) * (2 * X + C PowerSeries.X * q) + C (PowerSeries.C v1))) +
    C (s ^ 2) * (C (σ w2) * (X + C PowerSeries.X * q) ^ 2 +
      C (σ w1) * (X + C PowerSeries.X * q) + C (σ w0))
  have hF : ∀ i, σ (σ (x i)) - x i = PowerSeries.X ^ 2 * F.eval (x i) := by
    intro i
    have hq : q.eval (x i) = u2 * x i ^ 2 + u1 * x i + u0 := by simp [q]
    have hz : σ (x i) = x i + PowerSeries.X * q.eval (x i) := by
      rw [hq]; linear_combination hU i + x i ^ 2 * hu2 + x i * hu1 + hu0
    have h1 : σ (σ (x i)) = σ U2 * σ (x i) ^ 2 + σ U1 * σ (x i) + σ U0 := by
      conv_lhs => rw [hU i]
      simp only [map_add, map_mul, map_pow]
    have hFe : F.eval (x i) = (w2 * x i ^ 2 + w1 * x i + w0) +
        b1 * (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) +
        s * (q.eval (x i) * (PowerSeries.C v2 * (2 * x i + PowerSeries.X * q.eval (x i)) +
          PowerSeries.C v1)) +
        s ^ 2 * (σ w2 * (x i + PowerSeries.X * q.eval (x i)) ^ 2 +
          σ w1 * (x i + PowerSeries.X * q.eval (x i)) + σ w0) := by
      simp [F]
    rw [h1, hσU2, hσU1, hσU0, hz, hFe]
    generalize q.eval (x i) = Q at *
    have hq' : Q = (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) +
        PowerSeries.X * (w2 * x i ^ 2 + w1 * x i + w0) := by
      rw [hq, hw2, hw1, hw0]; ring
    linear_combination PowerSeries.X * hq' + PowerSeries.X *
      (PowerSeries.C v2 * x i ^ 2 + PowerSeries.C v1 * x i + PowerSeries.C v0) * hb1
  have hσb : σ b1 = PowerSeries.C β + PowerSeries.X * (s * σ e) := hσw _ _ _ he
  have hσs : σ s = -1 + PowerSeries.X * s * σ b1 := by
    conv_lhs => rw [hb1]
    rw [map_add, map_neg, map_one, map_mul, hσ]
  obtain ⟨K, hK⟩ : ∃ K, s * σ s = 1 + PowerSeries.X ^ 2 * K := by
    refine ⟨-e + (s - 1) * b1 * PowerSeries.C β + s ^ 3 * σ e, ?_⟩
    rw [hσs, hσb]
    linear_combination (-1 + PowerSeries.X * (s - 1) * PowerSeries.C β) * hb1 -
      PowerSeries.X * he
  let T : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := σ.comp σ
  have hT : ∀ f, T f = σ (σ f) := fun f => rfl
  have hTX : T PowerSeries.X = PowerSeries.X * (1 + PowerSeries.X ^ 2 * K) := by
    rw [hT, hσ, map_mul, hσ, ← hK]; ring
  have hT3 : ∀ f, PowerSeries.X ^ 3 ∣ T f - f :=
    subst_cong T 3 ⟨K, by rw [hTX]; ring⟩
  have hccF : ∀ (P : Polynomial (PowerSeries ℝ)) (y : PowerSeries ℝ),
      PowerSeries.constantCoeff (P.eval y) =
        (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff y) := by
    intro P y
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  obtain ⟨R0, R1, R2, hR⟩ : ∃ R0 R1 R2 : ℝ, F.map PowerSeries.constantCoeff =
      C (-2 * v2 ^ 2) * X ^ 3 + C R2 * X ^ 2 + C R1 * X + C R0 := by
    refine ⟨2 * PowerSeries.constantCoeff w0 + β * v0 - v0 * v1,
      2 * PowerSeries.constantCoeff w1 + β * v1 - (v1 ^ 2 + 2 * v0 * v2),
      2 * PowerSeries.constantCoeff w2 + β * v2 - 3 * v1 * v2, ?_⟩
    simp only [F, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_ofNat, hcc, hs, PowerSeries.constantCoeff_X,
      PowerSeries.constantCoeff_C, map_pow, ← hβ, ← hv0, ← hv1, ← hv2, map_zero, map_add, map_sub,
      map_mul, map_neg, map_one, map_ofNat]
    ring
  refine ⟨R0, R1, R2, -2 * v2 ^ 2, PowerSeries.constantCoeff K, ?_, ?_, ?_⟩
  · rw [hv2a]
    have : 0 < a ^ 2 := by positivity
    nlinarith
  · intro i
    have h1 : PowerSeries.X ^ 2 * PowerSeries.X ∣ PowerSeries.X ^ 2 * F.eval (x i) := by
      rw [← hF i, ← pow_succ]; exact hT3 (x i)
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := ℝ)))).mp h1
    rw [PowerSeries.X_dvd_iff, hccF, hR] at h2
    simpa using h2
  · intro i j hij hc
    obtain ⟨r, v, hr, hv, h, -⟩ := pair_eq σ s hσ U0 U1 U2 (x i) (x j) hij hc (hU i) (hU j)
    refine ⟨r, v, hr, hv, h, ?_⟩
    obtain ⟨g, hg, hg'⟩ := pow_sub_one_split (1 + PowerSeries.X ^ 2 * K) (by simp) r
    obtain ⟨m, hm⟩ := hT3 v
    obtain ⟨n, hn⟩ : ∃ n, F.eval (x i) = F.eval (x j) + F.derivative.eval (x j) * (x i - x j) +
        n * (x i - x j) ^ 2 := by
      have := F.binomExpansion (x j) (x i - x j)
      rw [add_sub_cancel] at this
      exact ⟨_, this.2⟩
    have h1 := congrArg T h
    rw [map_sub, map_mul, map_pow, hTX, mul_pow] at h1
    have h2 : K * g * T v + PowerSeries.X * m =
        v * (F.derivative.eval (x j) + n * (x i - x j)) := by
      apply mul_left_cancel₀ (pow_ne_zero (r + 2) (PowerSeries.X_ne_zero (R := ℝ)))
      have h3 := hF i
      have h4 := hF j
      rw [← hT] at h3 h4
      linear_combination (-PowerSeries.X ^ r * T v) * hg' - PowerSeries.X ^ r * hm - h1 + h3 - h4 +
        h + PowerSeries.X ^ 2 * hn +
        PowerSeries.X ^ 2 * (F.derivative.eval (x j) + n * (x i - x j)) * h
    have h3 := congrArg PowerSeries.constantCoeff h2
    have hTv : PowerSeries.constantCoeff (T v) = PowerSeries.constantCoeff v := by
      rw [hT, hcc, hcc]
    have hder : ∀ r3 r2 r1 r0 d : ℝ, (Polynomial.derivative
        (C r3 * X ^ 3 + C r2 * X ^ 2 + C r1 * X + C r0)).eval d =
        3 * r3 * d ^ 2 + 2 * r2 * d + r1 := by
      intro r3 r2 r1 r0 d
      simp; ring
    have hFd : PowerSeries.constantCoeff (F.derivative.eval (x j)) =
        3 * (-2 * v2 ^ 2) * PowerSeries.constantCoeff (x j) ^ 2 +
          2 * R2 * PowerSeries.constantCoeff (x j) + R1 := by
      rw [hccF, ← Polynomial.derivative_map, hR, hder]
    simp only [map_add, map_mul, map_sub, hg, hTv, PowerSeries.constantCoeff_X, hFd, hc,
      sub_self] at h3
    apply mul_left_cancel₀ hv
    rw [hc]
    linear_combination -h3
theorem two_vary1 (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (i0 j0 : V) (hdij : G.degree i0 = G.degree j0) (hne0 : ¬ ∀ k, wc G k i0 = wc G k j0)
    (h2 : (Finset.univ.image fun i => G.degree i).card = 2) :
    ∃ i j k, G.degree i = G.degree j ∧ wc G 2 i ≠ wc G 2 j ∧ G.degree k ≠ G.degree i ∧
      ∀ l, G.degree l = G.degree i ∨ G.degree l = G.degree k := by
  obtain ⟨u, w, huw, him⟩ := Finset.card_eq_two.mp h2
  have hd : ∀ l, G.degree l = u ∨ G.degree l = w := fun l => by
    have := Finset.mem_image_of_mem (fun i => G.degree i) (Finset.mem_univ l)
    rw [him] at this
    simpa using this
  have hex : ∀ d ∈ ({u, w} : Finset ℕ), ∃ a, G.degree a = d := fun d hdm => by
    rw [← him] at hdm
    simpa using hdm
  obtain ⟨p, hp⟩ := hex u (by simp)
  obtain ⟨q, hq⟩ := hex w (by simp)
  have key : ∃ i j, G.degree i = G.degree j ∧ wc G 2 i ≠ wc G 2 j := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k i j, G.degree i = G.degree j → wc G k i = wc G k j := by
      intro k
      induction k with
      | zero => intro i j _; rfl
      | succ k ih =>
        intro i j hij
        have hz : ((w : ℤ) - u) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast huw.symm)
        have hf : ∀ l, ((w : ℤ) - u) * wc G k l =
            (w * wc G k p - u * wc G k q) * 1 + (wc G k q - wc G k p) * wc G 1 l := by
          intro l
          rw [wc_one]
          rcases hd l with h | h
          · rw [ih l p (by rw [h, hp]), h]; ring
          · rw [ih l q (by rw [h, hq]), h]; ring
        have hs : ∀ l, ((w : ℤ) - u) * wc G (k + 1) l =
            (w * wc G k p - u * wc G k q) * wc G 1 l + (wc G k q - wc G k p) * wc G 2 l := by
          intro l
          change ((w : ℤ) - u) * (∑ j, aE ℤ G l j * wc G k j) =
            (w * wc G k p - u * wc G k q) * (∑ j, aE ℤ G l j * 1) +
              (wc G k q - wc G k p) * (∑ j, aE ℤ G l j * wc G 1 j)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination aE ℤ G l j * hf j
        refine mul_left_cancel₀ hz ?_
        rw [hs i, hs j, hcon i j hij, wc_one, wc_one, hij]
    exact hne0 fun k => hall k i0 j0 hdij
  obtain ⟨i, j, hij, hl⟩ := key
  rcases hd i with h | h
  · exact ⟨i, j, q, hij, hl, by rw [hq, h]; exact huw.symm, fun l => by rw [h, hq]; exact hd l⟩
  · exact ⟨i, j, p, hij, hl, by rw [hp, h]; exact huw, fun l => by rw [h, hp]; exact (hd l).symm⟩
theorem two_collide1 (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (hF : FRel G B)
    (i j k : V) (hij : G.degree i = G.degree j) (hl : wc G 2 i ≠ wc G 2 j)
    (hk : G.degree k ≠ G.degree i) (N : ℕ) (_hN : 1 ≤ N) (a a' b b' : V) (ha : Xf G a ≠ Xf G a')
    (hb : Xf G b ≠ Xf G b') (haa : ∀ m < N, wc G (m + 1) a = wc G (m + 1) a')
    (hbb : ∀ m < N, wc G (m + 1) b = wc G (m + 1) b') :
    ∀ m < N, wc G (m + 1) a = wc G (m + 1) b := by
  obtain ⟨A0, A1, A2, h⟩ := hF
  have hXij : Xf G i ≠ Xf G j := fun e => hl (by
    have e1 := congrArg (PowerSeries.coeff 1) e
    rw [Xf_coeff, Xf_coeff] at e1
    exact_mod_cast e1)
  have hPij : Pw G i ≠ Pw G j := fun e => hXij (by
    rw [Pw_eq, Pw_eq] at e
    exact mul_left_cancel₀ PowerSeries.X_ne_zero (add_left_cancel e))
  obtain ⟨α, hα, hA2⟩ := two_lead G B A0 A1 A2 h i j k hij hl hk
  have hψ : ((PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ) * A2 =
      ((PowerSeries.X : PowerSeries ℝ) : LaurentSeries ℝ) ^ 2 := by
    rw [hA2, ← PowerSeries.coe_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hα, mul_one]
    exact map_pow (HahnSeries.ofPowerSeries ℤ ℝ) _ _
  obtain ⟨U0, U1, U2, hU⟩ := frel_subst1 G hV i j hij hPij i k (fun e => hk e.symm) B hw A0 A1 A2 h (PowerSeries.X ^ 2 * α⁻¹)
    (by simp) hψ
  have hs : PowerSeries.HasSubst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  set XL : V → LaurentSeries ℝ := fun i => ((Xf G i : PowerSeries ℝ) : LaurentSeries ℝ) with hXL
  have hsl : ∀ x y : V, (U2 * (XL x + XL y) + U1) *
      ((Xf G x - Xf G y : PowerSeries ℝ) : LaurentSeries ℝ) =
      (((Xf G x - Xf G y).subst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : PowerSeries ℝ) :
        LaurentSeries ℝ) := by
    intro x y
    rw [PowerSeries.subst_sub hs, PowerSeries.coe_sub, PowerSeries.coe_sub, hU x, hU y]
    ring
  have hsame : ∀ x y : V, Xf G x ≠ Xf G y → ∀ M : ℕ, (∀ m < M, wc G (m + 1) x = wc G (m + 1) y) →
      ∃ g : PowerSeries ℝ, U2 * (XL x + XL y) + U1 =
        ((PowerSeries.X ^ M * g : PowerSeries ℝ) : LaurentSeries ℝ) := by
    intro x y hxy M hM
    have hD : Xf G x - Xf G y ≠ 0 := sub_ne_zero.mpr hxy
    obtain ⟨g, hg⟩ := subst_slope (φ := α⁻¹) hD ((Xf_dvd_iff G x y M).mpr hM)
    refine ⟨g, ?_⟩
    have hDL : ((Xf G x - Xf G y : PowerSeries ℝ) : LaurentSeries ℝ) ≠ 0 := fun h0 =>
      hD (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
    refine mul_right_cancel₀ hDL ?_
    rw [hsl x y, hg, PowerSeries.coe_mul]
  have hne : i ≠ j := fun e => hl (by rw [e])
  have hdn : (G.degree i : ℝ) - G.degree k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.symm)
  have hrn : PowerSeries.constantCoeff (Xf G i - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const]
  have hrn' : PowerSeries.constantCoeff (Xf G j - Xf G k) ≠ 0 := by
    rwa [map_sub, Xf_const, Xf_const, ← hij]
  obtain ⟨q, hq0, hq⟩ : ∃ q : PowerSeries ℝ, PowerSeries.constantCoeff q ≠ 0 ∧
      U2 = (q : LaurentSeries ℝ) := by
    obtain ⟨g, hg⟩ := hsame i j hXij 1 (fun m hm => by
      obtain rfl : m = 0 := by omega
      rw [wc_one, wc_one, hij])
    have f2 := slope_unit hrn (hsl i k)
    refine ⟨_, ?_, slope_unit (q := PowerSeries.X ^ 1 * g -
      (Xf G i - Xf G k).subst (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) * (Xf G i - Xf G k)⁻¹)
      hrn' ?_⟩
    · have hc : PowerSeries.constantCoeff ((Xf G i - Xf G k).subst
          (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) : PowerSeries ℝ) =
          PowerSeries.constantCoeff (Xf G i - Xf G k) :=
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by
          change PowerSeries.constantCoeff (PowerSeries.X ^ 2 * α⁻¹ : PowerSeries ℝ) = 0
          simp) _
      rw [map_mul, map_sub, map_mul, map_mul, hc, PowerSeries.constantCoeff_inv,
        PowerSeries.constantCoeff_inv, mul_inv_cancel₀ hrn]
      simpa using hrn'
    · rw [PowerSeries.coe_sub (PowerSeries.X ^ 1 * g), ← hg, ← f2, PowerSeries.coe_sub]
      ring
  obtain ⟨g, hg⟩ := hsame a a' ha N haa
  obtain ⟨g', hg'⟩ := hsame b b' hb N hbb
  have hqe : q * (Xf G a + Xf G a' - Xf G b - Xf G b') = PowerSeries.X ^ N * (g - g') := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    rw [mul_sub (PowerSeries.X ^ N : PowerSeries ℝ)]
    rw [PowerSeries.coe_mul, PowerSeries.coe_sub (PowerSeries.X ^ N * g), ← hg, ← hg', hq]
    simp only [PowerSeries.coe_sub, PowerSeries.coe_add]
    ring
  have hdv : (PowerSeries.X : PowerSeries ℝ) ^ N ∣ Xf G a + Xf G a' - Xf G b - Xf G b' := by
    refine ⟨q⁻¹ * (g - g'), ?_⟩
    linear_combination q⁻¹ * hqe - (Xf G a + Xf G a' - Xf G b - Xf G b') *
      PowerSeries.inv_mul_cancel q hq0
  intro m hm
  have h1 := PowerSeries.X_pow_dvd_iff.mp hdv m hm
  simp only [map_sub, map_add, Xf_coeff, ← haa m hm, ← hbb m hm] at h1
  have h2 : (wc G (m + 1) a : ℝ) = wc G (m + 1) b := by linarith
  exact_mod_cast h2
theorem rigid_three1 {V : Type} [Fintype V] (G : SimpleGraph V) (hV : 3 ≤ Fintype.card V)
    (B : V → V → ℝ)
    (hw : ∀ k i, ∑ j, B i j * (wc G k j : ℝ) = (wc G (k + 1) i : ℝ)) (hF : FRel G B)
    (h3 : 3 ≤ (Finset.univ.image fun i => G.degree i).card) :
    ∃ a b c : ℝ, (∀ i, (wc G 2 i : ℝ) = a * (G.degree i : ℝ) ^ 2 + b * (G.degree i : ℝ) + c) ∧
      ∀ i0 j0 : V, G.degree i0 = G.degree j0 → Xf G i0 ≠ Xf G j0 →
        ∃ (D1 D2 D3 : ℕ) (R3 k : ℝ), D1 < D2 ∧ D2 < D3 ∧ R3 ≠ 0 ∧ a ≠ 0 ∧
          (∀ i, G.degree i = D1 ∨ G.degree i = D2 ∨ G.degree i = D3) ∧
          (∃ i, G.degree i = D1) ∧ (∃ i, G.degree i = D2) ∧ (∃ i, G.degree i = D3) ∧
          ∀ i j, Xf G i ≠ Xf G j → G.degree i = G.degree j → ∃ r : ℕ, 1 ≤ r ∧
            (∀ m < r, wc G (m + 1) i = wc G (m + 1) j) ∧ wc G (r + 1) i ≠ wc G (r + 1) j ∧
            R3 * (((G.degree i : ℝ) - D2) * ((G.degree i : ℝ) - D3) +
              ((G.degree i : ℝ) - D1) * ((G.degree i : ℝ) - D3) +
              ((G.degree i : ℝ) - D1) * ((G.degree i : ℝ) - D2)) = r * k := by
  obtain ⟨A0, A1, A2, hA⟩ := hF
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq h3
  have hmem : ∀ k : Fin 3, ∃ i, G.degree i = S.orderEmbOfFin hScard k := fun k => by
    simpa using hS (S.orderEmbOfFin_mem hScard k)
  choose t ht using hmem
  have htmono : StrictMono fun k => G.degree (t k) := by
    intro a b hab
    simp only [ht]
    exact (S.orderEmbOfFin hScard).strictMono hab
  have htne : ∀ i j, i ≠ j → PowerSeries.constantCoeff (Xf G (t i)) ≠
      PowerSeries.constantCoeff (Xf G (t j)) := by
    intro i j h e
    rw [cc_Xf, cc_Xf] at e
    exact h (htmono.injective (by exact_mod_cast e))
  obtain ⟨p0, p1, p2, rfl, rfl, rfl⟩ := quad_lift (fun k => Xf G (t k)) (fun k => Yf G B (t k))
    htne A0 A1 A2 (fun k => hA (t k))
  have hA' : ∀ i, Yf G B i = p2 * Xf G i ^ 2 + p1 * Xf G i + p0 := fun i => by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    have := hA i
    push_cast
    exact this
  have hfirst : ∀ i, ∃ g, Yf G B i - Xf G i =
      PowerSeries.X * (PowerSeries.C (wc G 2 i : ℝ) + PowerSeries.X * g) := by
    intro i
    have h1 : PowerSeries.X ^ 2 ∣ Xf G i - PowerSeries.C (G.degree i : ℝ) -
        PowerSeries.X * PowerSeries.C (wc G 2 i : ℝ) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      interval_cases m
      · simp [cc_Xf]
      · simp [Xf, -map_natCast]
    obtain ⟨g, hg⟩ := h1
    refine ⟨g + ∑ j, PowerSeries.C (B i j) * Xf G j ^ 2, ?_⟩
    unfold Yf
    linear_combination hg
  obtain ⟨⟨q0, rfl⟩, ⟨q1, hq1⟩, ⟨q2, rfl⟩⟩ := quad_dvd (fun k => Xf G (t k)) htne p0 (p1 - 1) p2
    PowerSeries.X (fun k => by
      obtain ⟨g, hg⟩ := hfirst (t k)
      refine ⟨_, Eq.trans ?_ hg⟩
      linear_combination -hA' (t k))
  have hl : ∀ i, (wc G 2 i : ℝ) = PowerSeries.constantCoeff q2 * (G.degree i : ℝ) ^ 2 +
      PowerSeries.constantCoeff q1 * (G.degree i : ℝ) + PowerSeries.constantCoeff q0 := by
    intro i
    obtain ⟨g, hg⟩ := hfirst i
    have h1 : PowerSeries.C (wc G 2 i : ℝ) + PowerSeries.X * g =
        q2 * Xf G i ^ 2 + q1 * Xf G i + q0 := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
      linear_combination hA' i - hg + Xf G i * hq1
    have h2 := congrArg PowerSeries.constantCoeff h1
    simpa [cc_Xf] using h2
  refine ⟨PowerSeries.constantCoeff q2, PowerSeries.constantCoeff q1, PowerSeries.constantCoeff q0,
    hl, fun i0 j0 hdij hne0 => ?_⟩
  have hPne : Pw G i0 ≠ Pw G j0 := fun e => hne0 (by
    rw [Pw_eq, Pw_eq] at e
    exact mul_left_cancel₀ PowerSeries.X_ne_zero (add_left_cancel e))
  have hdb01 : G.degree (t 0) ≠ G.degree (t 1) := (htmono (show (0 : Fin 3) < 1 by decide)).ne
  have ha : PowerSeries.constantCoeff q2 ≠ 0 := by
    intro h0
    have haw := affine_walks G (PowerSeries.constantCoeff q1) (PowerSeries.constantCoeff q0)
      (fun i => by rw [hl i, h0]; ring) i0 j0 hdij
    exact hne0 (PowerSeries.ext fun m => by rw [Xf_coeff, Xf_coeff, haw (m + 1)])
  obtain ⟨s, hs⟩ : ∃ s, q2 * s = 1 :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)).exists_right_inv
  have hψ0 : PowerSeries.constantCoeff (PowerSeries.X * s : PowerSeries ℝ) = 0 := by simp
  obtain ⟨U0, U1, U2, hU⟩ := frel_subst1 G hV i0 j0 hdij hPne (t 0) (t 1) hdb01 B hw _ _ _ hA (PowerSeries.X * s) hψ0 (by
    rw [← PowerSeries.coe_mul, ← PowerSeries.coe_pow]
    congr 1
    linear_combination PowerSeries.X ^ 2 * hs)
  obtain ⟨U0, U1, U2, rfl, rfl, rfl⟩ := quad_lift (fun k => Xf G (t k)) (fun k => _)
    htne U0 U1 U2 (fun k => hU (t k))
  have hsub : PowerSeries.HasSubst (PowerSeries.X * s : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hψ0
  let σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := PowerSeries.substAlgHom hsub
  have hσX : σ PowerSeries.X = PowerSeries.X * s := PowerSeries.substAlgHom_X hsub
  have hU' : ∀ i, σ (Xf G i) = U2 * Xf G i ^ 2 + U1 * Xf G i + U0 := fun i => by
    have h1 : σ (Xf G i) = (Xf G i).subst (PowerSeries.X * s : PowerSeries ℝ) :=
      congrFun (PowerSeries.coe_substAlgHom hsub) _
    rw [h1]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℝ)
    have := hU i
    push_cast
    exact this
  have hne := hne0
  have hcc : PowerSeries.constantCoeff (Xf G i0) = PowerSeries.constantCoeff (Xf G j0) := by
    rw [cc_Xf, cc_Xf, hdij]
  rcases scale_sq σ s hσX (fun k => Xf G (t k)) htne U0 U1 U2 (fun k => hU' (t k)) _ _ hne hcc
    (hU' i0) (hU' j0) with h1 | h1
  · have hs1 := case_pos σ s hσX h1 (fun k => Xf G (t k)) htne U0 U1 U2 (fun k => hU' (t k)) _ _
      hne hcc (hU' i0) (hU' j0)
    refine absurd ?_ (frel_ne_eps1 G hV i0 j0 hdij hPne (t 0) (t 1) hdb01 B hw _ _ _ hA)
    rw [hs1, mul_one] at hs
    rw [hs, mul_one]
  · obtain ⟨R0, R1, R2, R3, k, hR3, hroot, hder⟩ := case_neg1 σ s hσX h1 (Xf G) t htne U0 U1 U2 hU'
      _ _ _ ha (fun i => by rw [cc_Xf]; simpa [Xf] using hl i)
    simp only [cc_Xf] at hroot hder
    have l12 : G.degree (t 0) < G.degree (t 1) := htmono (by decide)
    have l23 : G.degree (t 1) < G.degree (t 2) := htmono (by decide)
    have r1 := hroot (t 0)
    have r2 := hroot (t 1)
    have r3 := hroot (t 2)
    have c12 : (G.degree (t 0) : ℝ) < G.degree (t 1) := by exact_mod_cast l12
    have c23 : (G.degree (t 1) : ℝ) < G.degree (t 2) := by exact_mod_cast l23
    obtain ⟨f2, f1, f0⟩ : R2 = -R3 * ((G.degree (t 0) : ℝ) + G.degree (t 1) + G.degree (t 2)) ∧
        R1 = R3 * ((G.degree (t 0) : ℝ) * G.degree (t 1) + (G.degree (t 0) : ℝ) * G.degree (t 2) +
          (G.degree (t 1) : ℝ) * G.degree (t 2)) ∧
        R0 = -R3 * ((G.degree (t 0) : ℝ) * G.degree (t 1) * G.degree (t 2)) := by
      generalize (G.degree (t 0) : ℝ) = x at *
      generalize (G.degree (t 1) : ℝ) = y at *
      generalize (G.degree (t 2) : ℝ) = z at *
      have e1 : R3 * (x ^ 2 + x * y + y ^ 2) + R2 * (x + y) + R1 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr c12.ne)
        linear_combination r1 - r2
      have e2 : R3 * (y ^ 2 + y * z + z ^ 2) + R2 * (y + z) + R1 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr c23.ne)
        linear_combination r2 - r3
      have e3 : R3 * (x + y + z) + R2 = 0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr (c12.trans c23).ne)
        linear_combination e1 - e2
      have g2 : R2 = -R3 * (x + y + z) := by linear_combination e3
      have g1 : R1 = R3 * (x * y + x * z + y * z) := by
        rw [g2] at e1; linear_combination e1
      refine ⟨g2, g1, ?_⟩
      rw [g2, g1] at r1; linear_combination r1
    have hD : ∀ i, G.degree i = G.degree (t 0) ∨ G.degree i = G.degree (t 1) ∨
        G.degree i = G.degree (t 2) := by
      intro i
      have h := hroot i
      have h' : R3 * (((G.degree i : ℝ) - G.degree (t 0)) * (((G.degree i : ℝ) - G.degree (t 1)) *
          ((G.degree i : ℝ) - G.degree (t 2)))) = 0 := by
        rw [f2, f1, f0] at h; linear_combination h
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h hR3
      rcases mul_eq_zero.mp h with h | h
      · left; exact_mod_cast sub_eq_zero.mp h
      rcases mul_eq_zero.mp h with h | h
      · right; left; exact_mod_cast sub_eq_zero.mp h
      · right; right; exact_mod_cast sub_eq_zero.mp h
    refine ⟨G.degree (t 0), G.degree (t 1), G.degree (t 2), R3, k, l12, l23, hR3, ha, hD,
      ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, fun i j hij' e => ?_⟩
    obtain ⟨r, v, hr, hv, hrv, hk⟩ := hder i j hij' (by rw [e])
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · intro m hm
      have e1 := congrArg (PowerSeries.coeff m) hrv
      rw [map_sub, Xf_coeff, Xf_coeff, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at e1
      exact_mod_cast sub_eq_zero.mp e1
    · intro h0
      have e1 := congrArg (PowerSeries.coeff r) hrv
      rw [map_sub, Xf_coeff, Xf_coeff, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        h0, sub_self] at e1
      exact hv (by simpa using e1.symm)
    · rw [← hk, f2, f1]; ring
end Recon.Checked.L_found_one_twin_pair__pair_rigidity
namespace Recon.Checked.L_found_one_twin_pair__pair_rigidity
open Classical Polynomial
def WEq {V : Type} [Fintype V] (G : SimpleGraph V) (i j : V) : Prop := ∀ k, wc G k i = wc G k j
def OneRep {V : Type} [Fintype V] (G : SimpleGraph V) (a0 b0 : V) : Prop :=
  ∀ i j, WEq G i j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)
def Rigidity1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 12 ≤ Fintype.card V →
    (∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) →
    ∀ B : V → V → ℝ,
      (∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j) →
      ¬ ∃ α β γ : Hyperreal, ∀ i,
        ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ
def AntiEnd : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 8 ≤ Fintype.card V →
    (∀ i j, G.degree i = G.degree j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) →
    (∃ a b c : ℝ, ∀ i, (wc G 2 i : ℝ) = a * (G.degree i : ℝ) ^ 2 + b * (G.degree i : ℝ) + c) →
    False
def ThreeEnd : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 8 ≤ Fintype.card V →
    OneRep G a0 b0 →
    ∀ (D1 D2 D3 : ℕ) (R3 k a b c : ℝ), D1 < D2 → D2 < D3 → R3 ≠ 0 → a ≠ 0 →
    (∀ i, G.degree i = D1 ∨ G.degree i = D2 ∨ G.degree i = D3) →
    (∃ i, G.degree i = D1) → (∃ i, G.degree i = D2) → (∃ i, G.degree i = D3) →
    (∀ i, (wc G 2 i : ℝ) = a * (G.degree i : ℝ) ^ 2 + b * (G.degree i : ℝ) + c) →
    (∀ i j, ¬ WEq G i j → G.degree i = G.degree j → ∃ r : ℕ, 1 ≤ r ∧
      (∀ m < r, wc G (m + 1) i = wc G (m + 1) j) ∧ wc G (r + 1) i ≠ wc G (r + 1) j ∧
      R3 * (((G.degree i : ℝ) - D2) * ((G.degree i : ℝ) - D3) +
        ((G.degree i : ℝ) - D1) * ((G.degree i : ℝ) - D3) +
        ((G.degree i : ℝ) - D1) * ((G.degree i : ℝ) - D2)) = r * k) →
    False
def TwoEnd : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 12 ≤ Fintype.card V →
    OneRep G a0 b0 →
    ∀ i j k : V, G.degree i = G.degree j → wc G 2 i ≠ wc G 2 j → G.degree k ≠ G.degree i →
    (∀ l, G.degree l = G.degree i ∨ G.degree l = G.degree k) →
    (∀ N, 1 ≤ N → ∀ a a' b b' : V, ¬ WEq G a a' → ¬ WEq G b b' →
      (∀ m < N, wc G (m + 1) a = wc G (m + 1) a') →
      (∀ m < N, wc G (m + 1) b = wc G (m + 1) b') →
      ∀ m < N, wc G (m + 1) a = wc G (m + 1) b) →
    False
theorem rigidity1_of (hA : AntiEnd) (hT : ThreeEnd) (h2 : TwoEnd) : Rigidity1 := by
  intro V _ G a0 b0 hV hx B hB hrel
  have hW1 : OneRep G a0 b0 := fun i j h => hx i j (xs_eq_of_wc G i j h)
  have hXne : ∀ i j, i ≠ j → i ≠ b0 → j ≠ b0 → Xf G i ≠ Xf G j := by
    intro i j hij hi hj e
    rcases hW1 i j (Xf_inj G e) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact hij h
    · exact hj h
    · exact hi h
  have hXw : ∀ i j, Xf G i = Xf G j ↔ WEq G i j := fun i j =>
    ⟨fun e => Xf_inj G e, fun h => PowerSeries.ext fun m => by rw [Xf_coeff, Xf_coeff, h (m + 1)]⟩
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp
    (show 2 < (Finset.univ.erase b0).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  have hp' := Finset.ne_of_mem_erase hp
  have hq' := Finset.ne_of_mem_erase hq
  have hr' := Finset.ne_of_mem_erase hr
  have hF := rigid_bridge1 G (by omega) p q r (hXne p q hpq hp' hq') (hXne p r hpr hp' hr')
    (hXne q r hqr hq' hr') B hB hrel
  have hw := rigid_walks G B hB
  rcases Nat.lt_or_ge (Finset.univ.image fun i => G.degree i).card 2 with h1 | h1
  · have hreg : ∀ x y, G.degree x = G.degree y := fun x y =>
      Finset.card_le_one.mp (by omega : (Finset.univ.image fun i => G.degree i).card ≤ 1)
        (G.degree x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
        (G.degree y) (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    exact hXne p q hpq hp' hq' ((hXw p q).mpr fun k => regular_walks G hreg k p q)
  rcases Nat.lt_or_ge (Finset.univ.image fun i => G.degree i).card 3 with h3 | h3
  · have h2c : (Finset.univ.image fun i => G.degree i).card = 2 := by omega
    obtain ⟨i0, j0, hd0, hn0⟩ : ∃ i0 j0, G.degree i0 = G.degree j0 ∧ Xf G i0 ≠ Xf G j0 := by
      obtain ⟨u, w, huw, him⟩ := Finset.card_eq_two.mp h2c
      have hd : ∀ l, G.degree l = u ∨ G.degree l = w := fun l => by
        have := Finset.mem_image_of_mem (fun i => G.degree i) (Finset.mem_univ l)
        rw [him] at this
        simpa using this
      by_cases e1 : G.degree p = G.degree q
      · exact ⟨p, q, e1, hXne p q hpq hp' hq'⟩
      by_cases e2 : G.degree p = G.degree r
      · exact ⟨p, r, e2, hXne p r hpr hp' hr'⟩
      · refine ⟨q, r, ?_, hXne q r hqr hq' hr'⟩
        rcases hd p with a | a <;> rcases hd q with b | b <;> rcases hd r with c | c <;> omega
    obtain ⟨i, j, k, hij, hl, hk, hall⟩ := two_vary1 G (by omega) i0 j0 hd0
      (fun h => hn0 ((hXw i0 j0).mpr h)) h2c
    refine h2 V G a0 b0 hV hW1 i j k hij hl hk hall ?_
    intro N hN a a' b b' ha hb haa hbb
    exact two_collide1 G (by omega) B hw hF i j k hij hl hk N hN a a' b b'
      (fun e => ha ((hXw a a').mp e)) (fun e => hb ((hXw b b').mp e)) haa hbb
  · obtain ⟨a, b, c, hl, hrest⟩ := rigid_three1 G (by omega) B hw hF h3
    by_cases hex : ∃ i0 j0, G.degree i0 = G.degree j0 ∧ Xf G i0 ≠ Xf G j0
    · obtain ⟨i0, j0, hd0, hn0⟩ := hex
      obtain ⟨D1, D2, D3, R3, k, h12, h23, hR3, ha, hD, e1, e2, e3, hder⟩ := hrest i0 j0 hd0 hn0
      exact hT V G a0 b0 (by omega) hW1 D1 D2 D3 R3 k a b c h12 h23 hR3 ha hD e1 e2 e3 hl
        (fun i j hwd hdeg => hder i j (fun e => hwd ((hXw i j).mp e)) hdeg)
    · push Not at hex
      exact hA V G a0 b0 (by omega) (fun i j hdeg => hW1 i j ((hXw i j).mp (hex i j hdeg))) ⟨a, b, c, hl⟩
noncomputable def Pd (D1 D2 D3 : ℕ) (d : ℝ) : ℝ :=
  (d - D2) * (d - D3) + (d - D1) * (d - D3) + (d - D1) * (d - D2)
set_option maxHeartbeats 4000000 in
theorem three_end : ThreeEnd := by
  intro V _ G a0 b0 hV hW1 D1 D2 D3 R3 k a b c h12 h23 hR3 ha hD e1 e2 e3 hl hder
  obtain ⟨m1, d1⟩ := e1
  obtain ⟨m2, d2⟩ := e2
  obtain ⟨m3, d3⟩ := e3
  have hp : (0 : ℝ) < (D2 : ℝ) - D1 := sub_pos.mpr (by exact_mod_cast h12)
  have hq : (0 : ℝ) < (D3 : ℝ) - D2 := sub_pos.mpr (by exact_mod_cast h23)
  have hpq : (0 : ℝ) < (D3 : ℝ) - D1 := by linarith
  have hcl : ∀ i j, G.degree i = G.degree j → wc G 2 i = wc G 2 j := by
    intro i j h
    have : (wc G 2 i : ℝ) = wc G 2 j := by rw [hl i, hl j, h]
    exact_mod_cast this
  let N : ℕ → V → ℤ := fun D i => ∑ j, if G.degree j = D then aE ℤ G i j else 0
  have hsum : ∀ f : V → ℤ, (∀ i j, G.degree i = G.degree j → f i = f j) → ∀ i,
      ∑ j, aE ℤ G i j * f j = f m1 * N D1 i + f m2 * N D2 i + f m3 * N D3 i := by
    intro f hf i
    simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hD j with h | h | h
    · rw [hf j m1 (h.trans d1.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [hf j m2 (h.trans d2.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [hf j m3 (h.trans d3.symm), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hdeg : ∀ i, (G.degree i : ℤ) = N D1 i + N D2 i + N D3 i := by
    intro i
    have := hsum (fun _ => 1) (fun _ _ _ => rfl) i
    rw [← wc_one, show wc G 1 i = ∑ j, aE ℤ G i j * 1 from rfl, this]; ring
  have htwo : ∀ i, wc G 2 i = D1 * N D1 i + D2 * N D2 i + D3 * N D3 i := by
    intro i
    have := hsum (wc G 1) (fun i j h => by rw [wc_one, wc_one, h]) i
    rw [show wc G 2 i = ∑ j, aE ℤ G i j * wc G 1 j from rfl, this, wc_one, wc_one, wc_one,
      d1, d2, d3]
  have hthree : ∀ i, wc G 3 i =
      wc G 2 m1 * N D1 i + wc G 2 m2 * N D2 i + wc G 2 m3 * N D3 i := by
    intro i
    have := hsum (wc G 2) hcl i
    rw [show wc G 3 i = ∑ j, aE ℤ G i j * wc G 2 j from rfl, this]
  have hlin : ∀ i j, G.degree i = G.degree j →
      ((D3 : ℤ) - D1) * (N D1 i - N D1 j) = -((D3 : ℤ) - D2) * (N D2 i - N D2 j) ∧
      ((D3 : ℤ) - D1) * (N D3 i - N D3 j) = -((D2 : ℤ) - D1) * (N D2 i - N D2 j) := by
    intro i j h
    have a1 := hdeg i
    have a2 := hdeg j
    have b1 := htwo i
    have b2 := htwo j
    have hc := hcl i j h
    have hd' : (G.degree i : ℤ) = G.degree j := by exact_mod_cast h
    constructor
    · linear_combination (D3 : ℤ) * (a2 - a1) + (b1 - b2) + (D3 : ℤ) * hd' - hc
    · linear_combination hc - (b1 - b2) - (D1 : ℤ) * (a2 - a1) - (D1 : ℤ) * hd'
  have hw3 : ∀ i j, G.degree i = G.degree j →
      ((wc G 3 i : ℝ) - wc G 3 j) * ((D3 : ℝ) - D1) =
        -a * ((D2 : ℝ) - D1) * ((D3 : ℝ) - D2) * ((D3 : ℝ) - D1) *
          ((N D2 i : ℝ) - N D2 j) := by
    intro i j h
    have t1 : (wc G 3 i : ℝ) = (wc G 2 m1 : ℝ) * N D1 i + (wc G 2 m2 : ℝ) * N D2 i +
        (wc G 2 m3 : ℝ) * N D3 i := by exact_mod_cast hthree i
    have t2 : (wc G 3 j : ℝ) = (wc G 2 m1 : ℝ) * N D1 j + (wc G 2 m2 : ℝ) * N D2 j +
        (wc G 2 m3 : ℝ) * N D3 j := by exact_mod_cast hthree j
    obtain ⟨l1, l3⟩ := hlin i j h
    have l1' : ((D3 : ℝ) - D1) * ((N D1 i : ℝ) - N D1 j) =
        -((D3 : ℝ) - D2) * ((N D2 i : ℝ) - N D2 j) := by exact_mod_cast l1
    have l3' : ((D3 : ℝ) - D1) * ((N D3 i : ℝ) - N D3 j) =
        -((D2 : ℝ) - D1) * ((N D2 i : ℝ) - N D2 j) := by exact_mod_cast l3
    have q1 := hl m1
    have q2 := hl m2
    have q3 := hl m3
    rw [d1] at q1
    rw [d2] at q2
    rw [d3] at q3
    rw [t1, t2, q1, q2, q3]
    linear_combination (a * (D1 : ℝ) ^ 2 + b * D1 + c) * l1' + (a * (D3 : ℝ) ^ 2 + b * D3 + c) * l3'
  have K2 : ∀ i j, G.degree i = G.degree j → N D2 i ≠ N D2 j → wc G 3 i ≠ wc G 3 j := by
    intro i j h hN e
    have h1 := hw3 i j h
    rw [e, sub_self, zero_mul] at h1
    have h2 : ((N D2 i : ℝ) - N D2 j) = 0 := by
      have h3 : -a * ((D2 : ℝ) - D1) * ((D3 : ℝ) - D2) * ((D3 : ℝ) - D1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hp.ne') hq.ne') hpq.ne'
      exact (mul_eq_zero.mp h1.symm).resolve_left h3
    exact hN (by exact_mod_cast sub_eq_zero.mp h2)
  have K3 : ∀ i j, G.degree i = G.degree j → N D2 i = N D2 j → wc G 3 i = wc G 3 j := by
    intro i j h hN
    have h1 := hw3 i j h
    rw [hN, sub_self, mul_zero] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right hpq.ne'
    exact_mod_cast sub_eq_zero.mp h2
  have hwd : ∀ x y, x ≠ y → x ≠ b0 → y ≠ b0 → ¬ WEq G x y := by
    intro x y hxy hx hy h
    rcases hW1 x y h with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy h
    · exact hy h
    · exact hx h
  have hpair : ∀ x y, ¬ WEq G x y → G.degree x = G.degree y → ∃ r : ℕ, 2 ≤ r ∧
      (N D2 x ≠ N D2 y → r = 2) ∧ (N D2 x = N D2 y → 3 ≤ r) ∧
      R3 * Pd D1 D2 D3 (G.degree x) = r * k := by
    intro x y hw hxy
    obtain ⟨r, hr, heq, hne, hk⟩ := hder x y hw hxy
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have : r = 1 := by omega
      subst this
      exact hne (hcl x y hxy)
    refine ⟨r, hr2, fun hN => ?_, fun hN => ?_, hk⟩
    · by_contra h2
      exact K2 x y hxy hN (heq 2 (by omega))
    · by_contra h3
      have : r = 2 := by omega
      subst this
      exact hne (K3 x y hxy hN)
  have hP1 : ∀ x, G.degree x = D1 → ∀ r : ℕ, R3 * Pd D1 D2 D3 (G.degree x) = r * k →
      R3 * (((D2 : ℝ) - D1) * ((D3 : ℝ) - D1)) = r * k := by
    intro x hx r h
    rw [hx] at h
    unfold Pd at h
    linear_combination h
  have hP2 : ∀ x, G.degree x = D2 → ∀ r : ℕ, R3 * Pd D1 D2 D3 (G.degree x) = r * k →
      R3 * (-(((D2 : ℝ) - D1) * ((D3 : ℝ) - D2))) = r * k := by
    intro x hx r h
    rw [hx] at h
    unfold Pd at h
    linear_combination h
  have hP3 : ∀ x, G.degree x = D3 → ∀ r : ℕ, R3 * Pd D1 D2 D3 (G.degree x) = r * k →
      R3 * (((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) = r * k := by
    intro x hx r h
    rw [hx] at h
    unfold Pd at h
    linear_combination h
  have hs12 : ∀ r1 r2 : ℕ, R3 * (((D2 : ℝ) - D1) * ((D3 : ℝ) - D1)) = r1 * k →
      R3 * (-(((D2 : ℝ) - D1) * ((D3 : ℝ) - D2))) = r2 * k → False := by
    intro r1 r2 f1 f2
    have h1 : (r1 : ℝ) * r2 * k ^ 2 +
        R3 ^ 2 * (((D2 : ℝ) - D1) ^ 2 * ((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) = 0 := by
      linear_combination (-(r2 * k)) * f1 - (R3 * (((D2 : ℝ) - D1) * ((D3 : ℝ) - D1))) * f2
    have h2 : 0 ≤ (r1 : ℝ) * r2 * k ^ 2 := by positivity
    have h3 : 0 < R3 ^ 2 * (((D2 : ℝ) - D1) ^ 2 * ((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (pow_pos hp 2) hpq) hq)
    linarith
  have hs32 : ∀ r3 r2 : ℕ, R3 * (((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) = r3 * k →
      R3 * (-(((D2 : ℝ) - D1) * ((D3 : ℝ) - D2))) = r2 * k → False := by
    intro r3 r2 f3 f2
    have h1 : (r3 : ℝ) * r2 * k ^ 2 +
        R3 ^ 2 * (((D3 : ℝ) - D2) ^ 2 * ((D3 : ℝ) - D1) * ((D2 : ℝ) - D1)) = 0 := by
      linear_combination (-(r2 * k)) * f3 - (R3 * (((D3 : ℝ) - D1) * ((D3 : ℝ) - D2))) * f2
    have h2 : 0 ≤ (r3 : ℝ) * r2 * k ^ 2 := by positivity
    have h3 : 0 < R3 ^ 2 * (((D3 : ℝ) - D2) ^ 2 * ((D3 : ℝ) - D1) * ((D2 : ℝ) - D1)) :=
      mul_pos (by positivity) (mul_pos (mul_pos (pow_pos hq 2) hpq) hp)
    linarith
  have hsame : ∀ (r1 r2 : ℕ) (cc : ℝ), cc ≠ 0 → R3 * cc = r1 * k → R3 * cc = r2 * k →
      r1 = r2 := by
    intro r1 r2 cc hc f1 f2
    have hk : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at f1
      exact mul_ne_zero hR3 hc f1
    have : (r1 : ℝ) = r2 := mul_right_cancel₀ hk (f1.symm.trans f2)
    exact_mod_cast this
  let T : ℕ → Finset V := fun D => (Finset.univ.erase b0).filter fun i => G.degree i = D
  have hmemT : ∀ D x, x ∈ T D ↔ x ≠ b0 ∧ G.degree x = D := by
    intro D x
    simp [T]
  have hcardT : (T D1).card + (T D2).card + (T D3).card + 1 = Fintype.card V := by
    have h1 : ∀ i ∈ Finset.univ.erase b0, ((if G.degree i = D1 then 1 else 0) +
        (if G.degree i = D2 then 1 else 0) + (if G.degree i = D3 then 1 else 0) : ℕ) = 1 := by
      intro i _
      rcases hD i with h | h | h
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [T, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl h1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul, mul_one]
    have : 0 < Fintype.card V := by omega
    omega
  have hNb : ∀ D x, 0 ≤ N D x ∧ N D x ≤ ((T D).card : ℤ) + 1 := by
    intro D x
    have h0 : 0 ≤ N D x := Finset.sum_nonneg fun j _ => by
      unfold aE; split_ifs <;> norm_num
    have h1 : N D x ≤ ((Finset.univ.filter fun j => G.degree j = D).card : ℤ) := by
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_le_sum fun j _ => by unfold aE; split_ifs <;> norm_num
    have h2 : (Finset.univ.filter fun j => G.degree j = D) ⊆ insert b0 (T D) := by
      intro j hj
      by_cases h : j = b0
      · simp [h]
      · exact Finset.mem_insert_of_mem ((hmemT D j).mpr ⟨h, (Finset.mem_filter.mp hj).2⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
    have h4 : ((Finset.univ.filter fun j => G.degree j = D).card : ℤ) ≤ ((T D).card : ℤ) + 1 := by
      exact_mod_cast h3
    exact ⟨h0, h1.trans h4⟩
  obtain ⟨i0, j0, hd0, hN0⟩ : ∃ i0 j0, G.degree i0 = G.degree j0 ∧ N D2 i0 ≠ N D2 j0 := by
    by_contra hcon
    push Not at hcon
    have hz : ((D3 : ℤ) - D1) ≠ 0 := by omega
    have hNall : ∀ i j, G.degree i = G.degree j →
        N D1 i = N D1 j ∧ N D2 i = N D2 j ∧ N D3 i = N D3 j := by
      intro i j h
      obtain ⟨l1, l3⟩ := hlin i j h
      rw [hcon i j h, sub_self, mul_zero] at l1 l3
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l1).resolve_left hz), hcon i j h,
        sub_eq_zero.mp ((mul_eq_zero.mp l3).resolve_left hz)⟩
    have hall : ∀ k i j, G.degree i = G.degree j → wc G k i = wc G k j := by
      intro k
      induction k with
      | zero => intro i j _; rfl
      | succ k ih =>
        intro i j hij
        obtain ⟨n1, n2, n3⟩ := hNall i j hij
        rw [show wc G (k + 1) i = ∑ u, aE ℤ G i u * wc G k u from rfl,
          show wc G (k + 1) j = ∑ u, aE ℤ G j u * wc G k u from rfl, hsum _ ih i, hsum _ ih j,
          n1, n2, n3]
    have hbig : ∀ D, (T D).card ≤ 1 := fun D => Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hxy
      obtain ⟨hx1, hx2⟩ := (hmemT D x).mp hx
      obtain ⟨hy1, hy2⟩ := (hmemT D y).mp hy
      exact hwd x y hxy hx1 hy1 (fun k => hall k x y (hx2.trans hy2.symm))
    have := hbig D1
    have := hbig D2
    have := hbig D3
    omega
  have hw0 : ¬ WEq G i0 j0 := fun h => K2 i0 j0 hd0 hN0 (h 3)
  obtain ⟨r0, -, hr0a, -, hk0⟩ := hpair i0 j0 hw0 hd0
  have hr02 := hr0a hN0
  subst hr02
  have hDv : ∀ x y, G.degree x = G.degree y → N D2 x - N D2 y = 1 → False := by
    intro x y h h1
    obtain ⟨l1, -⟩ := hlin x y h
    rw [h1] at l1
    have hu : (0 : ℤ) < (D3 : ℤ) - D2 := by omega
    have huw : (D3 : ℤ) - D2 < (D3 : ℤ) - D1 := by omega
    rcases le_or_gt 0 (N D1 x - N D1 y) with h' | h'
    · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1) h']
    · nlinarith [mul_le_mul_of_nonneg_left (by omega : N D1 x - N D1 y ≤ -1)
        (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1)]
  have hfin : (T D2).card ≤ 1 → R3 * (((D2 : ℝ) - D1) * ((D3 : ℝ) - D1)) = (2 : ℕ) * k ∨
      R3 * (((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) = (2 : ℕ) * k → False := by
    intro hT2 hk13
    have hN2 : ∀ x, 0 ≤ N D2 x ∧ N D2 x ≤ 2 := fun x =>
      ⟨(hNb D2 x).1, by have := (hNb D2 x).2; omega⟩
    have hmid : D1 + D3 = 2 * D2 := by
      have b1 := hN2 i0
      have b2 := hN2 j0
      obtain ⟨l1, -⟩ := hlin i0 j0 hd0
      have n1 : N D2 i0 - N D2 j0 ≠ 1 := fun h => hDv i0 j0 hd0 h
      have n2 : N D2 j0 - N D2 i0 ≠ 1 := fun h => hDv j0 i0 hd0.symm h
      have hδ : N D2 i0 - N D2 j0 = 2 ∨ N D2 i0 - N D2 j0 = -2 := by omega
      have hu : (0 : ℤ) < (D3 : ℤ) - D2 := by omega
      have huw : (D3 : ℤ) - D2 < (D3 : ℤ) - D1 := by omega
      rcases hδ with h | h
      · rw [h] at l1
        have h5 : N D1 i0 - N D1 j0 = -1 := by
          rcases lt_trichotomy (N D1 i0 - N D1 j0) (-1) with h' | h' | h'
          · nlinarith [mul_le_mul_of_nonneg_left (by omega : N D1 i0 - N D1 j0 ≤ -2)
              (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1)]
          · exact h'
          · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1)
              (by omega : 0 ≤ N D1 i0 - N D1 j0)]
        rw [h5] at l1
        omega
      · rw [h] at l1
        have h5 : N D1 i0 - N D1 j0 = 1 := by
          rcases lt_trichotomy (N D1 i0 - N D1 j0) 1 with h' | h' | h'
          · nlinarith [mul_le_mul_of_nonneg_left (by omega : N D1 i0 - N D1 j0 ≤ 0)
              (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1)]
          · exact h'
          · nlinarith [mul_le_mul_of_nonneg_left (by omega : 2 ≤ N D1 i0 - N D1 j0)
              (by omega : (0 : ℤ) ≤ (D3 : ℤ) - D1)]
        rw [h5] at l1
        omega
    have hm' : (D3 : ℝ) - D2 = (D2 : ℝ) - D1 := by
      have : ((D1 + D3 : ℕ) : ℝ) = ((2 * D2 : ℕ) : ℝ) := by rw [hmid]
      push_cast at this
      linarith
    have hk1 : R3 * (((D2 : ℝ) - D1) * ((D3 : ℝ) - D1)) = (2 : ℕ) * k := by
      rcases hk13 with h | h
      · exact h
      · rw [hm'] at h; linear_combination h
    have hk3 : R3 * (((D3 : ℝ) - D1) * ((D3 : ℝ) - D2)) = (2 : ℕ) * k := by
      rw [hm']; linear_combination hk1
    have htri : ∀ x y z, G.degree x = G.degree y → G.degree x = G.degree z →
        N D2 x ≠ N D2 y → N D2 x ≠ N D2 z → N D2 y ≠ N D2 z → False := by
      intro x y z hxy hxz n1 n2 n3
      have b1 := hN2 x
      have b2 := hN2 y
      have b3 := hN2 z
      have : N D2 x - N D2 y = 1 ∨ N D2 y - N D2 x = 1 ∨ N D2 x - N D2 z = 1 ∨
          N D2 z - N D2 x = 1 ∨ N D2 y - N D2 z = 1 ∨ N D2 z - N D2 y = 1 := by omega
      rcases this with h | h | h | h | h | h
      · exact hDv x y hxy h
      · exact hDv y x hxy.symm h
      · exact hDv x z hxz h
      · exact hDv z x hxz.symm h
      · exact hDv y z (hxy.symm.trans hxz) h
      · exact hDv z y (hxz.symm.trans hxy) h
    have hout : ∀ (D : ℕ) (cD : ℝ), cD ≠ 0 → R3 * cD = (2 : ℕ) * k →
        (∀ x, G.degree x = D → ∀ r : ℕ, R3 * Pd D1 D2 D3 (G.degree x) = r * k →
          R3 * cD = r * k) → (T D).card ≤ 2 := by
      intro D cD hc h2k hconv
      by_contra hcard
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (T D).card)
      obtain ⟨hx1, hx2⟩ := (hmemT D x).mp hx
      obtain ⟨hy1, hy2⟩ := (hmemT D y).mp hy
      obtain ⟨hz1, hz2⟩ := (hmemT D z).mp hz
      have hne : ∀ u v, u ≠ v → u ≠ b0 → v ≠ b0 → G.degree u = D → G.degree v = D →
          N D2 u ≠ N D2 v := by
        intro u v huv hu1 hv1 hu2 hv2 hNeq
        obtain ⟨r, -, -, hr3, hk⟩ := hpair u v (hwd u v huv hu1 hv1) (hu2.trans hv2.symm)
        have e1 := hsame r 2 cD hc (hconv u hu2 r hk) h2k
        have e2 := hr3 hNeq
        omega
      exact htri x y z (hx2.trans hy2.symm) (hx2.trans hz2.symm) (hne x y hxy hx1 hy1 hx2 hy2)
        (hne x z hxz hx1 hz1 hx2 hz2) (hne y z hyz hy1 hz1 hy2 hz2)
    have hT1 := hout D1 _ (mul_pos hp hpq).ne' hk1 hP1
    have hT3 := hout D3 _ (mul_pos hpq hq).ne' hk3 hP3
    omega
  rcases hD i0 with h0 | h0 | h0
  ·
    have hk1 := hP1 i0 h0 2 hk0
    refine hfin (Finset.card_le_one.mpr fun x hx y hy => ?_) (Or.inl hk1)
    by_contra hxy
    obtain ⟨hx1, hx2⟩ := (hmemT D2 x).mp hx
    obtain ⟨hy1, hy2⟩ := (hmemT D2 y).mp hy
    obtain ⟨r, -, -, -, hk⟩ := hpair x y (hwd x y hxy hx1 hy1) (hx2.trans hy2.symm)
    exact hs12 2 r hk1 (hP2 x hx2 r hk)
  ·
    have hk2 := hP2 i0 h0 2 hk0
    have hT1 : (T D1).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hxy
      obtain ⟨hx1, hx2⟩ := (hmemT D1 x).mp hx
      obtain ⟨hy1, hy2⟩ := (hmemT D1 y).mp hy
      obtain ⟨r, -, -, -, hk⟩ := hpair x y (hwd x y hxy hx1 hy1) (hx2.trans hy2.symm)
      exact hs12 r 2 (hP1 x hx2 r hk) hk2
    have hT3 : (T D3).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hxy
      obtain ⟨hx1, hx2⟩ := (hmemT D3 x).mp hx
      obtain ⟨hy1, hy2⟩ := (hmemT D3 y).mp hy
      obtain ⟨r, -, -, -, hk⟩ := hpair x y (hwd x y hxy hx1 hy1) (hx2.trans hy2.symm)
      exact hs32 r 2 (hP3 x hx2 r hk) hk2
    have hN1 : ∀ x, 0 ≤ N D1 x ∧ N D1 x ≤ 2 := fun x =>
      ⟨(hNb D1 x).1, by have := (hNb D1 x).2; omega⟩
    have hinj : Set.InjOn (N D1) (T D2 : Set V) := by
      intro x hx y hy hxy
      by_contra hne
      obtain ⟨hx1, hx2⟩ := (hmemT D2 x).mp (Finset.mem_coe.mp hx)
      obtain ⟨hy1, hy2⟩ := (hmemT D2 y).mp (Finset.mem_coe.mp hy)
      obtain ⟨r, -, -, hr3, hk⟩ := hpair x y (hwd x y hne hx1 hy1) (hx2.trans hy2.symm)
      have e1 := hsame r 2 _ (neg_ne_zero.mpr (mul_pos hp hq).ne') (hP2 x hx2 r hk) hk2
      have hN2ne : N D2 x ≠ N D2 y := fun h => by have := hr3 h; omega
      obtain ⟨l1, -⟩ := hlin x y (hx2.trans hy2.symm)
      have hxy' : N D1 x = N D1 y := hxy
      rw [hxy', sub_self, mul_zero] at l1
      rcases mul_eq_zero.mp l1.symm with h | h
      · omega
      · exact hN2ne (sub_eq_zero.mp h)
    have hcard := Finset.card_le_card_of_injOn (N D1) (t := Finset.Icc (0 : ℤ) 2)
      (fun x _ => Finset.mem_Icc.mpr (hN1 x)) hinj
    have h3 : (Finset.Icc (0 : ℤ) 2).card = 3 := by decide
    omega
  ·
    have hk3 := hP3 i0 h0 2 hk0
    refine hfin (Finset.card_le_one.mpr fun x hx y hy => ?_) (Or.inr hk3)
    by_contra hxy
    obtain ⟨hx1, hx2⟩ := (hmemT D2 x).mp hx
    obtain ⟨hy1, hy2⟩ := (hmemT D2 y).mp hy
    obtain ⟨r, -, -, -, hk⟩ := hpair x y (hwd x y hxy hx1 hy1) (hx2.trans hy2.symm)
    exact hs32 2 r hk3 (hP2 x hx2 r hk)
set_option maxHeartbeats 4000000 in
theorem anti_end : AntiEnd := by
  intro V _ G a0 b0 hV hdeg hq
  obtain ⟨a, b, c, hl⟩ := hq
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 8 := ⟨Fintype.card V - 8, by omega⟩
  have haE1 : ∀ i j, G.Adj i j → aE ℤ G i j = 1 := fun i j h => ite_eq_left h
  have haE0 : ∀ i j, ¬ G.Adj i j → aE ℤ G i j = 0 := fun i j h => ite_eq_right h
  have hw2 : ∀ i, wc G 2 i = ∑ j, aE ℤ G i j * (G.degree j : ℤ) := by
    intro i
    rw [show wc G 2 i = ∑ j, aE ℤ G i j * wc G 1 j from rfl]
    exact Finset.sum_congr rfl fun j _ => by rw [wc_one]
  have hfull : ∀ (z : V) (X : Finset V), z ∉ X → (∀ x ∈ X, ¬ G.Adj z x) →
      G.degree z + X.card + 1 = Fintype.card V → ∀ v, v ≠ z → v ∉ X → G.Adj z v := by
    intro z X hzX hX hcard v hvz hvX
    have hsub : G.neighborFinset z ⊆ (Finset.univ.erase z) \ X := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw.ne', Finset.mem_univ _⟩,
        fun h => hX w h hw⟩
    have hXsub : X ⊆ Finset.univ.erase z := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hzX (h ▸ hx), Finset.mem_univ _⟩
    have hc : ((Finset.univ.erase z) \ X).card = G.degree z := by
      rw [Finset.card_sdiff_of_subset hXsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hc, SimpleGraph.card_neighborFinset_eq_degree])
    rw [← SimpleGraph.mem_neighborFinset, heq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩, hvX⟩
  have hsmall : ∀ (y : V) (Z : Finset V), (∀ z ∈ Z, G.Adj y z) → G.degree y = Z.card →
      ∀ v, G.Adj y v → v ∈ Z := by
    intro y Z hZ hcard v hv
    have hsub : Z ⊆ G.neighborFinset y := fun z hz => (G.mem_neighborFinset y z).mpr (hZ z hz)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hcard])
    rw [heq]
    exact (G.mem_neighborFinset y v).mpr hv
  have hcore : ∀ (E : Finset V) (M : ℕ), (∀ e ∈ E, G.degree e = 0) →
      E.card + M + 3 = Fintype.card V → 4 ≤ M →
      (∃ z, G.degree z = M + 2) → (∃ z, G.degree z = M + 1) → (∃ z, G.degree z = M) →
      (∃ y, G.degree y = 1) → (∃ y, G.degree y = 2) → (∃ y, G.degree y = 3) → False := by
    rintro E M hE hcardE hM ⟨z1, hz1⟩ ⟨z2, hz2⟩ ⟨z3, hz3⟩ ⟨y1, hy1⟩ ⟨y2, hy2⟩ ⟨y3, hy3⟩
    have hiso : ∀ e ∈ E, ∀ v, ¬ G.Adj v e := fun e he v hv => by
      have := (G.degree_pos_iff_exists_adj e).mpr ⟨v, hv.symm⟩
      rw [hE e he] at this
      exact lt_irrefl _ this
    have hzE : ∀ z, 0 < G.degree z → z ∉ E := fun z hz he => by
      rw [hE z he] at hz
      exact lt_irrefl _ hz
    have y1z1 : y1 ≠ z1 := by rintro rfl; omega
    have z2z1 : z2 ≠ z1 := by rintro rfl; omega
    have z2y1 : z2 ≠ y1 := by rintro rfl; omega
    have y2z1 : y2 ≠ z1 := by rintro rfl; omega
    have y2z2 : y2 ≠ z2 := by rintro rfl; omega
    have y2y1 : y2 ≠ y1 := by rintro rfl; omega
    have z3z1 : z3 ≠ z1 := by rintro rfl; omega
    have z3z2 : z3 ≠ z2 := by rintro rfl; omega
    have z3y1 : z3 ≠ y1 := by rintro rfl; omega
    have z3y2 : z3 ≠ y2 := by rintro rfl; omega
    have y3z1 : y3 ≠ z1 := by rintro rfl; omega
    have y3z2 : y3 ≠ z2 := by rintro rfl; omega
    have y3z3 : y3 ≠ z3 := by rintro rfl; omega
    have y3y1 : y3 ≠ y1 := by rintro rfl; omega
    have y3y2 : y3 ≠ y2 := by rintro rfl; omega
    have A1 : ∀ v, v ≠ z1 → v ∉ E → G.Adj z1 v :=
      hfull z1 E (hzE z1 (by omega)) (fun x hx => hiso x hx z1) (by omega)
    have B1 : ∀ v, G.Adj y1 v → v = z1 := fun v hv => by
      have := hsmall y1 {z1} (fun z hz => by
        rw [Finset.mem_singleton.mp hz]
        exact (A1 y1 y1z1 (hzE y1 (by omega))).symm) (by rw [hy1]; rfl) v hv
      exact Finset.mem_singleton.mp this
    have A2 : ∀ v, v ≠ z2 → v ≠ y1 → v ∉ E → G.Adj z2 v := by
      intro v h1 h2 h3
      refine hfull z2 (insert y1 E) ?_ ?_ ?_ v h1 (by simp [h2, h3])
      · simp [z2y1, hzE z2 (by omega)]
      · intro x hx hadj
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact z2z1 (B1 z2 hadj.symm)
        · exact hiso x hx z2 hadj
      · rw [Finset.card_insert_of_notMem (hzE y1 (by omega))]; omega
    have B2 : ∀ v, G.Adj y2 v → v = z1 ∨ v = z2 := fun v hv => by
      have := hsmall y2 {z1, z2} (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (A1 y2 y2z1 (hzE y2 (by omega))).symm
        · rw [Finset.mem_singleton.mp hz]
          exact (A2 y2 y2z2 y2y1 (hzE y2 (by omega))).symm)
        (by rw [hy2, Finset.card_pair z2z1.symm]) v hv
      simpa using this
    have A3 : ∀ v, v ≠ z3 → v ≠ y1 → v ≠ y2 → v ∉ E → G.Adj z3 v := by
      intro v h1 h2 h3 h4
      refine hfull z3 (insert y1 (insert y2 E)) ?_ ?_ ?_ v h1 (by simp [h2, h3, h4])
      · simp [z3y1, z3y2, hzE z3 (by omega)]
      · intro x hx hadj
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact z3z1 (B1 z3 hadj.symm)
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases B2 z3 hadj.symm with h | h
          · exact z3z1 h
          · exact z3z2 h
        · exact hiso x hx z3 hadj
      · rw [Finset.card_insert_of_notMem (by simp [y2y1.symm, hzE y1 (by omega)]),
          Finset.card_insert_of_notMem (hzE y2 (by omega))]
        omega
    have B3 : ∀ v, G.Adj y3 v → v = z1 ∨ v = z2 ∨ v = z3 := fun v hv => by
      have := hsmall y3 {z1, z2, z3} (fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (A1 y3 y3z1 (hzE y3 (by omega))).symm
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (A2 y3 y3z2 y3y1 (hzE y3 (by omega))).symm
        · rw [Finset.mem_singleton.mp hz]
          exact (A3 y3 y3z3 y3y1 y3y2 (hzE y3 (by omega))).symm)
        (by rw [hy3, Finset.card_insert_of_notMem (by simp [z2z1.symm, z3z1.symm]),
          Finset.card_pair z3z2.symm]) v hv
      simpa using this
    have W1 : wc G 2 y1 = (M : ℤ) + 2 := by
      rw [hw2, Finset.sum_eq_single z1 (fun j _ hj => by
        rw [haE0 y1 j (fun h => hj (B1 j h)), zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
        haE1 _ _ (A1 y1 y1z1 (hzE y1 (by omega))).symm, hz1]
      push_cast; ring
    have W2 : wc G 2 y2 = 2 * (M : ℤ) + 3 := by
      rw [hw2, ← Finset.sum_subset (Finset.subset_univ {z1, z2}) (fun j _ hj => by
        rw [haE0 y2 j (fun h => hj (by rcases B2 j h with rfl | rfl <;> simp)), zero_mul]),
        Finset.sum_pair z2z1.symm, haE1 _ _ (A1 y2 y2z1 (hzE y2 (by omega))).symm,
        haE1 _ _ (A2 y2 y2z2 y2y1 (hzE y2 (by omega))).symm, hz1, hz2]
      push_cast; ring
    have W3 : wc G 2 y3 = 3 * (M : ℤ) + 3 := by
      rw [hw2, ← Finset.sum_subset (Finset.subset_univ {z1, z2, z3}) (fun j _ hj => by
        rw [haE0 y3 j (fun h => hj (by rcases B3 j h with rfl | rfl | rfl <;> simp)), zero_mul]),
        Finset.sum_insert (by simp [z2z1.symm, z3z1.symm]), Finset.sum_pair z3z2.symm,
        haE1 _ _ (A1 y3 y3z1 (hzE y3 (by omega))).symm,
        haE1 _ _ (A2 y3 y3z2 y3y1 (hzE y3 (by omega))).symm,
        haE1 _ _ (A3 y3 y3z3 y3y1 y3y2 (hzE y3 (by omega))).symm, hz1, hz2, hz3]
      push_cast; ring
    have W4 : wc G 2 z1 = wc G 2 z2 := by
      have hterm : ∀ j, aE ℤ G z1 j * (G.degree j : ℤ) - aE ℤ G z2 j * (G.degree j : ℤ) =
          (if j = z2 then ((M : ℤ) + 1) else 0) + (if j = y1 then 1 else 0) -
            (if j = z1 then ((M : ℤ) + 2) else 0) := by
        intro j
        by_cases h1 : j = z1
        · subst h1
          rw [haE0 j j (G.loopless.irrefl j), haE1 _ _ (A2 j z2z1.symm y1z1.symm (hzE j (by omega))),
            ite_eq_right z2z1.symm, ite_eq_right y1z1.symm, ite_eq_left rfl, hz1]
          push_cast; ring
        by_cases h2 : j = z2
        · subst h2
          rw [haE1 _ _ (A1 j z2z1 (hzE j (by omega))), haE0 j j (G.loopless.irrefl j),
            ite_eq_left rfl, ite_eq_right z2y1, ite_eq_right h1, hz2]
          push_cast; ring
        by_cases h3 : j = y1
        · subst h3
          rw [haE1 _ _ (A1 j y1z1 (hzE j (by omega))),
            haE0 z2 j (fun h => z2z1 (B1 z2 h.symm)), ite_eq_right h2, ite_eq_left rfl,
            ite_eq_right h1, hy1]
          simp
        by_cases h4 : j ∈ E
        · rw [hE j h4, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]
          simp
        · rw [haE1 _ _ (A1 j h1 h4), haE1 _ _ (A2 j h2 h3 h4), ite_eq_right h2, ite_eq_right h3,
            ite_eq_right h1]
          ring
      have hs : wc G 2 z1 - wc G 2 z2 = 0 := by
        rw [hw2, hw2, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hterm j),
          Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        ring
      exact sub_eq_zero.mp hs
    have f1 := hl y1
    have f2 := hl y2
    have f3 := hl y3
    have g1 := hl z1
    have g2 := hl z2
    rw [W1, hy1] at f1
    rw [W2, hy2] at f2
    rw [W3, hy3] at f3
    rw [W4, g2, hz1, hz2] at g1
    push_cast at f1 f2 f3 g1
    have ha : a = -1 / 2 := by linarith
    have hb : b = (M : ℝ) + 5 / 2 := by linarith
    rw [ha, hb] at g1
    nlinarith
  have hinj : Set.InjOn (fun i => G.degree i) (Finset.univ.erase b0 : Set V) := by
    intro x hx y hy hxy
    rcases hdeg x y hxy with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (Finset.ne_of_mem_erase (Finset.mem_coe.mp hy))
    · exact absurd h (Finset.ne_of_mem_erase (Finset.mem_coe.mp hx))
  have hc1 : ((Finset.univ.erase b0).image fun i => G.degree i).card = m + 7 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hm]
    rfl
  have hlt : ∀ v, G.degree v < m + 8 := fun v => hm ▸ G.degree_lt_card_verts v
  by_cases htop : ∃ z, G.degree z = m + 7
  · obtain ⟨z, hz⟩ := htop
    have hadj : ∀ v, v ≠ z → G.Adj z v :=
      fun v hv => hfull z ∅ (by simp) (by simp) (by simp; omega) v hv (by simp)
    have hpos : ∀ v, 1 ≤ G.degree v := fun v => by
      by_cases h : v = z
      · rw [h, hz]; omega
      · exact (G.degree_pos_iff_exists_adj v).mpr ⟨z, (hadj v h).symm⟩
    have hS : ((Finset.univ.erase b0).image fun i => G.degree i) = Finset.Icc 1 (m + 7) :=
      Finset.eq_of_subset_of_card_le (fun d hd => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_Icc.mpr ⟨hpos i, by have := hlt i; omega⟩) (by rw [hc1]; simp)
    have hex : ∀ d, 1 ≤ d → d ≤ m + 7 → ∃ i, G.degree i = d := fun d h1 h2 => by
      have : d ∈ ((Finset.univ.erase b0).image fun i => G.degree i) := by
        rw [hS]; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
      exact ⟨i, hi⟩
    exact hcore ∅ (m + 5) (by simp) (by simp; omega) (by omega) (hex _ (by omega) (by omega))
      (hex _ (by omega) (by omega)) (hex _ (by omega) (by omega)) (hex _ (by omega) (by omega))
      (hex _ (by omega) (by omega)) (hex _ (by omega) (by omega))
  · push Not at htop
    have hS : ((Finset.univ.erase b0).image fun i => G.degree i) = Finset.range (m + 7) :=
      Finset.eq_of_subset_of_card_le (fun d hd => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_range.mpr (by have := hlt i; have := htop i; omega)) (by rw [hc1]; simp)
    have hex : ∀ d, d ≤ m + 6 → ∃ i, G.degree i = d := fun d h2 => by
      have : d ∈ ((Finset.univ.erase b0).image fun i => G.degree i) := by
        rw [hS]; exact Finset.mem_range.mpr (by omega)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
      exact ⟨i, hi⟩
    obtain ⟨y0, hy0⟩ := hex 0 (by omega)
    exact hcore {y0} (m + 4) (by simp [hy0]) (by simp; omega) (by omega) (hex _ (by omega))
      (hex _ (by omega)) (hex _ (by omega)) (hex _ (by omega)) (hex _ (by omega))
      (hex _ (by omega))
theorem rigidity1_of_two (h2 : TwoEnd) : Rigidity1 := rigidity1_of anti_end three_end h2
variable {V : Type} [Fintype V]
def HC (G : SimpleGraph V) : Prop :=
  ∀ N, 1 ≤ N → ∀ a a' b b' : V, ¬ WEq G a a' → ¬ WEq G b b' →
    (∀ m < N, wc G (m + 1) a = wc G (m + 1) a') →
    (∀ m < N, wc G (m + 1) b = wc G (m + 1) b') →
    ∀ m < N, wc G (m + 1) a = wc G (m + 1) b
lemma aE_symm (G : SimpleGraph V) (i j : V) : aE ℤ G i j = aE ℤ G j i := by
  unfold aE; simp only [G.adj_comm]
lemma aE_self (G : SimpleGraph V) (i : V) : aE ℤ G i i = 0 := by
  unfold aE; simp
lemma aE_adj (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : aE ℤ G i j = 1 := by
  unfold aE; simp [h]
lemma aE_nadj (G : SimpleGraph V) {i j : V} (h : ¬ G.Adj i j) : aE ℤ G i j = 0 := by
  unfold aE; simp [h]
lemma aE_01 (G : SimpleGraph V) (i j : V) : aE ℤ G i j = 0 ∨ aE ℤ G i j = 1 := by
  unfold aE; split_ifs <;> simp
lemma deg_sum (G : SimpleGraph V) (z : V) : ∑ j, aE ℤ G z j = (G.degree z : ℤ) := by
  rw [← wc_one]; simp [wc]
lemma deg_split (G : SimpleGraph V) (z : V) (T : Finset V) :
    (G.degree z : ℤ) = ∑ j ∈ Tᶜ, aE ℤ G z j + ∑ j ∈ T, aE ℤ G z j := by
  rw [← deg_sum, Finset.sum_compl_add_sum]
lemma aE_compl (G : SimpleGraph V) (i j : V) :
    aE ℤ Gᶜ i j = (if i = j then 0 else 1) - aE ℤ G i j := by
  unfold aE
  by_cases h : i = j
  · subst h; simp
  · by_cases h2 : G.Adj i j <;> simp [SimpleGraph.compl_adj, h, h2]
noncomputable def Wsp (G : SimpleGraph V) (k : ℕ) : Submodule ℤ (V → ℤ) :=
  Submodule.span ℤ ((fun m => wc G m) '' {m | m ≤ k})
lemma Wsp_mono (G : SimpleGraph V) {k l : ℕ} (h : k ≤ l) : Wsp G k ≤ Wsp G l :=
  Submodule.span_mono (Set.image_mono fun _ hm => le_trans hm h)
lemma Wsp_adj (G : SimpleGraph V) (k : ℕ) (g : V → ℤ) (hg : g ∈ Wsp G k) :
    (fun i => ∑ j, aE ℤ G i j * g j) ∈ Wsp G (k + 1) := by
  unfold Wsp at hg
  induction hg using Submodule.span_induction with
  | mem x h =>
    obtain ⟨m, hm, rfl⟩ := h
    exact Submodule.subset_span ⟨m + 1, Nat.succ_le_succ hm, rfl⟩
  | zero =>
    have : (fun i => ∑ j, aE ℤ G i j * (0 : V → ℤ) j) = 0 := by funext i; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    have : (fun i => ∑ j, aE ℤ G i j * (x + y) j) =
        (fun i => ∑ j, aE ℤ G i j * x j) + (fun i => ∑ j, aE ℤ G i j * y j) := by
      funext i; simp [mul_add, Finset.sum_add_distrib]
    rw [this]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
    have : (fun i => ∑ j, aE ℤ G i j * (c • x) j) = c • (fun i => ∑ j, aE ℤ G i j * x j) := by
      funext i; simp [Finset.mul_sum, mul_left_comm]
    rw [this]; exact Submodule.smul_mem _ _ ih
lemma Wsp_agree (G : SimpleGraph V) (k : ℕ) (g : V → ℤ) (hg : g ∈ Wsp G k) (i j : V)
    (h : ∀ m ≤ k, wc G m i = wc G m j) : g i = g j := by
  unfold Wsp at hg
  induction hg using Submodule.span_induction with
  | mem x hx => obtain ⟨m, hm, rfl⟩ := hx; exact h m hm
  | zero => rfl
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul c x _ ih => simp [ih]
lemma wc_compl_mem (G : SimpleGraph V) (k : ℕ) : wc Gᶜ k ∈ Wsp G k := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, Nat.le_refl 0, rfl⟩
  | succ k ih =>
    have h1 : wc Gᶜ (k + 1) = (∑ j, wc Gᶜ k j) • wc G 0 - wc Gᶜ k -
        (fun i => ∑ j, aE ℤ G i j * wc Gᶜ k j) := by
      funext i
      change ∑ j, aE ℤ Gᶜ i j * wc Gᶜ k j = _
      have h2 : ∀ j, aE ℤ Gᶜ i j * wc Gᶜ k j =
          wc Gᶜ k j - (if i = j then wc Gᶜ k j else 0) - aE ℤ G i j * wc Gᶜ k j := by
        intro j
        rw [aE_compl]
        split_ifs <;> ring
      have h3 : wc G 0 i = 1 := rfl
      simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h3, mul_one]
    rw [h1]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Wsp_mono G (Nat.zero_le _) (Submodule.subset_span ⟨0, Nat.le_refl 0, rfl⟩)))
      (Wsp_mono G (Nat.le_succ k) ih)) (Wsp_adj G k _ ih)
lemma compl_agree (G : SimpleGraph V) (N : ℕ) (i j : V) (h : ∀ m ≤ N, wc G m i = wc G m j) :
    ∀ m ≤ N, wc Gᶜ m i = wc Gᶜ m j :=
  fun m hm => Wsp_agree G m _ (wc_compl_mem G m) i j (fun l hl => h l (le_trans hl hm))
lemma compl_agree' (G : SimpleGraph V) (N : ℕ) (i j : V)
    (h : ∀ m ≤ N, wc Gᶜ m i = wc Gᶜ m j) : ∀ m ≤ N, wc G m i = wc G m j := by
  have := compl_agree Gᶜ N i j h
  rwa [compl_compl] at this
lemma deg_compl (G H : SimpleGraph V) (hH : H = Gᶜ) (k : V) :
    (H.degree k : ℤ) = (Fintype.card V : ℤ) - 1 - G.degree k := by
  subst hH
  rw [← deg_sum Gᶜ k, ← deg_sum G k]
  have h2 : ∀ j, aE ℤ Gᶜ k j = 1 - (if k = j then 1 else 0) - aE ℤ G k j := by
    intro j
    rw [aE_compl]
    split_ifs <;> ring
  simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
lemma wc_step (G : SimpleGraph V) (N : ℕ) (β : ℤ) (S : Finset V)
    (h : ∀ j, j ∉ S → wc G N j = β) (z : V) :
    wc G (N + 1) z = β * G.degree z + ∑ s ∈ S, (wc G N s - β) * aE ℤ G z s := by
  change ∑ j, aE ℤ G z j * wc G N j = _
  have h2 : ∀ j, aE ℤ G z j * wc G N j =
      β * aE ℤ G z j + (if j ∈ S then (wc G N j - β) * aE ℤ G z j else 0) := by
    intro j
    split_ifs with hj
    · ring
    · rw [h j hj]; ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, deg_sum, Finset.sum_ite_mem,
    Finset.univ_inter]
lemma equitable_weq (G : SimpleGraph V) (a b : V) (hne : a ≠ b) (hab : WEq G a b) (S : Finset V)
    (haS : a ∈ S) (hbS : b ∈ S)
    (hd : ∀ z z', z ∉ S → z' ∉ S → G.degree z = G.degree z')
    (hS : ∀ s ∈ S, s ≠ a → s ≠ b → ∀ z z', z ∉ S → z' ∉ S → aE ℤ G z s = aE ℤ G z' s)
    (hf : ∀ z z', z ∉ S → z' ∉ S →
      aE ℤ G z a + aE ℤ G z b = aE ℤ G z' a + aE ℤ G z' b) :
    ∀ z z', z ∉ S → z' ∉ S → WEq G z z' := by
  have key : ∀ k, ∀ z z', z ∉ S → z' ∉ S → wc G k z = wc G k z' := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro z z' hz hz'
      have e1 := wc_step G k (wc G k z) S (fun j hj => ih j z hj hz) z
      have e2 := wc_step G k (wc G k z) S (fun j hj => ih j z hj hz) z'
      have hdz : (G.degree z : ℤ) = G.degree z' := by exact_mod_cast hd z z' hz hz'
      have e3 : ∑ s ∈ S, (wc G k s - wc G k z) * aE ℤ G z s -
          ∑ s ∈ S, (wc G k s - wc G k z) * aE ℤ G z' s = 0 := by
        have hsub : ({a, b} : Finset V) ⊆ S := by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact haS
          · rw [Finset.mem_singleton.mp hs]; exact hbS
        rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub (fun s hs hs' => by
          have h1 : s ≠ a := fun h => hs' (by simp [h])
          have h2 : s ≠ b := fun h => hs' (by simp [h])
          rw [hS s hs h1 h2 z z' hz hz', sub_self]), Finset.sum_pair hne]
        have := hf z z' hz hz'
        rw [← hab k]
        linear_combination (wc G k a - wc G k z) * this
      rw [hdz] at e1
      linarith
  exact fun z z' hz hz' k => key k z z' hz hz'
lemma weq_card (G : SimpleGraph V) (a b : V) (h1 : OneRep G a b) (P : Finset V)
    (h : ∀ p ∈ P, ∀ q ∈ P, WEq G p q) : P.card ≤ 2 ∧ (P.card = 2 → a ∈ P ∧ b ∈ P) := by
  constructor
  · by_contra hc
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp (by omega : 2 < P.card)
    rcases h1 p q (h p hp q hq) with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hpq e
    · rcases h1 p r (h p hp r hr) with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hpr e
      · exact hqr (e2.trans e4.symm)
      · exact hpq (e3.trans e2.symm)
    · rcases h1 p r (h p hp r hr) with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hpr e
      · exact hpq (e3.trans e2.symm)
      · exact hqr (e2.trans e4.symm)
  · intro hc
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
    rcases h1 p q (h p (by simp) q (by simp)) with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact absurd e hpq
    · rw [← e1, ← e2]; simp
    · rw [← e1, ← e2]; simp
lemma adj_full (G : SimpleGraph V) (z : V) (X : Finset V) (hzX : z ∉ X)
    (hX : ∀ x ∈ X, ¬ G.Adj z x) (hcard : G.degree z + X.card + 1 = Fintype.card V) (v : V)
    (hvz : v ≠ z) (hvX : v ∉ X) : G.Adj z v := by
  have hsub : G.neighborFinset z ⊆ (Finset.univ.erase z) \ X := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw.ne', Finset.mem_univ _⟩,
      fun h => hX w h hw⟩
  have hXsub : X ⊆ Finset.univ.erase z := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hzX (h ▸ hx), Finset.mem_univ _⟩
  have hc : ((Finset.univ.erase z) \ X).card = G.degree z := by
    rw [Finset.card_sdiff_of_subset hXsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [hc, SimpleGraph.card_neighborFinset_eq_degree])
  rw [← SimpleGraph.mem_neighborFinset, heq]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩, hvX⟩
end Recon.Checked.L_found_one_twin_pair__pair_rigidity
namespace Recon.Checked.L_found_one_twin_pair__pair_rigidity
open Classical
variable {V : Type} [Fintype V]
lemma weq_compl (G : SimpleGraph V) (i j : V) : WEq Gᶜ i j ↔ WEq G i j := by
  constructor
  · intro h k; exact compl_agree' G k i j (fun m _ => h m) k le_rfl
  · intro h k; exact compl_agree G k i j (fun m _ => h m) k le_rfl
lemma hc_compl (G : SimpleGraph V) (h : HC G) : HC Gᶜ := by
  intro N hN a a' b b' ha hb haa hbb
  have lift : ∀ x y : V, (∀ m < N, wc Gᶜ (m + 1) x = wc Gᶜ (m + 1) y) →
      ∀ m ≤ N, wc G m x = wc G m y := by
    intro x y hxy
    apply compl_agree' G N x y
    intro m hm
    cases m with
    | zero => rfl
    | succ m => exact hxy m (by omega)
  have h1 := h N hN a a' b b' (fun hw => ha ((weq_compl G a a').mpr hw))
    (fun hw => hb ((weq_compl G b b').mpr hw))
    (fun m hm => lift a a' haa (m + 1) (by omega)) (fun m hm => lift b b' hbb (m + 1) (by omega))
  have h2 : ∀ m ≤ N, wc G m a = wc G m b := by
    intro m hm
    cases m with
    | zero => rfl
    | succ m => exact h1 m (by omega)
  intro m hm
  exact compl_agree G N a b h2 (m + 1) (by omega)
lemma deg_compl_nat (G H : SimpleGraph V) (hH : H = Gᶜ) (l : V) :
    H.degree l = Fintype.card V - 1 - G.degree l := by
  have h1 := deg_compl G H hH l
  have h2 := G.degree_lt_card_verts l
  omega
def CaseHyp (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) : Prop :=
  12 ≤ Fintype.card V ∧ OneRep G a0 b0 ∧ HC G ∧ u ≠ w ∧
  (∀ l, G.degree l = u ∨ G.degree l = w) ∧
  (∀ l l', G.degree l = w → G.degree l' = w → WEq G l l') ∧
  (∃ k, G.degree k = w) ∧
  (∃ i j, G.degree i = u ∧ G.degree j = u ∧ wc G 2 i ≠ wc G 2 j)
lemma casehyp_compl (G H : SimpleGraph V) (hH : H = Gᶜ) (a0 b0 : V) (u w : ℕ)
    (h : CaseHyp G a0 b0 u w) :
    CaseHyp H a0 b0 (Fintype.card V - 1 - u) (Fintype.card V - 1 - w) := by
  obtain ⟨hV, h1, hC, huw, h2, hW, ⟨k, hk⟩, ⟨i, j, hi, hj, hij⟩⟩ := h
  have dl := fun l => deg_compl_nat G H hH l
  have lt := fun l => G.degree_lt_card_verts l
  have hu : u < Fintype.card V := hi ▸ lt i
  have hw : w < Fintype.card V := hk ▸ lt k
  refine ⟨hV, ?_, ?_, by omega, ?_, ?_, ⟨k, by rw [dl, hk]⟩, ⟨i, j, by rw [dl, hi], by rw [dl, hj], ?_⟩⟩
  · subst hH
    exact fun x y hxy => h1 x y ((weq_compl G x y).mp hxy)
  · subst hH
    exact hc_compl G hC
  · intro l
    rcases h2 l with e | e
    · left; rw [dl, e]
    · right; rw [dl, e]
  · intro l l' e e'
    subst hH
    rw [weq_compl]
    have := lt l
    have := lt l'
    exact hW l l' (by rw [dl] at e; omega) (by rw [dl] at e'; omega)
  · subst hH
    intro e
    apply hij
    have h01 : ∀ m ≤ 1, wc G m i = wc G m j := by
      intro m hm
      interval_cases m
      · rfl
      · rw [wc_one, wc_one, hi, hj]
    have hc1 := compl_agree G 1 i j h01
    refine compl_agree' G 2 i j ?_ 2 le_rfl
    intro m hm
    by_cases hm2 : m = 2
    · subst hm2; exact e
    · exact hc1 m (by omega)
def CaseM : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ), CaseHyp G a0 b0 u w →
    (∃ p q, ¬ WEq G p q ∧ G.degree p = u ∧ G.degree q = u ∧
      (∀ l, G.degree l = w → ¬ G.Adj p l) ∧ (∀ l, G.degree l = w → ¬ G.Adj q l)) → False
def CaseT1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ), CaseHyp G a0 b0 u w →
    (∃ p q, ¬ WEq G p q ∧ G.degree p = u ∧ G.degree q = u ∧
      (∃ l, G.degree l = w ∧ G.Adj p l) ∧ (∃ l, G.degree l = w ∧ ¬ G.Adj p l) ∧
      (∃ l, G.degree l = w ∧ G.Adj q l) ∧ (∃ l, G.degree l = w ∧ ¬ G.Adj q l)) → False
theorem twoEnd_of (hM : CaseM) (hT : CaseT1) : TwoEnd := by
  intro V _ G a0 b0 hV h1 i j k hdij hl hk h2 hC
  have hne_ij : ¬ WEq G i j := fun h => hl (h 2)
  have hW : ∀ l l', G.degree l = G.degree k → G.degree l' = G.degree k → WEq G l l' := by
    intro l l' hl1 hl2
    by_contra hn
    have h3 := hC 1 le_rfl i j l l' hne_ij hn
      (fun m hm => by
        have : m = 0 := by omega
        subst this; rw [wc_one, wc_one, hdij])
      (fun m hm => by
        have : m = 0 := by omega
        subst this; rw [wc_one, wc_one, hl1, hl2]) 0 (by omega)
    rw [wc_one, wc_one] at h3
    have h4 : G.degree i = G.degree l := by exact_mod_cast h3
    omega
  have hX : CaseHyp G a0 b0 (G.degree i) (G.degree k) :=
    ⟨hV, h1, hC, fun h => hk h.symm, h2, hW, ⟨k, rfl⟩, ⟨i, j, rfl, hdij.symm, hl⟩⟩
  by_cases c0 : ∃ p q, ¬ WEq G p q ∧ G.degree p = G.degree i ∧ G.degree q = G.degree i ∧
      (∀ l, G.degree l = G.degree k → ¬ G.Adj p l) ∧ (∀ l, G.degree l = G.degree k → ¬ G.Adj q l)
  · exact hM V G a0 b0 _ _ hX c0
  by_cases cf : ∃ p q, ¬ WEq G p q ∧ G.degree p = G.degree i ∧ G.degree q = G.degree i ∧
      (∀ l, G.degree l = G.degree k → G.Adj p l) ∧ (∀ l, G.degree l = G.degree k → G.Adj q l)
  · obtain ⟨p, q, hpq, hp, hq, hpa, hqa⟩ := cf
    have dl := fun l => deg_compl_nat G Gᶜ rfl l
    have lt := fun l => G.degree_lt_card_verts l
    refine hM V Gᶜ a0 b0 _ _ (casehyp_compl G Gᶜ rfl a0 b0 _ _ hX) ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [weq_compl]
    · rw [dl, hp]
    · rw [dl, hq]
    · intro l e
      have := lt l
      have := lt k
      have e' : G.degree l = G.degree k := by rw [dl] at e; omega
      rw [SimpleGraph.compl_adj]
      exact fun h => h.2 (hpa l e')
    · intro l e
      have := lt l
      have := lt k
      have e' : G.degree l = G.degree k := by rw [dl] at e; omega
      rw [SimpleGraph.compl_adj]
      exact fun h => h.2 (hqa l e')
  by_cases cm : ∃ p q, ¬ WEq G p q ∧ G.degree p = G.degree i ∧ G.degree q = G.degree i ∧
      (∃ l, G.degree l = G.degree k ∧ G.Adj p l) ∧ (∃ l, G.degree l = G.degree k ∧ ¬ G.Adj p l) ∧
      (∃ l, G.degree l = G.degree k ∧ G.Adj q l) ∧ (∃ l, G.degree l = G.degree k ∧ ¬ G.Adj q l)
  · exact hT V G a0 b0 _ _ hX cm
  set W : Finset V := Finset.univ.filter (fun z => G.degree z = G.degree k) with hWd
  set U0 : Finset V := Finset.univ.filter (fun z => G.degree z = G.degree i ∧
    ∀ l, G.degree l = G.degree k → ¬ G.Adj z l) with hU0
  set Uf : Finset V := Finset.univ.filter (fun z => G.degree z = G.degree i ∧
    ∀ l, G.degree l = G.degree k → G.Adj z l) with hUf
  set Um : Finset V := Finset.univ.filter (fun z => G.degree z = G.degree i ∧
    (∃ l, G.degree l = G.degree k ∧ G.Adj z l) ∧ (∃ l, G.degree l = G.degree k ∧ ¬ G.Adj z l))
    with hUm
  have cW := (weq_card G a0 b0 h1 W (fun p hp q hq =>
    hW p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)).1
  have c0' := (weq_card G a0 b0 h1 U0 (fun p hp q hq => by
    by_contra hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact c0 ⟨p, q, hn, hp'.1, hq'.1, hp'.2, hq'.2⟩)).1
  have cf' := (weq_card G a0 b0 h1 Uf (fun p hp q hq => by
    by_contra hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact cf ⟨p, q, hn, hp'.1, hq'.1, hp'.2, hq'.2⟩)).1
  have cm' := (weq_card G a0 b0 h1 Um (fun p hp q hq => by
    by_contra hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact cm ⟨p, q, hn, hp'.1, hq'.1, hp'.2.1, hp'.2.2, hq'.2.1, hq'.2.2⟩)).1
  have hcov : (Finset.univ : Finset V) ⊆ W ∪ U0 ∪ Uf ∪ Um := by
    intro z _
    simp only [Finset.mem_union, hWd, hU0, hUf, hUm, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h2 z with e | e
    · by_cases x1 : ∃ l, G.degree l = G.degree k ∧ G.Adj z l
      · by_cases x2 : ∃ l, G.degree l = G.degree k ∧ ¬ G.Adj z l
        · exact Or.inr ⟨e, x1, x2⟩
        · push_neg at x2
          exact Or.inl (Or.inr ⟨e, x2⟩)
      · push_neg at x1
        exact Or.inl (Or.inl (Or.inr ⟨e, x1⟩))
    · exact Or.inl (Or.inl (Or.inl e))
  have hc := Finset.card_le_card hcov
  have u1 := Finset.card_union_le (W ∪ U0 ∪ Uf) Um
  have u2 := Finset.card_union_le (W ∪ U0) Uf
  have u3 := Finset.card_union_le W U0
  rw [Finset.card_univ] at hc
  omega
noncomputable def pw (G : SimpleGraph V) (w : ℕ) : ℕ → V → ℤ
  | 0 => fun z => if G.degree z = w then 1 else 0
  | m + 1 => fun z => ∑ j, aE ℤ G z j * pw G w m j
lemma pw_zero (G : SimpleGraph V) (w : ℕ) (z : V) :
    pw G w 0 z = if G.degree z = w then 1 else 0 := rfl
lemma pw_succ (G : SimpleGraph V) (w m : ℕ) (z : V) :
    pw G w (m + 1) z = ∑ j, aE ℤ G z j * pw G w m j := rfl
lemma wc_pw (G : SimpleGraph V) (u w : ℕ) (h2 : ∀ l, G.degree l = u ∨ G.degree l = w)
    (huw : u ≠ w) (m : ℕ) (z : V) :
    wc G (m + 1) z = u * wc G m z + ((w : ℤ) - u) * pw G w m z := by
  induction m generalizing z with
  | zero =>
    rw [wc_one, pw_zero]
    have h0 : wc G 0 z = 1 := rfl
    rw [h0]
    rcases h2 z with h | h
    · simp [h, huw]
    · simp [h]
  | succ m ih =>
    change ∑ j, aE ℤ G z j * wc G (m + 1) j =
      (u : ℤ) * (∑ j, aE ℤ G z j * wc G m j) + ((w : ℤ) - u) * ∑ j, aE ℤ G z j * pw G w m j
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih j]; ring
lemma agree_pw (G : SimpleGraph V) (u w : ℕ) (h2 : ∀ l, G.degree l = u ∨ G.degree l = w)
    (huw : u ≠ w) (x y : V) (N : ℕ) :
    (∀ m < N, wc G (m + 1) x = wc G (m + 1) y) ↔ (∀ m < N, pw G w m x = pw G w m y) := by
  have hne : ((w : ℤ) - u) ≠ 0 := by
    intro h
    apply huw
    have : (w : ℤ) = u := by linarith
    exact_mod_cast this.symm
  constructor
  · intro h m hm
    have e1 := wc_pw G u w h2 huw m x
    have e2 := wc_pw G u w h2 huw m y
    have e0 : wc G m x = wc G m y := by
      cases m with
      | zero => rfl
      | succ m => exact h m (by omega)
    have e3 := h m hm
    have e4 : ((w : ℤ) - u) * (pw G w m x - pw G w m y) = 0 := by
      linear_combination (-1 : ℤ) * e1 + e2 + e3 - (u : ℤ) * e0
    rcases mul_eq_zero.mp e4 with h' | h'
    · exact absurd h' hne
    · linarith
  · intro h m
    induction m with
    | zero =>
      intro hm
      rw [wc_pw G u w h2 huw 0 x, wc_pw G u w h2 huw 0 y, h 0 hm]
      rfl
    | succ m ih =>
      intro hm
      rw [wc_pw G u w h2 huw (m + 1) x, wc_pw G u w h2 huw (m + 1) y, h (m + 1) hm,
        ih (by omega)]
lemma kill (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w) (N : ℕ)
    (p p' q q' : V) (h1 : ¬ WEq G p p') (h1' : ¬ WEq G q q')
    (hp : ∀ m ≤ N, pw G w m p = pw G w m p') (hq : ∀ m ≤ N, pw G w m q = pw G w m q')
    (hne : pw G w N p ≠ pw G w N q) : False := by
  obtain ⟨_, _, hC, huw, h2, _, _, _⟩ := hX
  have a1 := (agree_pw G u w h2 huw p p' (N + 1)).mpr (fun m hm => hp m (by omega))
  have a2 := (agree_pw G u w h2 huw q q' (N + 1)).mpr (fun m hm => hq m (by omega))
  have a3 := hC (N + 1) (by omega) p p' q q' h1 h1' a1 a2
  exact hne ((agree_pw G u w h2 huw p q (N + 1)).mp a3 N (by omega))
def FinC (G : SimpleGraph V) (a0 b0 : V) (P : Finset V) : Prop :=
  P.card ≤ 2 ∧ (P.card = 2 → a0 ∈ P ∧ b0 ∈ P ∧ a0 ≠ b0 ∧ WEq G a0 b0)
lemma finC_of (G : SimpleGraph V) (a0 b0 : V) (h1 : OneRep G a0 b0) (P : Finset V)
    (h : ∀ p ∈ P, ∀ q ∈ P, WEq G p q) : FinC G a0 b0 P := by
  refine ⟨(weq_card G a0 b0 h1 P h).1, fun hc => ?_⟩
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
  have hw := h p (by simp) q (by simp)
  rcases h1 p q hw with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact absurd e hpq
  · rw [← e1, ← e2]; exact ⟨by simp, by simp, hpq, hw⟩
  · rw [← e1, ← e2]; exact ⟨by simp, by simp, fun h => hpq h.symm, fun k => (hw k).symm⟩
lemma dich (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w) (N : ℕ)
    (P Q : Finset V)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ m ≤ N, pw G w m p = pw G w m p')
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ m ≤ N, pw G w m q = pw G w m q')
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, pw G w N p ≠ pw G w N q) :
    FinC G a0 b0 P ∨ FinC G a0 b0 Q := by
  by_cases hfP : ∀ p ∈ P, ∀ q ∈ P, WEq G p q
  · exact Or.inl (finC_of G a0 b0 hX.2.1 P hfP)
  by_cases hfQ : ∀ p ∈ Q, ∀ q ∈ Q, WEq G p q
  · exact Or.inr (finC_of G a0 b0 hX.2.1 Q hfQ)
  push_neg at hfP hfQ
  obtain ⟨p, hp, p', hp', hn⟩ := hfP
  obtain ⟨q, hq, q', hq', hn'⟩ := hfQ
  exact (kill G a0 b0 u w hX N p p' q q' hn hn' (hP p hp p' hp') (hQ q hq q' hq')
    (hPQ p hp q hq)).elim
lemma pw_front (G : SimpleGraph V) (w r : ℕ) (T : Finset V) (z : V)
    (hz : ∀ s, G.Adj z s → s ∈ T ∨ pw G w r s = 0) :
    pw G w (r + 1) z = ∑ s ∈ T, pw G w r s * aE ℤ G z s := by
  have h := Finset.sum_subset (Finset.subset_univ T) (f := fun s => aE ℤ G z s * pw G w r s)
    (by
      intro s _ hs
      by_cases h : G.Adj z s
      · rcases hz s h with h' | h'
        · exact absurd h' hs
        · simp only [h', mul_zero]
      · simp only [aE_nadj G h, zero_mul])
  rw [pw_succ, ← h]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _
lemma card_adj (G : SimpleGraph V) (x : V) (T : Finset V) :
    ((T.filter (fun z => G.Adj x z)).card : ℤ) = ∑ z ∈ T, aE ℤ G x z := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold aE
  split_ifs <;> rfl
lemma card_nadj (G : SimpleGraph V) (x : V) (T : Finset V) :
    ((T.filter (fun z => ¬ G.Adj x z)).card : ℤ) = T.card - ∑ z ∈ T, aE ℤ G x z := by
  have h := Finset.card_filter_add_card_filter_not (s := T) (fun z => G.Adj x z)
  have h' := card_adj G x T
  have h3 : ((T.filter (fun z => G.Adj x z)).card : ℤ) +
      ((T.filter (fun z => ¬ G.Adj x z)).card : ℤ) = T.card := by exact_mod_cast h
  linarith
lemma hand (G : SimpleGraph V) : Even (∑ v, G.degree v) := by
  rw [G.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _
lemma deg_le_of_nonadj (G : SimpleGraph V) (z : V) (X : Finset V) (hX : ∀ x ∈ X, ¬ G.Adj z x) :
    G.degree z + X.card ≤ Fintype.card V := by
  have hsub : G.neighborFinset z ⊆ Xᶜ := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_compl.mpr fun h => hX y h hy
  have h := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl] at h
  have := Finset.card_le_univ X
  omega
lemma equi0 (G : SimpleGraph V) (S : Finset V)
    (hd : ∀ z z', z ∉ S → z' ∉ S → G.degree z = G.degree z')
    (hS : ∀ s ∈ S, ∀ z z', z ∉ S → z' ∉ S → aE ℤ G z s = aE ℤ G z' s) :
    ∀ z z', z ∉ S → z' ∉ S → WEq G z z' := by
  have key : ∀ k, ∀ z z', z ∉ S → z' ∉ S → wc G k z = wc G k z' := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro z z' hz hz'
      have e1 := wc_step G k (wc G k z) S (fun j hj => ih j z hj hz) z
      have e2 := wc_step G k (wc G k z) S (fun j hj => ih j z hj hz) z'
      have hdz : (G.degree z : ℤ) = G.degree z' := by exact_mod_cast hd z z' hz hz'
      have e3 : ∑ s ∈ S, (wc G k s - wc G k z) * aE ℤ G z s =
          ∑ s ∈ S, (wc G k s - wc G k z) * aE ℤ G z' s :=
        Finset.sum_congr rfl fun s hs => by rw [hS s hs z z' hz hz']
      rw [e1, e2, hdz, e3]
  exact fun z z' hz hz' k => key k z z' hz hz'
lemma equi_kill (G : SimpleGraph V) (a0 b0 : V) (h1 : OneRep G a0 b0) (S : Finset V)
    (h : ∀ z z', z ∉ S → z' ∉ S → WEq G z z') : Fintype.card V ≤ S.card + 2 := by
  have h3 := (weq_card G a0 b0 h1 Sᶜ (fun p hp q hq =>
    h p q (Finset.mem_compl.mp hp) (Finset.mem_compl.mp hq))).1
  rw [Finset.card_compl] at h3
  omega
lemma tri_count (B : Finset V) (g : V → ℤ) (hg : ∀ z ∈ B, g z = -1 ∨ g z = 0 ∨ g z = 1) :
    (∑ z ∈ B, g z = ((B.filter (fun z => g z = 1)).card : ℤ) -
      (B.filter (fun z => g z = -1)).card) ∧
    B.card = (B.filter (fun z => g z = 1)).card + (B.filter (fun z => g z = -1)).card +
      (B.filter (fun z => g z = 0)).card := by
  constructor
  · rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases hg z hz with h | h | h <;> rw [h] <;> norm_num
  · rw [Finset.card_eq_sum_ones B, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases hg z hz with h | h | h <;> rw [h] <;> norm_num
lemma sum01 (G : SimpleGraph V) (z : V) (T : Finset V) (hT : T.card ≤ 1) :
    ∑ j ∈ T, aE ℤ G z j = 0 ∨ ∑ j ∈ T, aE ℤ G z j = 1 := by
  rcases Nat.eq_zero_or_pos T.card with h | h
  · rw [Finset.card_eq_zero.mp h]; left; simp
  · obtain ⟨x, rfl⟩ := (Finset.card_eq_one (s := T)).mp (by omega)
    rw [Finset.sum_singleton]; exact aE_01 G z x
lemma par (u n k c : ℤ) (h : u * n = 2 * k) (hn : n = 2 * c + 1) : ∃ t, u = 2 * t :=
  ⟨k - u * c, by rw [hn] at h; linear_combination h⟩
lemma deg_le3 (G : SimpleGraph V) (z x y : V) (h1 : z ≠ x) (h2 : z ≠ y) (h3 : x ≠ y)
    (n1 : ¬ G.Adj z x) (n2 : ¬ G.Adj z y) : G.degree z + 3 ≤ Fintype.card V := by
  have h := deg_le_of_nonadj G z {z, x, y} (by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact G.irrefl
    · exact n1
    · exact n2)
  rw [Finset.card_eq_three.mpr ⟨z, x, y, h1, h2, h3, rfl⟩] at h
  exact h
lemma deg_le2 (G : SimpleGraph V) (z x : V) (h1 : z ≠ x) (n1 : ¬ G.Adj z x) :
    G.degree z + 2 ≤ Fintype.card V := by
  have h := deg_le_of_nonadj G z {z, x} (by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact G.irrefl
    · exact n1)
  rw [Finset.card_pair h1] at h
  exact h
lemma adj_of_aE (G : SimpleGraph V) {i j : V} (h : aE ℤ G i j = 1) : G.Adj i j := by
  by_contra hn
  rw [aE_nadj G hn] at h
  norm_num at h
lemma nadj_of_aE (G : SimpleGraph V) {i j : V} (h : aE ℤ G i j = 0) : ¬ G.Adj i j := by
  intro hn
  rw [aE_adj G hn] at h
  norm_num at h
set_option maxHeartbeats 1600000 in
theorem t1_core (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w)
    (a b : V) (hab : a ≠ b) (hWab : ∀ l, G.degree l = w ↔ l = a ∨ l = b)
    (p q : V) (hpq : ¬ WEq G p q) (hp : G.degree p = u) (hq : G.degree q = u)
    (hp1 : aE ℤ G p a + aE ℤ G p b = 1) (hq1 : aE ℤ G q a + aE ℤ G q b = 1) : False := by
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, -, -⟩ := hX
  have hda : G.degree a = w := (hWab a).mpr (Or.inl rfl)
  have hdb : G.degree b = w := (hWab b).mpr (Or.inr rfl)
  have hU : ∀ z, z ≠ a → z ≠ b → G.degree z = u := by
    intro z hza hzb
    rcases h2 z with e | e
    · exact e
    · rcases (hWab z).mp e with e' | e'
      · exact absurd e' hza
      · exact absurd e' hzb
  have hpa : p ≠ a := fun e => huw (by rw [← hp, e, hda])
  have hpb : p ≠ b := fun e => huw (by rw [← hp, e, hdb])
  have hqa : q ≠ a := fun e => huw (by rw [← hq, e, hda])
  have hqb : q ≠ b := fun e => huw (by rw [← hq, e, hdb])
  have hwab : WEq G a b := hWf a b hda hdb
  have hnw : ∀ z z', z ≠ a → z ≠ b → z ≠ z' → ¬ WEq G z z' := by
    intro z z' hza hzb hne hw
    rcases h1 a b hwab with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hab e
    · rcases h1 z z' hw with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hne e
      · exact hza (e3.trans e1.symm)
      · exact hzb (e3.trans e2.symm)
    · rcases h1 z z' hw with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hne e
      · exact hzb (e3.trans e2.symm)
      · exact hza (e3.trans e1.symm)
  have pw0 : ∀ z, pw G w 0 z = if z = a ∨ z = b then 1 else 0 := by
    intro z
    rw [pw_zero]
    by_cases hz : z = a ∨ z = b
    · rw [if_pos hz, if_pos ((hWab z).mpr hz)]
    · rw [if_neg hz, if_neg (fun e => hz ((hWab z).mp e))]
  have pw1 : ∀ z, pw G w 1 z = aE ℤ G z a + aE ℤ G z b := by
    intro z
    have e : pw G w 1 z = ∑ j, aE ℤ G z j * pw G w 0 j := rfl
    have ht : ∀ j, aE ℤ G z j * pw G w 0 j =
        (if j = a then aE ℤ G z j else 0) + (if j = b then aE ℤ G z j else 0) := by
      intro j
      rw [pw0]
      by_cases c1 : j = a
      · have c2 : j ≠ b := fun e => hab (c1.symm.trans e)
        rw [if_pos (Or.inl c1), if_pos c1, if_neg c2]; ring
      · by_cases c2 : j = b
        · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2]; ring
        · rw [if_neg (by tauto), if_neg c1, if_neg c2]; ring
    rw [e, Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  have e01 : ∀ z, aE ℤ G z a + aE ℤ G z b = 0 ∨ aE ℤ G z a + aE ℤ G z b = 1 ∨
      aE ℤ G z a + aE ℤ G z b = 2 := by
    intro z
    rcases aE_01 G z a with h | h <;> rcases aE_01 G z b with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨U1, mU1⟩ : ∃ U1 : Finset V, ∀ z, z ∈ U1 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 1) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 1),
      fun z => by simp⟩
  obtain ⟨U0, mU0⟩ : ∃ U0 : Finset V, ∀ z, z ∈ U0 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 0) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 0),
      fun z => by simp⟩
  obtain ⟨U2, mU2⟩ : ∃ U2 : Finset V, ∀ z, z ∈ U2 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 2) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 2),
      fun z => by simp⟩
  have agree1 : ∀ z z', z ≠ a → z ≠ b → z' ≠ a → z' ≠ b →
      aE ℤ G z a + aE ℤ G z b = aE ℤ G z' a + aE ℤ G z' b →
      ∀ m ≤ 1, pw G w m z = pw G w m z' := by
    intro z z' c1 c2 c3 c4 he m hm
    interval_cases m
    · rw [pw0, pw0, if_neg (by tauto), if_neg (by tauto)]
    · rw [pw1, pw1, he]
  have hpq1 := agree1 p q hpa hpb hqa hqb (hp1.trans hq1.symm)
  have cU0 : U0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨x1, x2, x3⟩ := (mU0 x).mp hx
    obtain ⟨y1, y2, y3⟩ := (mU0 y).mp hy
    refine kill G a0 b0 u w hX' 1 p q x y hpq (hnw x y x1 x2 hne) hpq1
      (agree1 x y x1 x2 y1 y2 (x3.trans y3.symm)) ?_
    rw [pw1, pw1, hp1, x3]; norm_num
  have cU2 : U2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨x1, x2, x3⟩ := (mU2 x).mp hx
    obtain ⟨y1, y2, y3⟩ := (mU2 y).mp hy
    refine kill G a0 b0 u w hX' 1 p q x y hpq (hnw x y x1 x2 hne) hpq1
      (agree1 x y x1 x2 y1 y2 (x3.trans y3.symm)) ?_
    rw [pw1, pw1, hp1, x3]; norm_num
  have tri : ∀ z, z ≠ a → z ≠ b → z ∈ U0 ∨ z ∈ U1 ∨ z ∈ U2 := by
    intro z c1 c2
    rcases e01 z with e | e | e
    · exact Or.inl ((mU0 z).mpr ⟨c1, c2, e⟩)
    · exact Or.inr (Or.inl ((mU1 z).mpr ⟨c1, c2, e⟩))
    · exact Or.inr (Or.inr ((mU2 z).mpr ⟨c1, c2, e⟩))
  have part : ∀ j : V, (1 : ℤ) = (if j = a then 1 else 0) + (if j = b then 1 else 0) +
      (if j ∈ U0 then 1 else 0) + (if j ∈ U2 then 1 else 0) + (if j ∈ U1 then 1 else 0) := by
    intro j
    by_cases c1 : j = a
    · have c2 : j ≠ b := fun e => hab (c1.symm.trans e)
      have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).1 c1
      have n1 : j ∉ U1 := fun h => ((mU1 j).mp h).1 c1
      have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).1 c1
      rw [if_pos c1, if_neg c2, if_neg n0, if_neg n1, if_neg n2]; norm_num
    · by_cases c2 : j = b
      · have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).2.1 c2
        have n1 : j ∉ U1 := fun h => ((mU1 j).mp h).2.1 c2
        have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).2.1 c2
        rw [if_neg c1, if_pos c2, if_neg n0, if_neg n1, if_neg n2]; norm_num
      · rcases e01 j with e | e | e
        · have n0 : j ∈ U0 := (mU0 j).mpr ⟨c1, c2, e⟩
          have n1 : j ∉ U1 := fun h => by have := ((mU1 j).mp h).2.2; omega
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [if_neg c1, if_neg c2, if_pos n0, if_neg n1, if_neg n2]; norm_num
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n1 : j ∈ U1 := (mU1 j).mpr ⟨c1, c2, e⟩
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [if_neg c1, if_neg c2, if_neg n0, if_pos n1, if_neg n2]; norm_num
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n1 : j ∉ U1 := fun h => by have := ((mU1 j).mp h).2.2; omega
          have n2 : j ∈ U2 := (mU2 j).mpr ⟨c1, c2, e⟩
          rw [if_neg c1, if_neg c2, if_neg n0, if_neg n1, if_pos n2]; norm_num
  have degp : ∀ x : V, (G.degree x : ℤ) = aE ℤ G x a + aE ℤ G x b + ∑ j ∈ U0, aE ℤ G x j +
      ∑ j ∈ U2, aE ℤ G x j + ∑ j ∈ U1, aE ℤ G x j := by
    intro x
    rw [← deg_sum G x]
    have ht : ∀ j, aE ℤ G x j = (if j = a then aE ℤ G x j else 0) +
        (if j = b then aE ℤ G x j else 0) + (if j ∈ U0 then aE ℤ G x j else 0) +
        (if j ∈ U2 then aE ℤ G x j else 0) + (if j ∈ U1 then aE ℤ G x j else 0) := by
      intro j
      have hj := part j
      have e : aE ℤ G x j = aE ℤ G x j * ((if j = a then 1 else 0) + (if j = b then 1 else 0) +
          (if j ∈ U0 then 1 else 0) + (if j ∈ U2 then 1 else 0) + (if j ∈ U1 then 1 else 0)) := by
        rw [← hj, mul_one]
      refine e.trans ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => ht j)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter]
  have cardp : (Fintype.card V : ℤ) = 2 + U0.card + U2.card + U1.card := by
    have e : (Fintype.card V : ℤ) = ∑ j : V, (1 : ℤ) := by simp
    rw [e, Finset.sum_congr rfl (fun j _ => part j)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have sum1 : (2 : ℤ) * w = 2 * aE ℤ G a b + U1.card + 2 * U2.card := by
    have ha := degp a
    have hb := degp b
    have s0 : ∑ j ∈ U0, aE ℤ G a j + ∑ j ∈ U0, aE ℤ G b j = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU0 j).mp hj).2.2
    have s2 : ∑ j ∈ U2, aE ℤ G a j + ∑ j ∈ U2, aE ℤ G b j = 2 * U2.card := by
      have e : ∀ j ∈ U2, aE ℤ G a j + aE ℤ G b j = 2 := fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU2 j).mp hj).2.2
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      ring
    have s1 : ∑ j ∈ U1, aE ℤ G a j + ∑ j ∈ U1, aE ℤ G b j = U1.card := by
      have e : ∀ j ∈ U1, aE ℤ G a j + aE ℤ G b j = 1 := fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU1 j).mp hj).2.2
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [aE_self, hda] at ha
    rw [aE_self, hdb, aE_symm G b a] at hb
    linarith
  have degsum : ((∑ v, G.degree v : ℕ) : ℤ) = u * Fintype.card V + 2 * w - 2 * u := by
    push_cast
    have ht : ∀ v : V, (G.degree v : ℤ) = u + ((w : ℤ) - u) * (if v = a then 1 else 0) +
        ((w : ℤ) - u) * (if v = b then 1 else 0) := by
      intro v
      by_cases c1 : v = a
      · have c2 : v ≠ b := fun e => hab (c1.symm.trans e)
        rw [if_pos c1, if_neg c2, c1, hda]; ring
      · by_cases c2 : v = b
        · rw [if_neg c1, if_pos c2, c2, hdb]; ring
        · rw [if_neg c1, if_neg c2, hU v c1 c2]; ring
    rw [Finset.sum_congr rfl (fun v _ => ht v)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨g, hg⟩ : ∃ g : V → ℤ, ∀ z, g z = ∑ j ∈ U2, aE ℤ G z j - ∑ j ∈ U0, aE ℤ G z j :=
    ⟨_, fun z => rfl⟩
  have pw1' : ∀ j, pw G w 1 j = 1 + (aE ℤ G a b - 1) * (if j = a then 1 else 0) +
      (aE ℤ G a b - 1) * (if j = b then 1 else 0) + (if j ∈ U2 then 1 else 0) -
      (if j ∈ U0 then 1 else 0) := by
    intro j
    rw [pw1]
    by_cases c1 : j = a
    · have c2 : j ≠ b := fun e => hab (c1.symm.trans e)
      have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).1 c1
      have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).1 c1
      rw [if_pos c1, if_neg c2, if_neg n0, if_neg n2, c1, aE_self]; ring
    · by_cases c2 : j = b
      · have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).2.1 c2
        have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).2.1 c2
        rw [if_neg c1, if_pos c2, if_neg n0, if_neg n2, c2, aE_self, aE_symm G b a]; ring
      · rcases e01 j with e | e | e
        · have n0 : j ∈ U0 := (mU0 j).mpr ⟨c1, c2, e⟩
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [e, if_neg c1, if_neg c2, if_pos n0, if_neg n2]; ring
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [e, if_neg c1, if_neg c2, if_neg n0, if_neg n2]; ring
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n2 : j ∈ U2 := (mU2 j).mpr ⟨c1, c2, e⟩
          rw [e, if_neg c1, if_neg c2, if_neg n0, if_pos n2]; ring
  have pw2 : ∀ z, z ≠ a → z ≠ b → aE ℤ G z a + aE ℤ G z b = 1 →
      pw G w 2 z = aE ℤ G a b + u - 1 + g z := by
    intro z hza hzb hz1
    have e : pw G w 2 z = ∑ j, aE ℤ G z j * pw G w 1 j := rfl
    have ht : ∀ j, aE ℤ G z j * pw G w 1 j = aE ℤ G z j +
        (aE ℤ G a b - 1) * (if j = a then aE ℤ G z j else 0) +
        (aE ℤ G a b - 1) * (if j = b then aE ℤ G z j else 0) +
        (if j ∈ U2 then aE ℤ G z j else 0) - (if j ∈ U0 then aE ℤ G z j else 0) := by
      intro j
      rw [pw1' j]
      split_ifs <;> ring
    rw [e, Finset.sum_congr rfl (fun j _ => ht j)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter,
      deg_sum]
    rw [hg, hU z hza hzb]
    linear_combination (aE ℤ G a b - 1) * hz1
  have agree2 : ∀ z z', z ∈ U1 → z' ∈ U1 → g z = g z' →
      ∀ m ≤ 2, pw G w m z = pw G w m z' := by
    intro z z' hz hz' he m hm
    obtain ⟨z1, z2, z3⟩ := (mU1 z).mp hz
    obtain ⟨y1, y2, y3⟩ := (mU1 z').mp hz'
    by_cases hm2 : m = 2
    · subst hm2
      rw [pw2 z z1 z2 z3, pw2 z' y1 y2 y3, he]
    · exact agree1 z z' z1 z2 y1 y2 (z3.trans y3.symm) m (by omega)
  have hgr : ∀ z ∈ U1, g z = -1 ∨ g z = 0 ∨ g z = 1 := by
    intro z _
    rw [hg]
    rcases sum01 G z U2 cU2 with h | h <;> rcases sum01 G z U0 cU0 with h' | h' <;>
      rw [h, h'] <;> norm_num
  have cells : ∀ c c' : ℤ, c ≠ c' → 1 < (U1.filter (fun z => g z = c)).card →
      1 < (U1.filter (fun z => g z = c')).card → False := by
    intro c c' hcc h h'
    obtain ⟨z, hz, z', hz', hne⟩ := Finset.one_lt_card.mp h
    obtain ⟨y, hy, y', hy', hne'⟩ := Finset.one_lt_card.mp h'
    rw [Finset.mem_filter] at hz hz' hy hy'
    obtain ⟨z1, z2, z3⟩ := (mU1 z).mp hz.1
    obtain ⟨y1, y2, y3⟩ := (mU1 y).mp hy.1
    refine kill G a0 b0 u w hX' 2 z z' y y' (hnw z z' z1 z2 hne) (hnw y y' y1 y2 hne')
      (agree2 z z' hz.1 hz'.1 (hz.2.trans hz'.2.symm))
      (agree2 y y' hy.1 hy'.1 (hy.2.trans hy'.2.symm)) ?_
    rw [pw2 z z1 z2 z3, pw2 y y1 y2 y3, hz.2, hy.2]
    intro h; apply hcc; linarith
  obtain ⟨tc1, tc2⟩ := tri_count U1 g hgr
  have eq_end : ∀ S : Finset V, a ∈ S → b ∈ S → (∀ z, z ∉ S → z ∈ U1) →
      (∀ s ∈ S, s ≠ a → s ≠ b → ∀ z z', z ∈ U1 → z' ∈ U1 → aE ℤ G z s = aE ℤ G z' s) →
      Fintype.card V ≤ S.card + 2 := by
    intro S haS hbS hS1 hSs
    refine equi_kill G a0 b0 h1 S (equitable_weq G a b hab hwab S haS hbS ?_ ?_ ?_)
    · intro z z' hz hz'
      obtain ⟨z1, z2, -⟩ := (mU1 z).mp (hS1 z hz)
      obtain ⟨y1, y2, -⟩ := (mU1 z').mp (hS1 z' hz')
      rw [hU z z1 z2, hU z' y1 y2]
    · intro s hs hsa hsb z z' hz hz'
      exact hSs s hs hsa hsb z z' (hS1 z hz) (hS1 z' hz')
    · intro z z' hz hz'
      rw [((mU1 z).mp (hS1 z hz)).2.2, ((mU1 z').mp (hS1 z' hz')).2.2]
  obtain ⟨K, hK⟩ := hand G
  rw [hK] at degsum
  push_cast at degsum
  have hU0c : U0 = ∅ ∨ ∃ x0, U0 = {x0} := by
    rcases Nat.eq_zero_or_pos U0.card with h | h
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr (Finset.card_eq_one.mp (by omega))
  have hU2c : U2 = ∅ ∨ ∃ x2, U2 = {x2} := by
    rcases Nat.eq_zero_or_pos U2.card with h | h
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr (Finset.card_eq_one.mp (by omega))
  rcases hU0c with h0 | ⟨x0, h0⟩ <;> rcases hU2c with h2' | ⟨x2, h2'⟩
  ·
    have h3 := eq_end {a, b} (by simp) (by simp) (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases tri z hz.1 hz.2 with h | h | h
      · rw [h0] at h; simp at h
      · exact h
      · rw [h2'] at h; simp at h) (fun s hs hsa hsb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      tauto)
    have h4 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  ·
    have hx2 := (mU2 x2).mp (by rw [h2']; simp)
    have gx : ∀ z, g z = aE ℤ G z x2 := by intro z; rw [hg, h0, h2']; simp
    have dx := degp x2
    rw [h0, h2', hU x2 hx2.1 hx2.2.1] at dx
    simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dx
    have sg : ∑ z ∈ U1, g z = u - 2 := by
      rw [Finset.sum_congr rfl (fun z _ => (gx z).trans (aE_symm G z x2))]
      linarith [hx2.2.2]
    have cm : (U1.filter (fun z => g z = -1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz
      rw [gx] at hz
      rcases aE_01 G z x2 with h | h <;> omega
    have cn := cardp
    rw [h0, h2'] at cn
    simp only [Finset.card_empty, Finset.card_singleton] at cn
    have s1 := sum1
    rw [h2'] at s1
    simp only [Finset.card_singleton] at s1
    have nonb : ∃ c, (c = a ∨ c = b) ∧ ¬ G.Adj p c := by
      rcases aE_01 G p a with h | h
      · exact ⟨a, Or.inl rfl, nadj_of_aE G h⟩
      · exact ⟨b, Or.inr rfl, nadj_of_aE G (by linarith)⟩
    obtain ⟨c, hc, hpc⟩ := nonb
    have up := deg_le2 G p c (by rcases hc with rfl | rfl; exact hpa; exact hpb) hpc
    rw [hp] at up
    have hz2 : 1 < (U1.filter (fun z => g z = 0)).card := by
      have hpos : 0 < (U1.filter (fun z => g z = 0)).card := by
        push_cast at cn
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hz
      obtain ⟨z1, z2, z3⟩ := (mU1 z).mp hz.1
      have hzx : ¬ G.Adj z x2 := nadj_of_aE G (by rw [← gx]; exact hz.2)
      have hzne : z ≠ x2 := by
        intro e
        rw [e] at z3
        linarith [hx2.2.2]
      obtain ⟨c', hc', hzc⟩ : ∃ c, (c = a ∨ c = b) ∧ ¬ G.Adj z c := by
        rcases aE_01 G z a with h | h
        · exact ⟨a, Or.inl rfl, nadj_of_aE G h⟩
        · exact ⟨b, Or.inr rfl, nadj_of_aE G (by linarith)⟩
      have h3 := deg_le3 G z x2 c' hzne (by rcases hc' with rfl | rfl; exact z1; exact z2)
        (by rcases hc' with rfl | rfl; exact hx2.1; exact hx2.2.1) hzx hzc
      rw [hU z z1 z2] at h3
      push_cast at cn
      omega
    have hp1' : (U1.filter (fun z => g z = 1)).card ≤ 1 := by
      by_contra h
      exact cells 1 0 (by norm_num) (by omega) hz2
    push_cast at cn s1
    obtain ⟨t, ht⟩ := par u (Fintype.card V) (K - w + u) (w - aE ℤ G a b) (by linarith)
      (by linarith)
    have hu2 : u = 2 := by omega
    have hempty : (U1.filter (fun z => g z = 1)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hempty
    have h3 := eq_end {a, b, x2} (by simp) (by simp) (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases tri z hz.1 hz.2.1 with h | h | h
      · rw [h0] at h; simp at h
      · exact h
      · rw [h2'] at h; simp at h; exact absurd h hz.2.2) (fun s hs hsa hsb z z' hz hz' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hs' : s = x2 := by tauto
      rw [hs']
      have e1 := hempty hz
      have e2 := hempty hz'
      rw [gx] at e1 e2
      rcases aE_01 G z x2 with h | h <;> rcases aE_01 G z' x2 with h' | h' <;> omega)
    have h4 : ({a, b, x2} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  ·
    have hx0 := (mU0 x0).mp (by rw [h0]; simp)
    have gx : ∀ z, g z = - aE ℤ G z x0 := by intro z; rw [hg, h0, h2']; simp
    have dx := degp x0
    rw [h0, h2', hU x0 hx0.1 hx0.2.1] at dx
    simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dx
    have sg : ∑ z ∈ U1, g z = - u := by
      have e : ∀ z ∈ U1, g z = - aE ℤ G x0 z := fun z _ => by rw [gx, aE_symm]
      rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
      linarith [hx0.2.2]
    have cp : (U1.filter (fun z => g z = 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hz
      rw [gx] at hz
      rcases aE_01 G z x0 with h | h <;> omega
    have cn := cardp
    rw [h0, h2'] at cn
    simp only [Finset.card_empty, Finset.card_singleton] at cn
    have s1 := sum1
    rw [h2'] at s1
    simp only [Finset.card_empty] at s1
    have hx0a : aE ℤ G x0 a = 0 := by
      rcases aE_01 G x0 a with h | h <;> rcases aE_01 G x0 b with h' | h' <;>
        first | exact h | (have := hx0.2.2; omega)
    have hx0b : aE ℤ G x0 b = 0 := by have := hx0.2.2; omega
    have h3 := deg_le3 G x0 a b hx0.1 hx0.2.1 hab (nadj_of_aE G hx0a) (nadj_of_aE G hx0b)
    rw [hU x0 hx0.1 hx0.2.1] at h3
    have upos : 0 < u := by
      rw [← hp, G.degree_pos_iff_exists_adj]
      rcases aE_01 G p a with h | h
      · exact ⟨b, adj_of_aE G (by linarith)⟩
      · exact ⟨a, adj_of_aE G h⟩
    obtain ⟨t, ht⟩ := par u (Fintype.card V) (K - w + u) (w - aE ℤ G a b + 1) (by linarith)
      (by push_cast at cn s1 ⊢; linarith)
    push_cast at cn s1
    have hm2 : 1 < (U1.filter (fun z => g z = -1)).card := by omega
    have hz1 : (U1.filter (fun z => g z = 0)).card ≤ 1 := by
      by_contra h
      exact cells (-1) 0 (by norm_num) hm2 (by omega)
    have hempty : (U1.filter (fun z => g z = 0)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hempty
    have h5 := eq_end {a, b, x0} (by simp) (by simp) (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases tri z hz.1 hz.2.1 with h | h | h
      · rw [h0] at h; simp at h; exact absurd h hz.2.2
      · exact h
      · rw [h2'] at h; simp at h) (fun s hs hsa hsb z z' hz hz' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hs' : s = x0 := by tauto
      rw [hs']
      have e1 := hempty hz
      have e2 := hempty hz'
      rw [gx] at e1 e2
      rcases aE_01 G z x0 with h | h <;> rcases aE_01 G z' x0 with h' | h' <;> omega)
    have h4 : ({a, b, x0} : Finset V).card ≤ 3 := Finset.card_le_three
    omega
  ·
    have hx0 := (mU0 x0).mp (by rw [h0]; simp)
    have hx2 := (mU2 x2).mp (by rw [h2']; simp)
    have gx : ∀ z, g z = aE ℤ G z x2 - aE ℤ G z x0 := by intro z; rw [hg, h0, h2']; simp
    have dx0 := degp x0
    rw [h0, h2', hU x0 hx0.1 hx0.2.1] at dx0
    simp only [Finset.sum_singleton, aE_self] at dx0
    have dx2 := degp x2
    rw [h0, h2', hU x2 hx2.1 hx2.2.1] at dx2
    simp only [Finset.sum_singleton, aE_self] at dx2
    have sg : ∑ z ∈ U1, g z = -2 := by
      have e : ∀ z ∈ U1, g z = aE ℤ G x2 z - aE ℤ G x0 z := fun z _ => by
        rw [gx, aE_symm G z x2, aE_symm G z x0]
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
      have := aE_symm G x0 x2
      linarith [hx0.2.2, hx2.2.2]
    have cn := cardp
    rw [h0, h2'] at cn
    simp only [Finset.card_singleton] at cn
    push_cast at cn
    have hm2 : 1 < (U1.filter (fun z => g z = -1)).card := by omega
    have hp1' : (U1.filter (fun z => g z = 1)).card ≤ 1 := by
      by_contra h
      exact cells (-1) 1 (by norm_num) hm2 (by omega)
    have hz1 : (U1.filter (fun z => g z = 0)).card ≤ 1 := by
      by_contra h
      exact cells (-1) 0 (by norm_num) hm2 (by omega)
    omega
theorem caseT1 : CaseT1 := by
  intro V _ G a0 b0 u w hX ⟨p, q, hpq, hp, hq, ⟨a, hda, hpa⟩, ⟨b, hdb, hpb⟩, ⟨c, hdc, hqc⟩,
    ⟨d, hdd, hqd⟩⟩
  have hab : a ≠ b := fun e => hpb (e ▸ hpa)
  have h1 := hX.2.1
  have hWf := hX.2.2.2.2.2.1
  have hwab : WEq G a b := hWf a b hda hdb
  have hWab : ∀ l, G.degree l = w ↔ l = a ∨ l = b := by
    intro l
    constructor
    · intro hl
      have hla := hWf l a hl hda
      rcases h1 a b hwab with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact absurd e hab
      · rcases h1 l a hla with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
        · exact Or.inl e
        · exact Or.inl (e3.trans e1.symm)
        · exact Or.inr (e3.trans e2.symm)
      · rcases h1 l a hla with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
        · exact Or.inl e
        · exact Or.inr (e3.trans e2.symm)
        · exact Or.inl (e3.trans e1.symm)
    · rintro (rfl | rfl)
      · exact hda
      · exact hdb
  have hp1 : aE ℤ G p a + aE ℤ G p b = 1 := by rw [aE_adj G hpa, aE_nadj G hpb]; norm_num
  have hq1 : aE ℤ G q a + aE ℤ G q b = 1 := by
    rcases (hWab c).mp hdc with rfl | rfl <;> rcases (hWab d).mp hdd with rfl | rfl
    · exact absurd hqc hqd
    · rw [aE_adj G hqc, aE_nadj G hqd]; norm_num
    · rw [aE_adj G hqc, aE_nadj G hqd]; norm_num
    · exact absurd hqc hqd
  exact t1_core G a0 b0 u w hX a b hab hWab p q hpq hp hq hp1 hq1
lemma front (G : SimpleGraph V) (w r : ℕ) (B : Finset V) (y : V)
    (hB0 : ∀ z ∈ B, ∀ m ≤ r, pw G w m z = 0)
    (hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = y ∨ s ∈ B) :
    ∀ z ∈ B, pw G w (r + 1) z = pw G w r y * aE ℤ G z y := by
  intro z hz
  rw [pw_front G w r {y} z (fun s hs => by
    rcases hBn z hz s hs with e | e
    · exact Or.inl (by simp [e])
    · exact Or.inr (hB0 s e r le_rfl)), Finset.sum_singleton]
lemma front2 (G : SimpleGraph V) (w r : ℕ) (B : Finset V) (c d : V) (hcd : c ≠ d)
    (hB0 : ∀ z ∈ B, ∀ m ≤ r, pw G w m z = 0)
    (hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = c ∨ s = d ∨ s ∈ B) :
    ∀ z ∈ B, pw G w (r + 1) z = pw G w r c * aE ℤ G z c + pw G w r d * aE ℤ G z d := by
  intro z hz
  rw [pw_front G w r {c, d} z (fun s hs => by
    rcases hBn z hz s hs with e | e | e
    · exact Or.inl (by simp [e])
    · exact Or.inl (by simp [e])
    · exact Or.inr (hB0 s e r le_rfl)), Finset.sum_pair hcd]
lemma cells2 (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w) (N : ℕ)
    (B : Finset V) (f : V → ℤ)
    (hag : ∀ z ∈ B, ∀ z' ∈ B, ∀ m < N, pw G w m z = pw G w m z')
    (hsep : ∀ z ∈ B, ∀ z' ∈ B, (pw G w N z = pw G w N z' ↔ f z = f z'))
    (hBw : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → ¬ WEq G z z')
    (v1 v2 : ℤ) (hne : v1 ≠ v2) (h1 : 1 < (B.filter (fun z => f z = v1)).card)
    (h2 : 1 < (B.filter (fun z => f z = v2)).card) : False := by
  obtain ⟨z, hz, z', hz', hzz⟩ := Finset.one_lt_card.mp h1
  obtain ⟨y, hy, y', hy', hyy⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hz hz' hy hy'
  have ag : ∀ x ∈ B, ∀ x' ∈ B, f x = f x' → ∀ m ≤ N, pw G w m x = pw G w m x' := by
    intro x hx x' hx' he m hm
    by_cases hmN : m = N
    · subst hmN; exact (hsep x hx x' hx').mpr he
    · exact hag x hx x' hx' m (by omega)
  exact kill G a0 b0 u w hX N z z' y y' (hBw z hz.1 z' hz'.1 hzz) (hBw y hy.1 y' hy'.1 hyy)
    (ag z hz.1 z' hz'.1 (hz.2.trans hz'.2.symm)) (ag y hy.1 y' hy'.1 (hy.2.trans hy'.2.symm))
    (fun h => hne (by rw [← hz.2, ← hy.2]; exact (hsep z hz.1 y hy.1).mp h))
lemma tail2 (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w) (r : ℕ)
    (B : Finset V) (y : V) (hy : pw G w r y ≠ 0)
    (hB0 : ∀ z ∈ B, ∀ m ≤ r, pw G w m z = 0)
    (hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = y ∨ s ∈ B)
    (hBw : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → ¬ WEq G z z')
    (ht : 2 ≤ ∑ z ∈ B, aE ℤ G y z) (hcard : ∑ z ∈ B, aE ℤ G y z + 2 ≤ B.card) : False := by
  have hfr := front G w r B y hB0 hBn
  have c1 := card_adj G y B
  have c2 := card_nadj G y B
  have e1 : B.filter (fun z => aE ℤ G z y = 1) = B.filter (fun z => G.Adj y z) := by
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h; exact (adj_of_aE G h).symm
    · intro h; exact aE_adj G h.symm
  have e0 : B.filter (fun z => aE ℤ G z y = 0) = B.filter (fun z => ¬ G.Adj y z) := by
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h h'; exact nadj_of_aE G h h'.symm
    · intro h; exact aE_nadj G (fun h' => h h'.symm)
  refine cells2 G a0 b0 u w hX (r + 1) B (fun z => aE ℤ G z y)
    (fun z hz z' hz' m hm => by rw [hB0 z hz m (by omega), hB0 z' hz' m (by omega)])
    (fun z hz z' hz' => by
      rw [hfr z hz, hfr z' hz']
      constructor
      · intro h; exact mul_left_cancel₀ hy h
      · intro h
        have h' : aE ℤ G z y = aE ℤ G z' y := h
        rw [h']) hBw 1 0 (by norm_num) ?_ ?_
  · show 1 < (B.filter (fun z => aE ℤ G z y = 1)).card
    rw [e1]; omega
  · show 1 < (B.filter (fun z => aE ℤ G z y = 0)).card
    rw [e0]; omega
lemma tail1 (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w) (r : ℕ)
    (B : Finset V) (y : V) (hyB : y ∉ B) (hy : pw G w r y ≠ 0)
    (hB0 : ∀ z ∈ B, ∀ m ≤ r, pw G w m z = 0)
    (hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = y ∨ s ∈ B)
    (hBw : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → ¬ WEq G z z')
    (hu : ∀ z ∈ B, G.degree z = 3) (ht : ∑ z ∈ B, aE ℤ G y z = 1) (hcard : 5 ≤ B.card) :
    False := by
  have hfr := front G w r B y hB0 hBn
  have hP : (B.filter (fun z => G.Adj y z)).card = 1 := by
    have := card_adj G y B
    omega
  obtain ⟨y2, hy2⟩ := Finset.card_eq_one.mp hP
  have hy2m : y2 ∈ B ∧ G.Adj y y2 := by
    have : y2 ∈ B.filter (fun z => G.Adj y z) := by rw [hy2]; simp
    exact Finset.mem_filter.mp this
  have honly : ∀ z ∈ B, G.Adj y z → z = y2 := by
    intro z hz hadj
    have : z ∈ B.filter (fun z => G.Adj y z) := Finset.mem_filter.mpr ⟨hz, hadj⟩
    rw [hy2] at this
    simpa using this
  have hsub : ∑ j, aE ℤ G y2 j = ∑ j ∈ insert y B, aE ℤ G y2 j :=
    (Finset.sum_subset (Finset.subset_univ _) (by
      intro s _ hs
      by_contra hne
      have hadj : G.Adj y2 s := by_contra fun h => hne (aE_nadj G h)
      rcases hBn y2 hy2m.1 s hadj with e | e
      · exact hs (by simp [e])
      · exact hs (by simp [e]))).symm
  rw [Finset.sum_insert hyB, deg_sum, hu y2 hy2m.1, aE_adj G hy2m.2.symm] at hsub
  have hsum := Finset.add_sum_erase B (fun z => aE ℤ G y2 z) hy2m.1
  simp only [aE_self] at hsum
  have hce := Finset.card_erase_add_one hy2m.1
  push_cast at hsub
  refine tail2 G a0 b0 u w hX (r + 1) (B.erase y2) y2 ?_ ?_ ?_ ?_ (by linarith) (by
    have : ((B.erase y2).card : ℤ) + 1 = B.card := by exact_mod_cast hce
    have : (5 : ℤ) ≤ B.card := by exact_mod_cast hcard
    linarith)
  · rw [hfr y2 hy2m.1, aE_adj G hy2m.2.symm, mul_one]; exact hy
  · intro z hz m hm
    obtain ⟨hne, hzB⟩ := Finset.mem_erase.mp hz
    by_cases hm' : m = r + 1
    · subst hm'
      rw [hfr z hzB, aE_nadj G (fun h => hne (honly z hzB h.symm)), mul_zero]
    · exact hB0 z hzB m (by omega)
  · intro z hz s hs
    obtain ⟨hne, hzB⟩ := Finset.mem_erase.mp hz
    rcases hBn z hzB s hs with e | e
    · exact absurd (honly z hzB (by rw [← e]; exact hs.symm)) hne
    · by_cases hs2 : s = y2
      · exact Or.inl hs2
      · exact Or.inr (Finset.mem_erase.mpr ⟨hs2, e⟩)
  · intro z hz z' hz' hne
    exact hBw z (Finset.mem_of_mem_erase hz) z' (Finset.mem_of_mem_erase hz') hne
set_option maxHeartbeats 1600000 in
theorem mt_core (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w)
    (a b : V) (hab : a ≠ b) (hWab : ∀ l, G.degree l = w ↔ l = a ∨ l = b)
    (p q : V) (hpq : ¬ WEq G p q) (hp : G.degree p = u) (hq : G.degree q = u)
    (hp1 : aE ℤ G p a + aE ℤ G p b = 0) (hq1 : aE ℤ G q a + aE ℤ G q b = 0) : False := by
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, -, -⟩ := hX
  have hda : G.degree a = w := (hWab a).mpr (Or.inl rfl)
  have hdb : G.degree b = w := (hWab b).mpr (Or.inr rfl)
  have hU : ∀ z, z ≠ a → z ≠ b → G.degree z = u := by
    intro z hza hzb
    rcases h2 z with e | e
    · exact e
    · rcases (hWab z).mp e with e' | e'
      · exact absurd e' hza
      · exact absurd e' hzb
  have hpa : p ≠ a := fun e => huw (by rw [← hp, e, hda])
  have hpb : p ≠ b := fun e => huw (by rw [← hp, e, hdb])
  have hqa : q ≠ a := fun e => huw (by rw [← hq, e, hda])
  have hqb : q ≠ b := fun e => huw (by rw [← hq, e, hdb])
  have hwab : WEq G a b := hWf a b hda hdb
  have hnw : ∀ z z', z ≠ a → z ≠ b → z ≠ z' → ¬ WEq G z z' := by
    intro z z' hza hzb hne hw
    rcases h1 a b hwab with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hab e
    · rcases h1 z z' hw with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hne e
      · exact hza (e3.trans e1.symm)
      · exact hzb (e3.trans e2.symm)
    · rcases h1 z z' hw with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
      · exact hne e
      · exact hzb (e3.trans e2.symm)
      · exact hza (e3.trans e1.symm)
  have pw0 : ∀ z, pw G w 0 z = if z = a ∨ z = b then 1 else 0 := by
    intro z
    rw [pw_zero]
    by_cases hz : z = a ∨ z = b
    · rw [if_pos hz, if_pos ((hWab z).mpr hz)]
    · rw [if_neg hz, if_neg (fun e => hz ((hWab z).mp e))]
  have pw1 : ∀ z, pw G w 1 z = aE ℤ G z a + aE ℤ G z b := by
    intro z
    have e : pw G w 1 z = ∑ j, aE ℤ G z j * pw G w 0 j := rfl
    have ht : ∀ j, aE ℤ G z j * pw G w 0 j =
        (if j = a then aE ℤ G z j else 0) + (if j = b then aE ℤ G z j else 0) := by
      intro j
      rw [pw0]
      by_cases c1 : j = a
      · have c2 : j ≠ b := fun e => hab (c1.symm.trans e)
        rw [if_pos (Or.inl c1), if_pos c1, if_neg c2]; ring
      · by_cases c2 : j = b
        · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2]; ring
        · rw [if_neg (by tauto), if_neg c1, if_neg c2]; ring
    rw [e, Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  have e01 : ∀ z, aE ℤ G z a + aE ℤ G z b = 0 ∨ aE ℤ G z a + aE ℤ G z b = 1 ∨
      aE ℤ G z a + aE ℤ G z b = 2 := by
    intro z
    rcases aE_01 G z a with h | h <;> rcases aE_01 G z b with h' | h' <;> rw [h, h'] <;> norm_num
  obtain ⟨U1, mU1⟩ : ∃ U1 : Finset V, ∀ z, z ∈ U1 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 1) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 1),
      fun z => by simp⟩
  obtain ⟨U0, mU0⟩ : ∃ U0 : Finset V, ∀ z, z ∈ U0 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 0) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 0),
      fun z => by simp⟩
  obtain ⟨U2, mU2⟩ : ∃ U2 : Finset V, ∀ z, z ∈ U2 ↔
      (z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 2) :=
    ⟨Finset.univ.filter (fun z => z ≠ a ∧ z ≠ b ∧ aE ℤ G z a + aE ℤ G z b = 2),
      fun z => by simp⟩
  have agree1 : ∀ z z', z ≠ a → z ≠ b → z' ≠ a → z' ≠ b →
      aE ℤ G z a + aE ℤ G z b = aE ℤ G z' a + aE ℤ G z' b →
      ∀ m ≤ 1, pw G w m z = pw G w m z' := by
    intro z z' c1 c2 c3 c4 he m hm
    interval_cases m
    · rw [pw0, pw0, if_neg (by tauto), if_neg (by tauto)]
    · rw [pw1, pw1, he]
  have hpq1 := agree1 p q hpa hpb hqa hqb (hp1.trans hq1.symm)
  have cU1 : U1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨x1, x2, x3⟩ := (mU1 x).mp hx
    obtain ⟨y1, y2, y3⟩ := (mU1 y).mp hy
    refine kill G a0 b0 u w hX' 1 p q x y hpq (hnw x y x1 x2 hne) hpq1
      (agree1 x y x1 x2 y1 y2 (x3.trans y3.symm)) ?_
    rw [pw1, pw1, hp1, x3]; norm_num
  have cU2 : U2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨x1, x2, x3⟩ := (mU2 x).mp hx
    obtain ⟨y1, y2, y3⟩ := (mU2 y).mp hy
    refine kill G a0 b0 u w hX' 1 p q x y hpq (hnw x y x1 x2 hne) hpq1
      (agree1 x y x1 x2 y1 y2 (x3.trans y3.symm)) ?_
    rw [pw1, pw1, hp1, x3]; norm_num
  have tri : ∀ z, z ≠ a → z ≠ b → z ∈ U0 ∨ z ∈ U1 ∨ z ∈ U2 := by
    intro z c1 c2
    rcases e01 z with e | e | e
    · exact Or.inl ((mU0 z).mpr ⟨c1, c2, e⟩)
    · exact Or.inr (Or.inl ((mU1 z).mpr ⟨c1, c2, e⟩))
    · exact Or.inr (Or.inr ((mU2 z).mpr ⟨c1, c2, e⟩))
  have part : ∀ j : V, (1 : ℤ) = (if j = a then 1 else 0) + (if j = b then 1 else 0) +
      (if j ∈ U0 then 1 else 0) + (if j ∈ U2 then 1 else 0) + (if j ∈ U1 then 1 else 0) := by
    intro j
    by_cases c1 : j = a
    · have c2 : j ≠ b := fun e => hab (c1.symm.trans e)
      have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).1 c1
      have n1 : j ∉ U1 := fun h => ((mU1 j).mp h).1 c1
      have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).1 c1
      rw [if_pos c1, if_neg c2, if_neg n0, if_neg n1, if_neg n2]; norm_num
    · by_cases c2 : j = b
      · have n0 : j ∉ U0 := fun h => ((mU0 j).mp h).2.1 c2
        have n1 : j ∉ U1 := fun h => ((mU1 j).mp h).2.1 c2
        have n2 : j ∉ U2 := fun h => ((mU2 j).mp h).2.1 c2
        rw [if_neg c1, if_pos c2, if_neg n0, if_neg n1, if_neg n2]; norm_num
      · rcases e01 j with e | e | e
        · have n0 : j ∈ U0 := (mU0 j).mpr ⟨c1, c2, e⟩
          have n1 : j ∉ U1 := fun h => by have := ((mU1 j).mp h).2.2; omega
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [if_neg c1, if_neg c2, if_pos n0, if_neg n1, if_neg n2]; norm_num
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n1 : j ∈ U1 := (mU1 j).mpr ⟨c1, c2, e⟩
          have n2 : j ∉ U2 := fun h => by have := ((mU2 j).mp h).2.2; omega
          rw [if_neg c1, if_neg c2, if_neg n0, if_pos n1, if_neg n2]; norm_num
        · have n0 : j ∉ U0 := fun h => by have := ((mU0 j).mp h).2.2; omega
          have n1 : j ∉ U1 := fun h => by have := ((mU1 j).mp h).2.2; omega
          have n2 : j ∈ U2 := (mU2 j).mpr ⟨c1, c2, e⟩
          rw [if_neg c1, if_neg c2, if_neg n0, if_neg n1, if_pos n2]; norm_num
  have degp : ∀ x : V, (G.degree x : ℤ) = aE ℤ G x a + aE ℤ G x b + ∑ j ∈ U0, aE ℤ G x j +
      ∑ j ∈ U2, aE ℤ G x j + ∑ j ∈ U1, aE ℤ G x j := by
    intro x
    rw [← deg_sum G x]
    have ht : ∀ j, aE ℤ G x j = (if j = a then aE ℤ G x j else 0) +
        (if j = b then aE ℤ G x j else 0) + (if j ∈ U0 then aE ℤ G x j else 0) +
        (if j ∈ U2 then aE ℤ G x j else 0) + (if j ∈ U1 then aE ℤ G x j else 0) := by
      intro j
      have hj := part j
      have e : aE ℤ G x j = aE ℤ G x j * ((if j = a then 1 else 0) + (if j = b then 1 else 0) +
          (if j ∈ U0 then 1 else 0) + (if j ∈ U2 then 1 else 0) + (if j ∈ U1 then 1 else 0)) := by
        rw [← hj, mul_one]
      refine e.trans ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => ht j)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter]
  have cardp : (Fintype.card V : ℤ) = 2 + U0.card + U2.card + U1.card := by
    have e : (Fintype.card V : ℤ) = ∑ j : V, (1 : ℤ) := by simp
    rw [e, Finset.sum_congr rfl (fun j _ => part j)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have sum1 : (2 : ℤ) * w = 2 * aE ℤ G a b + U1.card + 2 * U2.card := by
    have ha := degp a
    have hb := degp b
    have s0 : ∑ j ∈ U0, aE ℤ G a j + ∑ j ∈ U0, aE ℤ G b j = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU0 j).mp hj).2.2
    have s2 : ∑ j ∈ U2, aE ℤ G a j + ∑ j ∈ U2, aE ℤ G b j = 2 * U2.card := by
      have e : ∀ j ∈ U2, aE ℤ G a j + aE ℤ G b j = 2 := fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU2 j).mp hj).2.2
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      ring
    have s1 : ∑ j ∈ U1, aE ℤ G a j + ∑ j ∈ U1, aE ℤ G b j = U1.card := by
      have e : ∀ j ∈ U1, aE ℤ G a j + aE ℤ G b j = 1 := fun j hj => by
        rw [aE_symm G a j, aE_symm G b j]; exact ((mU1 j).mp hj).2.2
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [aE_self, hda] at ha
    rw [aE_self, hdb, aE_symm G b a] at hb
    linarith
  have hU1e : U1 = ∅ := by
    rw [← Finset.card_eq_zero]
    have := sum1
    omega
  have hpU0 : p ∈ U0 := (mU0 p).mpr ⟨hpa, hpb, hp1⟩
  have hz0 : ∀ z ∈ U0, aE ℤ G z a = 0 ∧ aE ℤ G z b = 0 := by
    intro z hz
    have := ((mU0 z).mp hz).2.2
    rcases aE_01 G z a with h | h <;> rcases aE_01 G z b with h' | h' <;> constructor <;> omega
  have hU2c : U2 = ∅ ∨ ∃ x, U2 = {x} := by
    rcases Nat.eq_zero_or_pos U2.card with h | h
    · exact Or.inl (Finset.card_eq_zero.mp h)
    · exact Or.inr (Finset.card_eq_one.mp (by omega))
  rcases hU2c with h2' | ⟨x, h2'⟩
  · have hin : ∀ z, z ∉ ({a, b} : Finset V) → z ∈ U0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rcases tri z hz.1 hz.2 with h | h | h
      · exact h
      · rw [hU1e] at h; simp at h
      · rw [h2'] at h; simp at h
    have h3 := equi_kill G a0 b0 h1 {a, b} (equi0 G {a, b}
      (fun z z' hz hz' => by
        rw [hU z ((mU0 z).mp (hin z hz)).1 ((mU0 z).mp (hin z hz)).2.1,
          hU z' ((mU0 z').mp (hin z' hz')).1 ((mU0 z').mp (hin z' hz')).2.1])
      (fun s hs z z' hz hz' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with e | e
        · rw [e, (hz0 z (hin z hz)).1, (hz0 z' (hin z' hz')).1]
        · rw [e, (hz0 z (hin z hz)).2, (hz0 z' (hin z' hz')).2]))
    have h4 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  · have hx := (mU2 x).mp (by rw [h2']; simp)
    have hB0 : ∀ z ∈ U0, ∀ m ≤ 1, pw G w m z = 0 := by
      intro z hz m hm
      obtain ⟨z1, z2, z3⟩ := (mU0 z).mp hz
      interval_cases m
      · rw [pw0, if_neg (by tauto)]
      · rw [pw1, z3]
    have hBn : ∀ z ∈ U0, ∀ s, G.Adj z s → s = x ∨ s ∈ U0 := by
      intro z hz s hs
      have hsa : s ≠ a := fun e => nadj_of_aE G (hz0 z hz).1 (by rw [← e]; exact hs)
      have hsb : s ≠ b := fun e => nadj_of_aE G (hz0 z hz).2 (by rw [← e]; exact hs)
      rcases tri s hsa hsb with h | h | h
      · exact Or.inr h
      · rw [hU1e] at h; simp at h
      · rw [h2'] at h; exact Or.inl (by simpa using h)
    have hBw : ∀ z ∈ U0, ∀ z' ∈ U0, z ≠ z' → ¬ WEq G z z' := fun z hz z' _ hne =>
      hnw z z' ((mU0 z).mp hz).1 ((mU0 z).mp hz).2.1 hne
    have hfr : ∀ z ∈ U0, pw G w 2 z = pw G w 1 x * aE ℤ G z x := front G w 1 U0 x hB0 hBn
    have hpx : pw G w 1 x = 2 := by rw [pw1]; exact hx.2.2
    have dx := degp x
    rw [hU1e, h2', hU x hx.1 hx.2.1] at dx
    simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dx
    have sx : ∑ z ∈ U0, aE ℤ G x z = u - 2 := by linarith [hx.2.2]
    have cn := cardp
    rw [hU1e, h2'] at cn
    simp only [Finset.card_empty, Finset.card_singleton] at cn
    push_cast at cn
    have up := deg_le3 G p a b hpa hpb hab (nadj_of_aE G (hz0 p hpU0).1)
      (nadj_of_aE G (hz0 p hpU0).2)
    rw [hp] at up
    have c1 := card_adj G x U0
    have hP1 : (U0.filter (fun z => G.Adj x z)).card ≤ 1 := by
      by_contra hcon
      exact tail2 G a0 b0 u w hX' 1 U0 x (by rw [hpx]; norm_num) hB0 hBn hBw (by omega)
        (by omega)
    have hu23 : u = 2 ∨ u = 3 := by omega
    rcases hu23 with hu | hu
    · have hP0 : ∀ z ∈ U0, aE ℤ G z x = 0 := by
        intro z hz
        have hc0 : (U0.filter (fun z => G.Adj x z)).card = 0 := by omega
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
        exact aE_nadj G (fun h => hc0 hz h.symm)
      have hin : ∀ z, z ∉ ({a, b, x} : Finset V) → z ∈ U0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rcases tri z hz.1 hz.2.1 with h | h | h
        · exact h
        · rw [hU1e] at h; simp at h
        · rw [h2'] at h; simp at h; exact absurd h hz.2.2
      have h3 := equi_kill G a0 b0 h1 {a, b, x} (equi0 G {a, b, x}
        (fun z z' hz hz' => by
          rw [hU z ((mU0 z).mp (hin z hz)).1 ((mU0 z).mp (hin z hz)).2.1,
            hU z' ((mU0 z').mp (hin z' hz')).1 ((mU0 z').mp (hin z' hz')).2.1])
        (fun s hs z z' hz hz' => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with e | e | e
          · rw [e, (hz0 z (hin z hz)).1, (hz0 z' (hin z' hz')).1]
          · rw [e, (hz0 z (hin z hz)).2, (hz0 z' (hin z' hz')).2]
          · rw [e, hP0 z (hin z hz), hP0 z' (hin z' hz')]))
      have h4 : ({a, b, x} : Finset V).card ≤ 3 := Finset.card_le_three
      omega
    · have hPc : (U0.filter (fun z => G.Adj x z)).card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hPc
      have hym : y ∈ U0 ∧ G.Adj x y := by
        have : y ∈ U0.filter (fun z => G.Adj x z) := by rw [hy]; simp
        exact Finset.mem_filter.mp this
      have honly : ∀ z ∈ U0, G.Adj x z → z = y := by
        intro z hz hadj
        have : z ∈ U0.filter (fun z => G.Adj x z) := Finset.mem_filter.mpr ⟨hz, hadj⟩
        rw [hy] at this
        simpa using this
      have dy := degp y
      rw [hU1e, h2', hU y ((mU0 y).mp hym.1).1 ((mU0 y).mp hym.1).2.1] at dy
      simp only [Finset.sum_empty, Finset.sum_singleton] at dy
      have hsum := Finset.add_sum_erase U0 (fun z => aE ℤ G y z) hym.1
      simp only [aE_self] at hsum
      have hyx : aE ℤ G y x = 1 := aE_adj G hym.2.symm
      have hya := (hz0 y hym.1).1
      have hyb := (hz0 y hym.1).2
      have hce := Finset.card_erase_add_one hym.1
      refine tail2 G a0 b0 u w hX' 2 (U0.erase y) y ?_ ?_ ?_ ?_ (by push_cast at dy; linarith) (by
        have : ((U0.erase y).card : ℤ) + 1 = U0.card := by exact_mod_cast hce
        push_cast at dy
        linarith)
      · rw [hfr y hym.1, hpx, hyx]; norm_num
      · intro z hz m hm
        obtain ⟨hne, hzB⟩ := Finset.mem_erase.mp hz
        by_cases hm' : m = 2
        · subst hm'
          rw [hfr z hzB, aE_nadj G (fun h => hne (honly z hzB h.symm)), mul_zero]
        · exact hB0 z hzB m (by omega)
      · intro z hz s hs
        obtain ⟨hne, hzB⟩ := Finset.mem_erase.mp hz
        rcases hBn z hzB s hs with e | e
        · exact absurd (honly z hzB (by rw [← e]; exact hs.symm)) hne
        · by_cases hs2 : s = y
          · exact Or.inl hs2
          · exact Or.inr (Finset.mem_erase.mpr ⟨hs2, e⟩)
      · intro z hz z' hz' hne
        exact hBw z (Finset.mem_of_mem_erase hz) z' (Finset.mem_of_mem_erase hz') hne
theorem ms1_core (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w)
    (v x : V) (hWv : ∀ l, G.degree l = w ↔ l = v) (hw : w = 1) (hvx : G.Adj v x)
    (honly : ∀ z, G.Adj v z → z = x) (p : V) (hpv : ¬ G.Adj p v) (hpv' : p ≠ v) : False := by
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, -, -⟩ := hX
  have hdv : G.degree v = w := (hWv v).mpr rfl
  have hU : ∀ z, z ≠ v → G.degree z = u := by
    intro z hz
    rcases h2 z with e | e
    · exact e
    · exact absurd ((hWv z).mp e) hz
  have pw0 : ∀ z, pw G w 0 z = if z = v then 1 else 0 := by
    intro z
    rw [pw_zero]
    by_cases hz : z = v
    · rw [if_pos hz, if_pos ((hWv z).mpr hz)]
    · rw [if_neg hz, if_neg (fun e => hz ((hWv z).mp e))]
  have pw1 : ∀ z, pw G w 1 z = aE ℤ G z v := by
    intro z
    have e : pw G w 1 z = ∑ s ∈ ({v} : Finset V), pw G w 0 s * aE ℤ G z s :=
      pw_front G w 0 {v} z (fun s _ => by
        by_cases hs : s = v
        · exact Or.inl (by simp [hs])
        · exact Or.inr (by rw [pw0, if_neg hs]))
    rw [e, Finset.sum_singleton, pw0, if_pos rfl, one_mul]
  have agree1 : ∀ z z', z ≠ v → z' ≠ v → aE ℤ G z v = aE ℤ G z' v →
      ∀ m ≤ 1, pw G w m z = pw G w m z' := by
    intro z z' c1 c2 he m hm
    interval_cases m
    · rw [pw0, pw0, if_neg c1, if_neg c2]
    · rw [pw1, pw1, he]
  have degsum : ((∑ z, G.degree z : ℕ) : ℤ) = u * Fintype.card V + w - u := by
    push_cast
    have ht : ∀ z : V, (G.degree z : ℤ) = u + ((w : ℤ) - u) * (if z = v then 1 else 0) := by
      intro z
      by_cases c1 : z = v
      · rw [if_pos c1, c1, hdv]; ring
      · rw [if_neg c1, hU z c1]; ring
    rw [Finset.sum_congr rfl (fun z _ => ht z)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hxv : x ≠ v := hvx.ne'
  have hpx' : p ≠ x := fun e => hpv (by rw [e]; exact hvx.symm)
  obtain ⟨B, mB, degB, cardB⟩ : ∃ B : Finset V, (∀ z, z ∈ B ↔ (z ≠ v ∧ z ≠ x)) ∧
      (∀ t, (G.degree t : ℤ) = ∑ j ∈ B, aE ℤ G t j + (aE ℤ G t v + aE ℤ G t x)) ∧
      B.card + 2 = Fintype.card V :=
    ⟨({v, x} : Finset V)ᶜ, fun z => by simp, fun t => by
      rw [deg_split G t {v, x}, Finset.sum_pair hxv.symm], by
      have := Finset.card_le_univ ({v, x} : Finset V)
      rw [Finset.card_compl]
      rw [Finset.card_pair hxv.symm] at this ⊢
      omega⟩
  have hB0 : ∀ z ∈ B, ∀ m ≤ 1, pw G w m z = 0 := by
    intro z hz m hm
    obtain ⟨z1, z2⟩ := (mB z).mp hz
    interval_cases m
    · rw [pw0, if_neg z1]
    · rw [pw1, aE_nadj G (fun h => z2 (honly z h.symm))]
  have hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = x ∨ s ∈ B := by
    intro z hz s hs
    obtain ⟨z1, z2⟩ := (mB z).mp hz
    by_cases hsx : s = x
    · exact Or.inl hsx
    · exact Or.inr ((mB s).mpr ⟨fun e => z2 (honly z (by rw [← e]; exact hs.symm)), hsx⟩)
  have hfr : ∀ z ∈ B, pw G w 2 z = pw G w 1 x * aE ℤ G z x := front G w 1 B x hB0 hBn
  have hpx : pw G w 1 x = 1 := by rw [pw1, aE_adj G hvx.symm]
  have dx := degB x
  rw [hU x hxv, aE_adj G hvx.symm, aE_self] at dx
  have c1 := card_adj G x B
  have c2 := card_nadj G x B
  have cB : (B.card : ℤ) + 2 = Fintype.card V := by exact_mod_cast cardB
  have ag2 : ∀ z ∈ B, ∀ z' ∈ B, aE ℤ G z x = aE ℤ G z' x →
      ∀ m ≤ 2, pw G w m z = pw G w m z' := by
    intro z hz z' hz' he m hm
    by_cases hm2 : m = 2
    · subst hm2; rw [hfr z hz, hfr z' hz', he]
    · rw [hB0 z hz m (by omega), hB0 z' hz' m (by omega)]
  have hd := dich G a0 b0 u w hX' 2 (B.filter (fun z => G.Adj x z))
    (B.filter (fun z => ¬ G.Adj x z))
    (fun z hz z' hz' => by
      rw [Finset.mem_filter] at hz hz'
      exact ag2 z hz.1 z' hz'.1 (by rw [aE_adj G hz.2.symm, aE_adj G hz'.2.symm]))
    (fun z hz z' hz' => by
      rw [Finset.mem_filter] at hz hz'
      exact ag2 z hz.1 z' hz'.1 (by
        rw [aE_nadj G (fun h => hz.2 h.symm), aE_nadj G (fun h => hz'.2 h.symm)]))
    (fun z hz z' hz' => by
      rw [Finset.mem_filter] at hz hz'
      rw [hfr z hz.1, hfr z' hz'.1, hpx, aE_adj G hz.2.symm,
        aE_nadj G (fun h => hz'.2 h.symm)]
      norm_num)
  have hpB : p ∈ B := (mB p).mpr ⟨hpv', hpx'⟩
  have up := deg_le2 G p v hpv' hpv
  rw [hU p hpv'] at up
  rcases hd with hF | hF
  · obtain ⟨hF1, hF2⟩ := hF
    have hu123 : u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hu123 with hu | hu | hu
    ·
      have hP0 : ∀ z ∈ B, aE ℤ G z x = 0 := by
        intro z hz
        have hc0 : (B.filter (fun z => G.Adj x z)).card = 0 := by omega
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
        exact aE_nadj G (fun h => hc0 hz h.symm)
      have h3 := equi_kill G a0 b0 h1 {v, x} (equi0 G {v, x}
        (fun z z' hz hz' => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hz'
          rw [hU z hz.1, hU z' hz'.1])
        (fun s hs z z' hz hz' => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hz'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with e | e
          · rw [e, aE_nadj G (fun h => hz.2 (honly z h.symm)),
              aE_nadj G (fun h => hz'.2 (honly z' h.symm))]
          · rw [e, hP0 z ((mB z).mpr hz), hP0 z' ((mB z').mpr hz')]))
      have h4 : ({v, x} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    ·
      obtain ⟨K, hK⟩ := hand G
      rw [hK, hu, hw] at degsum
      push_cast at degsum
      omega
    ·
      have hPc : (B.filter (fun z => G.Adj x z)).card = 2 := by omega
      obtain ⟨hcP, hdP, hcd, hwcd⟩ := hF2 hPc
      rw [Finset.mem_filter] at hcP hdP
      have hsub : ({a0, b0} : Finset V) ⊆ B.filter (fun z => G.Adj x z) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with e | e
        · rw [e]; exact Finset.mem_filter.mpr hcP
        · rw [e]; exact Finset.mem_filter.mpr hdP
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hPc, Finset.card_pair hcd])
      have hPonly : ∀ z ∈ B, G.Adj x z → z = a0 ∨ z = b0 := by
        intro z hz hxz
        have : z ∈ ({a0, b0} : Finset V) := by rw [heq]; exact Finset.mem_filter.mpr ⟨hz, hxz⟩
        simpa using this
      have hsplit : ∀ t, ∑ j ∈ B, aE ℤ G t j = aE ℤ G t a0 + aE ℤ G t b0 +
          ∑ j ∈ B.filter (fun z => ¬ G.Adj x z), aE ℤ G t j := by
        intro t
        rw [← Finset.sum_filter_add_sum_filter_not B (fun z => G.Adj x z), ← heq,
          Finset.sum_pair hcd]
      obtain ⟨Q, hQ⟩ : ∃ Q : Finset V, Q = B.filter (fun z => ¬ G.Adj x z) := ⟨_, rfl⟩
      rw [← hQ] at hsplit c2
      have mQ : ∀ z, z ∈ Q ↔ (z ∈ B ∧ ¬ G.Adj x z) := fun z => by rw [hQ, Finset.mem_filter]
      have hQ0 : ∀ z ∈ Q, ∀ m ≤ 2, pw G w m z = 0 := by
        intro z hz m hm
        obtain ⟨zB, zx⟩ := (mQ z).mp hz
        by_cases hm2 : m = 2
        · subst hm2; rw [hfr z zB, aE_nadj G (fun h => zx h.symm), mul_zero]
        · exact hB0 z zB m (by omega)
      have hQn : ∀ z ∈ Q, ∀ s, G.Adj z s → s = a0 ∨ s = b0 ∨ s ∈ Q := by
        intro z hz s hs
        obtain ⟨zB, zx⟩ := (mQ z).mp hz
        rcases hBn z zB s hs with e | e
        · exact absurd (by rw [← e]; exact hs.symm) zx
        · by_cases hxs : G.Adj x s
          · rcases hPonly s e hxs with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ((mQ s).mpr ⟨e, hxs⟩))
      have hQw : ∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → ¬ WEq G z z' := by
        intro z hz z' hz' hne hweq
        rcases h1 z z' hweq with e | ⟨e, -⟩ | ⟨e, -⟩
        · exact hne e
        · exact ((mQ z).mp hz).2 (by rw [e]; exact hcP.2)
        · exact ((mQ z).mp hz).2 (by rw [e]; exact hdP.2)
      have hpa0 : pw G w 2 a0 = 1 := by rw [hfr a0 hcP.1, hpx, aE_adj G hcP.2.symm]; norm_num
      have hpb0 : pw G w 2 b0 = 1 := by rw [hfr b0 hdP.1, hpx, aE_adj G hdP.2.symm]; norm_num
      have hfr3 : ∀ z ∈ Q, pw G w 3 z =
          pw G w 2 a0 * aE ℤ G z a0 + pw G w 2 b0 * aE ℤ G z b0 :=
        front2 G w 2 Q a0 b0 hcd hQ0 hQn
      have hf012 : ∀ z, aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1 ∨ aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0 ∨
          aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1 := by
        intro z
        rcases aE_01 G z a0 with h | h <;> rcases aE_01 G z b0 with h' | h' <;>
          rw [h, h'] <;> norm_num
      obtain ⟨tc1, tc2⟩ := tri_count Q (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1)
        (fun z _ => hf012 z)
      have da := degB a0
      have db := degB b0
      have ha0v : aE ℤ G a0 v = 0 := aE_nadj G (fun h => ((mB a0).mp hcP.1).2 (honly a0 h.symm))
      have hb0v : aE ℤ G b0 v = 0 := aE_nadj G (fun h => ((mB b0).mp hdP.1).2 (honly b0 h.symm))
      rw [hU a0 ((mB a0).mp hcP.1).1, hsplit a0, aE_self, ha0v, aE_adj G hcP.2.symm] at da
      rw [hU b0 ((mB b0).mp hdP.1).1, hsplit b0, aE_self, hb0v, aE_adj G hdP.2.symm,
        aE_symm G b0 a0] at db
      have sQ : ∑ z ∈ Q, (aE ℤ G z a0 + aE ℤ G z b0 - 1) =
          ∑ z ∈ Q, aE ℤ G a0 z + ∑ z ∈ Q, aE ℤ G b0 z - Q.card := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.sum_congr rfl (fun z _ => aE_symm G z a0),
          Finset.sum_congr rfl (fun z _ => aE_symm G z b0)]
      have hc : ∀ v1 v2 : ℤ, v1 ≠ v2 →
          1 < (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = v1)).card →
          1 < (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = v2)).card → False :=
        fun v1 v2 hne => cells2 G a0 b0 u w hX' 3 Q (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1)
          (fun z hz z' hz' m hm => by rw [hQ0 z hz m (by omega), hQ0 z' hz' m (by omega)])
          (fun z hz z' hz' => by
            show _ ↔ aE ℤ G z a0 + aE ℤ G z b0 - 1 = aE ℤ G z' a0 + aE ℤ G z' b0 - 1
            rw [hfr3 z hz, hfr3 z' hz', hpa0, hpb0]
            constructor <;> intro h <;> linarith) hQw v1 v2 hne
      have he01 := aE_01 G a0 b0
      push_cast at tc1 tc2 da db
      have h0big : 1 < (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1)).card := by
        rcases he01 with h | h <;> omega
      have hn1 : (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0)).card ≤ 1 := by
        by_contra h
        exact hc (-1) 0 (by norm_num) h0big (by omega)
      have hn2 : (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1)).card ≤ 1 := by
        by_contra h
        exact hc (-1) 1 (by norm_num) h0big (by omega)
      have hn1' : (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0)).card = 0 := by
        rcases he01 with h | h <;> omega
      have hn2' : (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1)).card = 1 := by
        rcases he01 with h | h <;> omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hn2'
      have hym : y ∈ Q ∧ aE ℤ G y a0 + aE ℤ G y b0 - 1 = 1 := by
        have : y ∈ Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1) := by rw [hy]; simp
        exact Finset.mem_filter.mp this
      have hval : ∀ s ∈ Q, aE ℤ G s a0 + aE ℤ G s b0 - 1 ≠ -1 → s = y := by
        intro s hs hne
        rcases hf012 s with h | h | h
        · exact absurd h hne
        · have : s ∈ Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0) :=
            Finset.mem_filter.mpr ⟨hs, h⟩
          rw [Finset.card_eq_zero.mp hn1'] at this
          simp at this
        · have : s ∈ Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1) :=
            Finset.mem_filter.mpr ⟨hs, h⟩
          rw [hy] at this
          simpa using this
      have dy := degB y
      have hyB := ((mQ y).mp hym.1).1
      rw [hU y ((mB y).mp hyB).1, hsplit y,
        aE_nadj G (fun h => ((mB y).mp hyB).2 (honly y h.symm)),
        aE_nadj G (fun h => ((mQ y).mp hym.1).2 h.symm)] at dy
      have hs2 := Finset.sum_filter_add_sum_filter_not Q
        (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1) (fun z => aE ℤ G y z)
      have hs3 : ∑ z ∈ Q.filter (fun z => ¬ (aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1)),
          aE ℤ G y z = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        rw [Finset.mem_filter] at hs
        rw [hval s hs.1 hs.2, aE_self]
      push_cast at dy
      refine tail1 G a0 b0 u w hX' 3 (Q.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1)) y
        ?_ ?_ ?_ ?_ ?_ ?_ (by linarith [hym.2]) (by omega)
      · intro h
        have := (Finset.mem_filter.mp h).2
        linarith [hym.2]
      · rw [hfr3 y hym.1, hpa0, hpb0]
        intro h; linarith [hym.2]
      · intro z hz m hm
        rw [Finset.mem_filter] at hz
        by_cases hm3 : m = 3
        · subst hm3; rw [hfr3 z hz.1, hpa0, hpb0]; linarith [hz.2]
        · exact hQ0 z hz.1 m (by omega)
      · intro z hz s hs
        rw [Finset.mem_filter] at hz
        have hz0 : aE ℤ G z a0 = 0 ∧ aE ℤ G z b0 = 0 := by
          have := hz.2
          rcases aE_01 G z a0 with h | h <;> rcases aE_01 G z b0 with h' | h' <;>
            constructor <;> omega
        rcases hQn z hz.1 s hs with e | e | e
        · exact absurd (by rw [← e]; exact hs) (nadj_of_aE G hz0.1)
        · exact absurd (by rw [← e]; exact hs) (nadj_of_aE G hz0.2)
        · by_cases hsv : aE ℤ G s a0 + aE ℤ G s b0 - 1 = -1
          · exact Or.inr (Finset.mem_filter.mpr ⟨e, hsv⟩)
          · exact Or.inl (hval s e hsv)
      · intro z hz z' hz' hne
        exact hQw z (Finset.mem_filter.mp hz).1 z' (Finset.mem_filter.mp hz').1 hne
      · intro z hz
        rw [hU z ((mB z).mp ((mQ z).mp (Finset.mem_filter.mp hz).1).1).1, hu]
  ·
    obtain ⟨hF1, hF2⟩ := hF
    have hQpos : 0 < (B.filter (fun z => ¬ G.Adj x z)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hQpos
    rw [Finset.mem_filter] at hy
    obtain ⟨y1, y2⟩ := (mB y).mp hy.1
    have hyv : ¬ G.Adj y v := fun h => y2 (honly y h.symm)
    have hyx : ¬ G.Adj y x := fun h => hy.2 h.symm
    have h3 := deg_le3 G y v x y1 y2 hxv.symm hyv hyx
    rw [hU y y1] at h3
    have hu3 : u + 3 = Fintype.card V := by omega
    have hfull : ∀ s ∈ B.filter (fun z => ¬ G.Adj x z), ∀ z ∈ B, G.Adj x z → G.Adj s z := by
      intro s hs z hz hxz
      rw [Finset.mem_filter] at hs
      obtain ⟨s1, s2⟩ := (mB s).mp hs.1
      obtain ⟨z1, z2⟩ := (mB z).mp hz
      refine adj_full G s {v, x} (by simp [s1, s2]) (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with e | e
        · rw [e]; exact fun h => s2 (honly s h.symm)
        · rw [e]; exact fun h => hs.2 h.symm) (by
        rw [hU s s1, Finset.card_pair hxv.symm]; omega) z
        (fun e => hs.2 (by rw [← e]; exact hxz)) (by simp [z1, z2])
    have hout : ∀ z, z ∉ ({v, x} : Finset V) ∪ B.filter (fun z => ¬ G.Adj x z) →
        z ≠ v ∧ z ≠ x ∧ G.Adj x z := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        not_or, not_and, not_not] at hz
      exact ⟨hz.1.1, hz.1.2, hz.2 ((mB z).mpr ⟨hz.1.1, hz.1.2⟩)⟩
    have h4 := equi_kill G a0 b0 h1 (({v, x} : Finset V) ∪ B.filter (fun z => ¬ G.Adj x z))
      (equi0 G _
        (fun z z' hz hz' => by rw [hU z (hout z hz).1, hU z' (hout z' hz').1])
        (fun s hs z z' hz hz' => by
          obtain ⟨z1, z2, z3⟩ := hout z hz
          obtain ⟨y1, y2, y3⟩ := hout z' hz'
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with (e | e) | e
          · rw [e, aE_nadj G (fun h => z2 (honly z h.symm)),
              aE_nadj G (fun h => y2 (honly z' h.symm))]
          · rw [e, aE_adj G z3.symm, aE_adj G y3.symm]
          · rw [aE_adj G (hfull s e z ((mB z).mpr ⟨z1, z2⟩) z3).symm,
              aE_adj G (hfull s e z' ((mB z').mpr ⟨y1, y2⟩) y3).symm]))
    have h5 := Finset.card_union_le ({v, x} : Finset V) (B.filter (fun z => ¬ G.Adj x z))
    have h6 : ({v, x} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
def CaseMS2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ), CaseHyp G a0 b0 u w →
    ∀ v : V, (∀ l, G.degree l = w ↔ l = v) → w = 2 → a0 ≠ b0 → WEq G a0 b0 →
    (∀ z, G.Adj v z ↔ z = a0 ∨ z = b0) →
    (∃ p q, ¬ WEq G p q ∧ ¬ G.Adj p v ∧ ¬ G.Adj q v ∧ p ≠ v ∧ q ≠ v) → False
theorem ms_core (hMS2 : CaseMS2) (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ)
    (hX : CaseHyp G a0 b0 u w) (v : V) (hWv : ∀ l, G.degree l = w ↔ l = v)
    (p q : V) (hpq : ¬ WEq G p q) (hpv : ¬ G.Adj p v) (hqv : ¬ G.Adj q v) (hpv' : p ≠ v)
    (hqv' : q ≠ v) : False := by
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, -, -⟩ := hX
  have hdv : G.degree v = w := (hWv v).mpr rfl
  have hU : ∀ z, z ≠ v → G.degree z = u := by
    intro z hz
    rcases h2 z with e | e
    · exact e
    · exact absurd ((hWv z).mp e) hz
  have pw0 : ∀ z, pw G w 0 z = if z = v then 1 else 0 := by
    intro z
    rw [pw_zero]
    by_cases hz : z = v
    · rw [if_pos hz, if_pos ((hWv z).mpr hz)]
    · rw [if_neg hz, if_neg (fun e => hz ((hWv z).mp e))]
  have pw1 : ∀ z, pw G w 1 z = aE ℤ G z v := by
    intro z
    have e : pw G w 1 z = ∑ s ∈ ({v} : Finset V), pw G w 0 s * aE ℤ G z s :=
      pw_front G w 0 {v} z (fun s _ => by
        by_cases hs : s = v
        · exact Or.inl (by simp [hs])
        · exact Or.inr (by rw [pw0, if_neg hs]))
    rw [e, Finset.sum_singleton, pw0, if_pos rfl, one_mul]
  have agree1 : ∀ z z', z ≠ v → z' ≠ v → aE ℤ G z v = aE ℤ G z' v →
      ∀ m ≤ 1, pw G w m z = pw G w m z' := by
    intro z z' c1 c2 he m hm
    interval_cases m
    · rw [pw0, pw0, if_neg c1, if_neg c2]
    · rw [pw1, pw1, he]
  have degsum : ((∑ z, G.degree z : ℕ) : ℤ) = u * Fintype.card V + w - u := by
    push_cast
    have ht : ∀ z : V, (G.degree z : ℤ) = u + ((w : ℤ) - u) * (if z = v then 1 else 0) := by
      intro z
      by_cases c1 : z = v
      · rw [if_pos c1, c1, hdv]; ring
      · rw [if_neg c1, hU z c1]; ring
    rw [Finset.sum_congr rfl (fun z _ => ht z)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hpq1 := agree1 p q hpv' hqv' (by rw [aE_nadj G hpv, aE_nadj G hqv])
  have hNf : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, WEq G x y := by
    intro x hx y hy
    by_contra hn
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    refine kill G a0 b0 u w hX' 1 p q x y hpq hn hpq1
      (agree1 x y hx.ne' hy.ne' (by rw [aE_adj G hx.symm, aE_adj G hy.symm])) ?_
    rw [pw1, pw1, aE_nadj G hpv, aE_adj G hx.symm]; norm_num
  obtain ⟨hN2, hN2'⟩ := finC_of G a0 b0 h1 _ hNf
  have hNc : (G.neighborFinset v).card = w := by rw [G.card_neighborFinset_eq_degree, hdv]
  rw [hNc] at hN2 hN2'
  have hw012 : w = 0 ∨ w = 1 ∨ w = 2 := by omega
  rcases hw012 with hw | hw | hw
  · have hno : ∀ z, ¬ G.Adj v z := by
      intro z hz
      have : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hz
      rw [Finset.card_eq_zero.mp (hNc.trans hw)] at this
      simp at this
    have h3 := equi_kill G a0 b0 h1 {v} (equi0 G {v}
      (fun z z' hz hz' => by
        simp only [Finset.mem_singleton] at hz hz'
        rw [hU z hz, hU z' hz'])
      (fun s hs z z' hz hz' => by
        simp only [Finset.mem_singleton] at hs
        rw [hs, aE_nadj G (fun h => hno z h.symm), aE_nadj G (fun h => hno z' h.symm)]))
    simp only [Finset.card_singleton] at h3
    omega
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hNc.trans hw)
    have hvx : G.Adj v x := by rw [← SimpleGraph.mem_neighborFinset, hx]; simp
    have honly : ∀ z, G.Adj v z → z = x := by
      intro z hz
      have : z ∈ G.neighborFinset v := (G.mem_neighborFinset v z).mpr hz
      rw [hx] at this
      simpa using this
    exact ms1_core G a0 b0 u w hX' v x hWv hw hvx honly p hpv hpv'
  · obtain ⟨ha, hb, hab, hwab⟩ := hN2' hw
    refine hMS2 V G a0 b0 u w hX' v hWv hw hab hwab ?_ ⟨p, q, hpq, hpv, hqv, hpv', hqv'⟩
    intro z
    have hsub : ({a0, b0} : Finset V) ⊆ G.neighborFinset v := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with e | e
      · rw [e]; exact ha
      · rw [e]; exact hb
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hNc, hw, Finset.card_pair hab])
    rw [← SimpleGraph.mem_neighborFinset, ← heq]
    simp
theorem caseM_of (hMS2 : CaseMS2) : CaseM := by
  intro V _ G a0 b0 u w hX ⟨p, q, hpq, hp, hq, hpW, hqW⟩
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, ⟨k, hk⟩, -⟩ := hX
  have hpk : p ≠ k := fun e => huw (by rw [← hp, e, hk])
  have hqk : q ≠ k := fun e => huw (by rw [← hq, e, hk])
  by_cases hone : ∀ l, G.degree l = w → l = k
  · exact ms_core hMS2 G a0 b0 u w hX' k (fun l => ⟨hone l, fun e => by rw [e, hk]⟩) p q hpq
      (hpW k hk) (hqW k hk) hpk hqk
  · push_neg at hone
    obtain ⟨k', hk', hne⟩ := hone
    have hwab : WEq G k k' := hWf k k' hk hk'
    have hWab : ∀ l, G.degree l = w ↔ l = k ∨ l = k' := by
      intro l
      constructor
      · intro hl
        have hla := hWf l k hl hk
        rcases h1 k k' hwab with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact absurd e.symm hne
        · rcases h1 l k hla with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
          · exact Or.inl e
          · exact Or.inl (e3.trans e1.symm)
          · exact Or.inr (e3.trans e2.symm)
        · rcases h1 l k hla with e | ⟨e3, e4⟩ | ⟨e3, e4⟩
          · exact Or.inl e
          · exact Or.inr (e3.trans e2.symm)
          · exact Or.inl (e3.trans e1.symm)
      · rintro (e | e)
        · rw [e]; exact hk
        · rw [e]; exact hk'
    exact mt_core G a0 b0 u w hX' k k' (fun e => hne e.symm) hWab p q hpq hp hq
      (by rw [aE_nadj G (hpW k hk), aE_nadj G (hpW k' hk')]; norm_num)
      (by rw [aE_nadj G (hqW k hk), aE_nadj G (hqW k' hk')]; norm_num)
theorem twoEnd_of_ms2 (hMS2 : CaseMS2) : TwoEnd := twoEnd_of (caseM_of hMS2) caseT1
lemma deg_le4 (G : SimpleGraph V) (z x y t : V) (h1 : z ≠ x) (h2 : z ≠ y) (h3 : z ≠ t)
    (h4 : x ≠ y) (h5 : x ≠ t) (h6 : y ≠ t) (n1 : ¬ G.Adj z x) (n2 : ¬ G.Adj z y)
    (n3 : ¬ G.Adj z t) : G.degree z + 4 ≤ Fintype.card V := by
  have h := deg_le_of_nonadj G z {z, x, y, t} (by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact G.irrefl
    · exact n1
    · exact n2
    · exact n3)
  have hc : ({z, x, y, t} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_eq_three.mpr ⟨x, y, t, h4, h5, h6, rfl⟩]
  rw [hc] at h
  exact h
set_option maxHeartbeats 3200000 in
theorem ms2_core (G : SimpleGraph V) (a0 b0 : V) (u w : ℕ) (hX : CaseHyp G a0 b0 u w)
    (v : V) (hWv : ∀ l, G.degree l = w ↔ l = v) (hw : w = 2) (hab : a0 ≠ b0)
    (hwab : WEq G a0 b0) (hN : ∀ z, G.Adj v z ↔ z = a0 ∨ z = b0) : False := by
  have hX' := hX
  obtain ⟨hV, h1, hC, huw, h2, hWf, -, -⟩ := hX
  have hdv : G.degree v = w := (hWv v).mpr rfl
  have hU : ∀ z, z ≠ v → G.degree z = u := by
    intro z hz
    rcases h2 z with e | e
    · exact e
    · exact absurd ((hWv z).mp e) hz
  have pw0 : ∀ z, pw G w 0 z = if z = v then 1 else 0 := by
    intro z
    rw [pw_zero]
    by_cases hz : z = v
    · rw [if_pos hz, if_pos ((hWv z).mpr hz)]
    · rw [if_neg hz, if_neg (fun e => hz ((hWv z).mp e))]
  have pw1 : ∀ z, pw G w 1 z = aE ℤ G z v := by
    intro z
    have e : pw G w 1 z = ∑ s ∈ ({v} : Finset V), pw G w 0 s * aE ℤ G z s :=
      pw_front G w 0 {v} z (fun s _ => by
        by_cases hs : s = v
        · exact Or.inl (by simp [hs])
        · exact Or.inr (by rw [pw0, if_neg hs]))
    rw [e, Finset.sum_singleton, pw0, if_pos rfl, one_mul]
  have agree1 : ∀ z z', z ≠ v → z' ≠ v → aE ℤ G z v = aE ℤ G z' v →
      ∀ m ≤ 1, pw G w m z = pw G w m z' := by
    intro z z' c1 c2 he m hm
    interval_cases m
    · rw [pw0, pw0, if_neg c1, if_neg c2]
    · rw [pw1, pw1, he]
  have degsum : ((∑ z, G.degree z : ℕ) : ℤ) = u * Fintype.card V + w - u := by
    push_cast
    have ht : ∀ z : V, (G.degree z : ℤ) = u + ((w : ℤ) - u) * (if z = v then 1 else 0) := by
      intro z
      by_cases c1 : z = v
      · rw [if_pos c1, c1, hdv]; ring
      · rw [if_neg c1, hU z c1]; ring
    rw [Finset.sum_congr rfl (fun z _ => ht z)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hva : G.Adj v a0 := (hN a0).mpr (Or.inl rfl)
  have hvb : G.Adj v b0 := (hN b0).mpr (Or.inr rfl)
  have hav : a0 ≠ v := hva.ne'
  have hbv : b0 ≠ v := hvb.ne'
  obtain ⟨B, mB, splitB, cardB⟩ : ∃ B : Finset V, (∀ z, z ∈ B ↔ (z ≠ v ∧ z ≠ a0 ∧ z ≠ b0)) ∧
      (∀ h : V → ℤ, ∑ j, h j = ∑ j ∈ B, h j + (h v + (h a0 + h b0))) ∧
      B.card + 3 = Fintype.card V :=
    ⟨({v, a0, b0} : Finset V)ᶜ, fun z => by simp, fun h => by
      rw [← Finset.sum_compl_add_sum ({v, a0, b0} : Finset V) h,
        Finset.sum_insert (by simp [hav.symm, hbv.symm]), Finset.sum_pair hab], by
      have hc3 : ({v, a0, b0} : Finset V).card = 3 :=
        Finset.card_eq_three.mpr ⟨v, a0, b0, hav.symm, hbv.symm, hab, rfl⟩
      have := Finset.card_le_univ ({v, a0, b0} : Finset V)
      rw [Finset.card_compl, hc3]
      rw [hc3] at this
      omega⟩
  have degB : ∀ t, (G.degree t : ℤ) =
      ∑ j ∈ B, aE ℤ G t j + (aE ℤ G t v + (aE ℤ G t a0 + aE ℤ G t b0)) := by
    intro t
    rw [← deg_sum, splitB]
  have cB : (B.card : ℤ) + 3 = Fintype.card V := by exact_mod_cast cardB
  have hnv : ∀ z ∈ B, ¬ G.Adj z v := fun z hz h => by
    rcases (hN z).mp h.symm with e | e
    · exact ((mB z).mp hz).2.1 e
    · exact ((mB z).mp hz).2.2 e
  have hB0 : ∀ z ∈ B, ∀ m ≤ 1, pw G w m z = 0 := by
    intro z hz m hm
    interval_cases m
    · rw [pw0, if_neg ((mB z).mp hz).1]
    · rw [pw1, aE_nadj G (hnv z hz)]
  have hBn : ∀ z ∈ B, ∀ s, G.Adj z s → s = a0 ∨ s = b0 ∨ s ∈ B := by
    intro z hz s hs
    by_cases e1 : s = a0
    · exact Or.inl e1
    · by_cases e2 : s = b0
      · exact Or.inr (Or.inl e2)
      · exact Or.inr (Or.inr ((mB s).mpr ⟨fun e => hnv z hz (by rw [← e]; exact hs), e1, e2⟩))
  have hBw : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → ¬ WEq G z z' := by
    intro z hz z' hz' hne hweq
    rcases h1 z z' hweq with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact hne e
    · exact ((mB z).mp hz).2.1 e
    · exact ((mB z).mp hz).2.2 e
  have hpa0 : pw G w 1 a0 = 1 := by rw [pw1, aE_adj G hva.symm]
  have hpb0 : pw G w 1 b0 = 1 := by rw [pw1, aE_adj G hvb.symm]
  have hfr : ∀ z ∈ B, pw G w 2 z = pw G w 1 a0 * aE ℤ G z a0 + pw G w 1 b0 * aE ℤ G z b0 :=
    front2 G w 1 B a0 b0 hab hB0 hBn
  have hf012 : ∀ z, aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1 ∨ aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0 ∨
      aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1 := by
    intro z
    rcases aE_01 G z a0 with h | h <;> rcases aE_01 G z b0 with h' | h' <;>
      rw [h, h'] <;> norm_num
  obtain ⟨tc1, tc2⟩ := tri_count B (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1)
    (fun z _ => hf012 z)
  have da := degB a0
  have db := degB b0
  rw [hU a0 hav, aE_self, aE_adj G hva.symm] at da
  rw [hU b0 hbv, aE_self, aE_adj G hvb.symm, aE_symm G b0 a0] at db
  have sB : ∑ z ∈ B, (aE ℤ G z a0 + aE ℤ G z b0 - 1) =
      ∑ z ∈ B, aE ℤ G a0 z + ∑ z ∈ B, aE ℤ G b0 z - B.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_congr rfl (fun z _ => aE_symm G z a0),
      Finset.sum_congr rfl (fun z _ => aE_symm G z b0)]
  have hc : ∀ v1 v2 : ℤ, v1 ≠ v2 →
      1 < (B.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = v1)).card →
      1 < (B.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = v2)).card → False :=
    fun v1 v2 hne => cells2 G a0 b0 u w hX' 2 B (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1)
      (fun z hz z' hz' m hm => by rw [hB0 z hz m (by omega), hB0 z' hz' m (by omega)])
      (fun z hz z' hz' => by
        show _ ↔ aE ℤ G z a0 + aE ℤ G z b0 - 1 = aE ℤ G z' a0 + aE ℤ G z' b0 - 1
        rw [hfr z hz, hfr z' hz', hpa0, hpb0]
        constructor <;> intro h <;> linarith) hBw v1 v2 hne
  have he01 := aE_01 G a0 b0
  obtain ⟨F0, hF0⟩ : ∃ F0 : Finset V,
      F0 = B.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1 : Finset V,
      F1 = B.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : Finset V,
      F2 = B.filter (fun z => aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1) := ⟨_, rfl⟩
  have mF0 : ∀ z, z ∈ F0 ↔ (z ∈ B ∧ aE ℤ G z a0 + aE ℤ G z b0 - 1 = -1) := fun z => by
    rw [hF0, Finset.mem_filter]
  have mF1 : ∀ z, z ∈ F1 ↔ (z ∈ B ∧ aE ℤ G z a0 + aE ℤ G z b0 - 1 = 0) := fun z => by
    rw [hF1, Finset.mem_filter]
  have mF2 : ∀ z, z ∈ F2 ↔ (z ∈ B ∧ aE ℤ G z a0 + aE ℤ G z b0 - 1 = 1) := fun z => by
    rw [hF2, Finset.mem_filter]
  simp only [← hF0, ← hF1, ← hF2] at tc1 tc2
  have split3 : ∀ h : V → ℤ, ∑ j ∈ B, h j = ∑ j ∈ F1, h j + ∑ j ∈ F2, h j + ∑ j ∈ F0, h j := by
    intro h
    rw [hF1, hF2, hF0, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hf012 j with e | e | e <;> rw [e] <;> norm_num
  have hz00 : ∀ z ∈ F0, aE ℤ G z a0 = 0 ∧ aE ℤ G z b0 = 0 := by
    intro z hz
    have := ((mF0 z).mp hz).2
    rcases aE_01 G z a0 with h | h <;> rcases aE_01 G z b0 with h' | h' <;>
      constructor <;> omega
  have hz22 : ∀ z ∈ F2, aE ℤ G z a0 = 1 ∧ aE ℤ G z b0 = 1 := by
    intro z hz
    have := ((mF2 z).mp hz).2
    rcases aE_01 G z a0 with h | h <;> rcases aE_01 G z b0 with h' | h' <;>
      constructor <;> omega
  have tri3 : ∀ z ∈ B, z ∈ F0 ∨ z ∈ F1 ∨ z ∈ F2 := by
    intro z hz
    rcases hf012 z with e | e | e
    · exact Or.inl ((mF0 z).mpr ⟨hz, e⟩)
    · exact Or.inr (Or.inl ((mF1 z).mpr ⟨hz, e⟩))
    · exact Or.inr (Or.inr ((mF2 z).mpr ⟨hz, e⟩))
  have hinB : ∀ z, z ∉ ({v, a0, b0} : Finset V) → z ∈ B := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact (mB z).mpr hz
  have h3c : ({v, a0, b0} : Finset V).card ≤ 3 := Finset.card_le_three
  push_cast at tc1 tc2 da db
  have hc10 := hc (-1) 0 (by norm_num)
  have hc12 := hc (-1) 1 (by norm_num)
  have hc02 := hc 0 1 (by norm_num)
  rw [← hF0, ← hF1] at hc10
  rw [← hF0, ← hF2] at hc12
  rw [← hF1, ← hF2] at hc02
  by_cases big0 : 1 < F0.card
  ·
    have hn1 : F1.card = 0 := by
      have : F1.card ≤ 1 := by
        by_contra h
        exact hc10 big0 (by omega)
      rcases he01 with h | h <;> omega
    have hn2 : F2.card ≤ 1 := by
      by_contra h
      exact hc12 big0 (by omega)
    rcases Nat.eq_zero_or_pos F2.card with hn2' | hn2'
    ·
      have hall : ∀ z ∈ B, z ∈ F0 := by
        intro z hz
        rcases tri3 z hz with h | h | h
        · exact h
        · rw [Finset.card_eq_zero.mp hn1] at h; simp at h
        · rw [Finset.card_eq_zero.mp hn2'] at h; simp at h
      have h3 := equi_kill G a0 b0 h1 {v, a0, b0} (equi0 G {v, a0, b0}
        (fun z z' hz hz' => by
          rw [hU z ((mB z).mp (hinB z hz)).1, hU z' ((mB z').mp (hinB z' hz')).1])
        (fun s hs z z' hz hz' => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with e | e | e
          · rw [e, aE_nadj G (hnv z (hinB z hz)), aE_nadj G (hnv z' (hinB z' hz'))]
          · rw [e, (hz00 z (hall z (hinB z hz))).1, (hz00 z' (hall z' (hinB z' hz'))).1]
          · rw [e, (hz00 z (hall z (hinB z hz))).2, (hz00 z' (hall z' (hinB z' hz'))).2]))
      omega
    ·
      have hn2'' : F2.card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hn2''
      have hyF : y ∈ F2 := by rw [hy]; simp
      have hym := (mF2 y).mp hyF
      have hu3 : u = 3 := by rcases he01 with h | h <;> omega
      have hval : ∀ s ∈ B, s ∉ F0 → s = y := by
        intro s hs hne
        rcases tri3 s hs with h | h | h
        · exact absurd h hne
        · rw [Finset.card_eq_zero.mp hn1] at h; simp at h
        · rw [hy] at h; simpa using h
      have dy := degB y
      rw [hU y ((mB y).mp hym.1).1, aE_nadj G (hnv y hym.1), (hz22 y hyF).1, (hz22 y hyF).2,
        split3, Finset.card_eq_zero.mp hn1, hy] at dy
      simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dy
      push_cast at dy
      refine tail1 G a0 b0 u w hX' 2 F0 y ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) (by omega)
      · intro h
        have := ((mF0 y).mp h).2
        linarith [hym.2]
      · rw [hfr y hym.1, hpa0, hpb0]
        intro h; linarith [hym.2]
      · intro z hz m hm
        have hzB := ((mF0 z).mp hz).1
        by_cases hm2 : m = 2
        · subst hm2
          rw [hfr z hzB, hpa0, hpb0, (hz00 z hz).1, (hz00 z hz).2]; norm_num
        · exact hB0 z hzB m (by omega)
      · intro z hz s hs
        have hzB := ((mF0 z).mp hz).1
        rcases hBn z hzB s hs with e | e | e
        · exact absurd (by rw [← e]; exact hs) (nadj_of_aE G (hz00 z hz).1)
        · exact absurd (by rw [← e]; exact hs) (nadj_of_aE G (hz00 z hz).2)
        · by_cases hsF : s ∈ F0
          · exact Or.inr hsF
          · exact Or.inl (hval s e hsF)
      · intro z hz z' hz' hne
        exact hBw z ((mF0 z).mp hz).1 z' ((mF0 z').mp hz').1 hne
      · intro z hz
        rw [hU z ((mB z).mp ((mF0 z).mp hz).1).1, hu3]
  · have hn0 : F0.card ≤ 1 := by omega
    by_cases big2 : 1 < F2.card
    ·
      have hn1 : F1.card = 0 := by
        have : F1.card ≤ 1 := by
          by_contra h
          exact hc02 (by omega) big2
        rcases he01 with h | h <;> omega
      rcases Nat.eq_zero_or_pos F0.card with hn0' | hn0'
      · have hall : ∀ z ∈ B, z ∈ F2 := by
          intro z hz
          rcases tri3 z hz with h | h | h
          · rw [Finset.card_eq_zero.mp hn0'] at h; simp at h
          · rw [Finset.card_eq_zero.mp hn1] at h; simp at h
          · exact h
        have h3 := equi_kill G a0 b0 h1 {v, a0, b0} (equi0 G {v, a0, b0}
          (fun z z' hz hz' => by
            rw [hU z ((mB z).mp (hinB z hz)).1, hU z' ((mB z').mp (hinB z' hz')).1])
          (fun s hs z z' hz hz' => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with e | e | e
            · rw [e, aE_nadj G (hnv z (hinB z hz)), aE_nadj G (hnv z' (hinB z' hz'))]
            · rw [e, (hz22 z (hall z (hinB z hz))).1, (hz22 z' (hall z' (hinB z' hz'))).1]
            · rw [e, (hz22 z (hall z (hinB z hz))).2, (hz22 z' (hall z' (hinB z' hz'))).2]))
        omega
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp hn0'
        have hyB := ((mF0 y).mp hy).1
        have h4 := deg_le4 G y v a0 b0 ((mB y).mp hyB).1 ((mB y).mp hyB).2.1
          ((mB y).mp hyB).2.2 hav.symm hbv.symm hab (hnv y hyB) (nadj_of_aE G (hz00 y hy).1)
          (nadj_of_aE G (hz00 y hy).2)
        rw [hU y ((mB y).mp hyB).1] at h4
        rcases he01 with h | h <;> omega
    ·
      have hn2 : F2.card ≤ 1 := by omega
      have hpw2a : pw G w 2 a0 = aE ℤ G a0 b0 := by
        have e : pw G w 2 a0 = ∑ s ∈ ({a0, b0} : Finset V), pw G w 1 s * aE ℤ G a0 s :=
          pw_front G w 1 {a0, b0} a0 (fun s _ => by
            by_cases hs : s = a0 ∨ s = b0
            · exact Or.inl (by simpa using hs)
            · right; rw [pw1]; exact aE_nadj G (fun h => hs ((hN s).mp h.symm)))
        rw [e, Finset.sum_pair hab, hpa0, hpb0, aE_self]; ring
      have hpw2b : pw G w 2 b0 = aE ℤ G a0 b0 := by
        have e : pw G w 2 b0 = ∑ s ∈ ({a0, b0} : Finset V), pw G w 1 s * aE ℤ G b0 s :=
          pw_front G w 1 {a0, b0} b0 (fun s _ => by
            by_cases hs : s = a0 ∨ s = b0
            · exact Or.inl (by simpa using hs)
            · right; rw [pw1]; exact aE_nadj G (fun h => hs ((hN s).mp h.symm)))
        rw [e, Finset.sum_pair hab, hpa0, hpb0, aE_self, aE_symm G b0 a0]; ring
      obtain ⟨g, hg⟩ : ∃ g : V → ℤ, ∀ z, g z =
          ∑ j ∈ B, aE ℤ G z j * (aE ℤ G j a0 + aE ℤ G j b0 - 1) := ⟨_, fun _ => rfl⟩
      have hpw3 : ∀ z ∈ F1, pw G w 3 z = g z + (u - 1 + aE ℤ G a0 b0) := by
        intro z hzF
        obtain ⟨hz, hz1⟩ := (mF1 z).mp hzF
        have e : pw G w 3 z = ∑ j, aE ℤ G z j * pw G w 2 j := rfl
        have e2 : ∑ j ∈ B, aE ℤ G z j * pw G w 2 j =
            ∑ j ∈ B, aE ℤ G z j * (aE ℤ G j a0 + aE ℤ G j b0 - 1) + ∑ j ∈ B, aE ℤ G z j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hfr j hj, hpa0, hpb0]; ring
        have dz := degB z
        rw [hU z ((mB z).mp hz).1, aE_nadj G (hnv z hz)] at dz
        rw [e, splitB, hpw2a, hpw2b, aE_nadj G (hnv z hz), e2, hg]
        linear_combination (aE ℤ G a0 b0 - 1) * hz1 - dz
      have hgval : ∀ z, g z = ∑ j ∈ F2, aE ℤ G z j - ∑ j ∈ F0, aE ℤ G z j := by
        intro z
        have e1 : ∑ j ∈ F1, aE ℤ G z j * (aE ℤ G j a0 + aE ℤ G j b0 - 1) = 0 :=
          Finset.sum_eq_zero (fun j hj => by rw [((mF1 j).mp hj).2, mul_zero])
        have e2 : ∑ j ∈ F2, aE ℤ G z j * (aE ℤ G j a0 + aE ℤ G j b0 - 1) =
            ∑ j ∈ F2, aE ℤ G z j :=
          Finset.sum_congr rfl (fun j hj => by rw [((mF2 j).mp hj).2, mul_one])
        have e3 : ∑ j ∈ F0, aE ℤ G z j * (aE ℤ G j a0 + aE ℤ G j b0 - 1) =
            - ∑ j ∈ F0, aE ℤ G z j := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun j hj => by rw [((mF0 j).mp hj).2]; ring)
        rw [hg, split3, e1, e2, e3]; ring
      have hgr : ∀ z ∈ F1, g z = -1 ∨ g z = 0 ∨ g z = 1 := by
        intro z _
        rw [hgval]
        rcases sum01 G z F2 hn2 with h | h <;> rcases sum01 G z F0 hn0 with h' | h' <;>
          rw [h, h'] <;> norm_num
      have hF1w : ∀ z ∈ F1, ∀ z' ∈ F1, z ≠ z' → ¬ WEq G z z' := fun z hz z' hz' hne =>
        hBw z ((mF1 z).mp hz).1 z' ((mF1 z').mp hz').1 hne
      have hcg : ∀ v1 v2 : ℤ, v1 ≠ v2 → 1 < (F1.filter (fun z => g z = v1)).card →
          1 < (F1.filter (fun z => g z = v2)).card → False :=
        fun v1 v2 hne => cells2 G a0 b0 u w hX' 3 F1 g
          (fun z hz z' hz' m hm => by
            obtain ⟨zB, z1⟩ := (mF1 z).mp hz
            obtain ⟨yB, y1⟩ := (mF1 z').mp hz'
            by_cases hm2 : m = 2
            · subst hm2
              rw [hfr z zB, hfr z' yB, hpa0, hpb0]; linarith
            · rw [hB0 z zB m (by omega), hB0 z' yB m (by omega)])
          (fun z hz z' hz' => by
            rw [hpw3 z hz, hpw3 z' hz']
            constructor <;> intro h <;> linarith) hF1w v1 v2 hne
      obtain ⟨tg1, tg2⟩ := tri_count F1 g hgr
      have hF0c : F0 = ∅ ∨ ∃ y0, F0 = {y0} := by
        rcases Nat.eq_zero_or_pos F0.card with h | h
        · exact Or.inl (Finset.card_eq_zero.mp h)
        · exact Or.inr (Finset.card_eq_one.mp (by omega))
      have hF2c : F2 = ∅ ∨ ∃ y2, F2 = {y2} := by
        rcases Nat.eq_zero_or_pos F2.card with h | h
        · exact Or.inl (Finset.card_eq_zero.mp h)
        · exact Or.inr (Finset.card_eq_one.mp (by omega))
      push_cast at tg1 tg2
      rcases hF0c with e0 | ⟨y0, e0⟩ <;> rcases hF2c with e2 | ⟨y2, e2⟩
      ·
        have hall : ∀ z ∈ B, z ∈ F1 := by
          intro z hz
          rcases tri3 z hz with h | h | h
          · rw [e0] at h; simp at h
          · exact h
          · rw [e2] at h; simp at h
        have h3 := equi_kill G a0 b0 h1 {v, a0, b0} (equitable_weq G a0 b0 hab hwab {v, a0, b0}
          (by simp) (by simp)
          (fun z z' hz hz' => by
            rw [hU z ((mB z).mp (hinB z hz)).1, hU z' ((mB z').mp (hinB z' hz')).1])
          (fun s hs hsa hsb z z' hz hz' => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            have hsv : s = v := by tauto
            rw [hsv, aE_nadj G (hnv z (hinB z hz)), aE_nadj G (hnv z' (hinB z' hz'))])
          (fun z z' hz hz' => by
            have := ((mF1 z).mp (hall z (hinB z hz))).2
            have := ((mF1 z').mp (hall z' (hinB z' hz'))).2
            linarith))
        omega
      ·
        have hy2F : y2 ∈ F2 := by rw [e2]; simp
        have hy2B := ((mF2 y2).mp hy2F).1
        have gx : ∀ z, g z = aE ℤ G z y2 := by intro z; rw [hgval, e0, e2]; simp
        have dy := degB y2
        rw [hU y2 ((mB y2).mp hy2B).1, aE_nadj G (hnv y2 hy2B), (hz22 y2 hy2F).1,
          (hz22 y2 hy2F).2, split3, e0, e2] at dy
        simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dy
        have sg : ∑ z ∈ F1, g z = u - 2 := by
          rw [Finset.sum_congr rfl (fun z _ => (gx z).trans (aE_symm G z y2))]
          linarith
        have cm : (F1.filter (fun z => g z = -1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ hz
          rw [gx] at hz
          rcases aE_01 G z y2 with h | h <;> omega
        rw [e0, e2] at tc1 tc2
        simp only [Finset.card_empty, Finset.card_singleton] at tc1 tc2
        push_cast at tc1 tc2
        refine hcg 1 0 (by norm_num) ?_ ?_ <;> rcases he01 with h | h <;> omega
      ·
        have hy0F : y0 ∈ F0 := by rw [e0]; simp
        have hy0B := ((mF0 y0).mp hy0F).1
        have gx : ∀ z, g z = - aE ℤ G z y0 := by intro z; rw [hgval, e0, e2]; simp
        have dy := degB y0
        rw [hU y0 ((mB y0).mp hy0B).1, aE_nadj G (hnv y0 hy0B), (hz00 y0 hy0F).1,
          (hz00 y0 hy0F).2, split3, e0, e2] at dy
        simp only [Finset.sum_empty, Finset.sum_singleton, aE_self] at dy
        have sg : ∑ z ∈ F1, g z = - u := by
          have e : ∀ z ∈ F1, g z = - aE ℤ G y0 z := fun z _ => by rw [gx, aE_symm]
          rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
          linarith
        have cp : (F1.filter (fun z => g z = 1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ hz
          rw [gx] at hz
          rcases aE_01 G z y0 with h | h <;> omega
        rw [e0, e2] at tc1 tc2
        simp only [Finset.card_empty, Finset.card_singleton] at tc1 tc2
        push_cast at tc1 tc2
        refine hcg (-1) 0 (by norm_num) ?_ ?_ <;> rcases he01 with h | h <;> omega
      ·
        have hy0F : y0 ∈ F0 := by rw [e0]; simp
        have hy0B := ((mF0 y0).mp hy0F).1
        have hy2F : y2 ∈ F2 := by rw [e2]; simp
        have hy2B := ((mF2 y2).mp hy2F).1
        have gx : ∀ z, g z = aE ℤ G z y2 - aE ℤ G z y0 := by
          intro z; rw [hgval, e0, e2]; simp
        have dy0 := degB y0
        rw [hU y0 ((mB y0).mp hy0B).1, aE_nadj G (hnv y0 hy0B), (hz00 y0 hy0F).1,
          (hz00 y0 hy0F).2, split3, e0, e2] at dy0
        simp only [Finset.sum_singleton, aE_self] at dy0
        have dy2 := degB y2
        rw [hU y2 ((mB y2).mp hy2B).1, aE_nadj G (hnv y2 hy2B), (hz22 y2 hy2F).1,
          (hz22 y2 hy2F).2, split3, e0, e2] at dy2
        simp only [Finset.sum_singleton, aE_self] at dy2
        have sg : ∑ z ∈ F1, g z = -2 := by
          have e : ∀ z ∈ F1, g z = aE ℤ G y2 z - aE ℤ G y0 z := fun z _ => by
            rw [gx, aE_symm G z y2, aE_symm G z y0]
          rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
          have := aE_symm G y0 y2
          linarith
        rw [e0, e2] at tc1 tc2
        simp only [Finset.card_singleton] at tc1 tc2
        push_cast at tc1 tc2
        have hm2 : 1 < (F1.filter (fun z => g z = -1)).card := by omega
        have hp1' : (F1.filter (fun z => g z = 1)).card ≤ 1 := by
          by_contra h
          exact hcg (-1) 1 (by norm_num) hm2 (by omega)
        have hz1 : (F1.filter (fun z => g z = 0)).card ≤ 1 := by
          by_contra h
          exact hcg (-1) 0 (by norm_num) hm2 (by omega)
        omega
theorem caseMS2 : CaseMS2 := by
  intro V _ G a0 b0 u w hX v hWv hw hab hwab hN _
  exact ms2_core G a0 b0 u w hX v hWv hw hab hwab hN
theorem twoEnd : TwoEnd := twoEnd_of_ms2 caseMS2
end Recon.Checked.L_found_one_twin_pair__pair_rigidity
namespace Recon.Checked.L_found_one_twin_pair__pair_rigidity
open Classical Polynomial
theorem rigidity1_adj (h2 : TwoEnd) {V : Type} [Fintype V] (G : SimpleGraph V) (a0 b0 : V)
    (hV : 12 ≤ Fintype.card V)
    (hx : ∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) :
    ¬ ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, aE Hyperreal G i j * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ := by
  have hcast : ∀ i j, ((aE ℝ G i j : ℝ) : Hyperreal) = aE Hyperreal G i j := fun i j => by
    unfold aE
    split_ifs <;> norm_num
  intro h
  refine rigidity1_of_two h2 V G a0 b0 hV hx (fun i j => aE ℝ G i j) (fun i => ?_) ?_
  · simp only [hcast]
    exact xs_isWalkVec G i
  · simpa only [hcast] using h
theorem rigidity1_use {V : Type} [Fintype V] (G : SimpleGraph V) (a0 b0 : V)
    (hV : 12 ≤ Fintype.card V)
    (hx : ∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) :
    ¬ ∃ α β γ : Hyperreal, ∀ i,
      ∑ j, aE Hyperreal G i j * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ :=
  rigidity1_adj twoEnd G a0 b0 hV hx
end Recon.Checked.L_found_one_twin_pair__pair_rigidity
namespace Recon.Checked.L_found_one_twin_pair__pair_rigidity
theorem final : Recon.Statements.S_found_one_twin_pair__pair_rigidity := by
  intro V _ G a b hV x hx hinj
  have e : x = xs G := walk_unique (G := G) (t := Hyperreal.omega) hx (xs_isWalkVec G) (natCast_lt_omega _)
  subst e
  exact rigidity1_use G a b hV hinj
end Recon.Checked.L_found_one_twin_pair__pair_rigidity
theorem Recon.Checked.L_found_one_twin_pair__pair_rigidity : Recon.Statements.S_found_one_twin_pair__pair_rigidity :=
  Recon.Checked.L_found_one_twin_pair__pair_rigidity.final
