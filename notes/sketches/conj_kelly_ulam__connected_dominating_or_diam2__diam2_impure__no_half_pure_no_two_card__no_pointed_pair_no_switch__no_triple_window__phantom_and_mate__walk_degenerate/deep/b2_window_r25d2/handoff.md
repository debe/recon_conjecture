# B2 window: the overlength term in the theta identity (r25d2)

**B2 remains open.** `B2Window.ring_corrected_theta` is a complete **local** proof of a correction identity, not of joint-moment vanishing. It applies to every positive `m ≤ e + f + 2` in the assigned ring setting. It makes no assumption that a long-cycle contribution or an inner-edge contribution vanishes.

## Exact target and artifact

The target is `ProductPatternRing.RingJointMoments (fun e f => e + f + 2)` (`B2Window.B2`, statement only). Expanded by one definition:

```lean
ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
  (fun _ G τ _ RA RC e f => ∀ m ≤ e + f + 2,
    ProductPatternRing.twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ m).mulVec
      (ProductPatternRing.twinDiff τ RC) = 0)
```

[Archived source](source.lean), lines 17–69: verbatim `RingSettingFEmpty`, `twinDiff`, `RingJointMoments` from `deep_product_pattern_ring_r25d_1.lean`. In particular the left side in this target is on the **original vertices**, and integral H1, identity card alignment, non-cut, four shortest winding cycles and their exhaustiveness are unchanged. No theorem about `B2` or about its `m = 0` instance is claimed here.

## What the compiled identity says

Put `a=e+2`, `b=f+2`, `ℓ=a+b`, `K=twist G τ Q`. For original vertices `x,y`, `E_r(Y)` and `D_r(Y)` are half the sum and half the difference of the entries `(A_Y^r)[x,y]` and `(A_Y^r)[x,τ y]`, respectively. Define

```
h(i,j;r) = Σ_{x,y} E_r(G) (D_i(K) D_j(K) − D_i(G) D_j(G)).
```

`thetaEquiv` splits a homomorphism of an explicit simple theta graph into two endpoints and three independently chosen chains. `thetaValue_eq_card` identifies its hom count with the product-of-walk-entries sum. Sheet averaging and `evenE_twist` give `theta_difference` for all lengths. For positive lengths the proper-size Kelly theorem gives `theta_balance`: **the sum of the three sectors** is zero. `twice_cycle_length_le` injects the winding cycle's positions and their opposite sheets into `Fin n`; hence `2ℓ ≤ n` and the test's `ℓ+m−1` vertices fit without any extra budget hypothesis.

`parityPath` sums signed branches of specified Q-parity, toggling on **every traversal** of a mask edge. `mixed G τ Q t i j r` pairs one even and one odd signed branch in both orders, weighted by `E_r(G)`; **`i,j` count internal vertices, `r` counts edges**. Each same-orbit step on a signed branch has marker `t`. At `t=0` those steps are excluded, at `t=1` they are all included. Even at `t=0` this is a walk sum, not a census of simple cycles. `sector_eq_mixed` gives `h(i+1,j+1;r) = −2 mixed(1,i,j,r)`.

Writing `M(i,j;r) = mixed G τ Q 1 (i−1) (j−1) r` for positive signed lengths, `ring_corrected_theta` (line 495) is exactly

```
h(a,b;m) + [m ≤ b] h(a,m;b) + [m ≤ a] h(b,m;a)
       = 2 ([b < m] M(a,m;b) + [a < m] M(b,m;a)).
```

The left side retains short **and tied** sectors. On the right, `a+m>ℓ` iff `m>b`, and `b+m>ℓ` iff `m>a`. These terms include longer Q-odd cycles, walks with repeated edges and inner steps; there is no truncation by Q-girth. The integrality hypothesis on H1 and uniqueness of the four shortest cycles are not needed for this identity; they are still hypotheses of the ring theorem. Nothing here identifies its left side with a multiple of the twin moment. That shortest-cycle/sign identification, including the paper C4.10(a) range, is not a compiled dependency.

## One next blocker (statement only)

`B2Window.LongSectorCancellation`, exactly:

```lean
ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
  (fun _ G τ Q _ _ e f => ∀ m : ℕ, min e f + 2 < m → m ≤ e + f + 2 →
    let a := e + 2
    let b := f + 2
    let h := B2Window.sector G (B2Window.twist G τ Q) τ
    (if a + b < a + m then h a m b else 0) +
      (if a + b < b + m then h b m a else 0) = 0)
```

This asks only for the **sum** of the overlength signed sectors to vanish, not each one. The complete balance constrains it to be the negative of the other sectors; it does not force it separately to zero. I have neither its cancellation nor a counterexample under the ring hypotheses. This is the long-window obstruction for the theta approach, not a defect in the B2 statement. Even its cancellation would still require shortest-sector extraction to feed `diag_window`/`walk_depth_sum`. No implication to the frozen step is claimed.

## Reproduction and stopping reason

- Main draft: `lean/Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate/b2_window_r25d2.lean`. The archive has identical SHA-256 `71f26561b3378e984ae4047ae9d663e86841066ff969003121415e9680893145`.
- Direct imports: `Mathlib`, `Recon.Checked.L_kelly_hom_count` (includes `Recon.Basic`). Uses `Recon.Checked.L_kelly_hom_count`, `Walk.IsCycle.getVert_injOn'`, `Walk.adj_getVert_succ`, `Nat.card_congr`, `Nat.card_sigma`, `adjMatrix_mul_apply`, `Equiv.sum_comp`. The twist column-swap bookkeeping is adapted from `L_found_matching_twist_iso_cut.orbit_of_twist`; its real H1 is **not** invoked. No Scratch imports, GRH dependency, general Lemma X, product signs or spectral bridge.
- From the repository root: `cd lean && lake env lean Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate/b2_window_r25d2.lean`. [Exact compiler log](compile.log), final block: exit **0**, no errors/warnings; 19 named lemmas/theorems and 3 equivalences report only subsets of `[propext, Classical.choice, Quot.sound]`. `ThetaBalance` has witness `theta_balance`; `B2` and `LongSectorCancellation` have none in this artifact.
- Stopped at the first formal handoff with the full corrected ring identity and the precise missing cancellation. No gate run, desk change, submission, graph search or checked increment.
