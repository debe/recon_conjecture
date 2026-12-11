# B2 strict-overlength cancellation — r25d3

**`LongSectorCancellation` and B2 remain open.** Two classes of weights in the long sectors now cancel independently of theta balance. The remaining weight couples two walk differences at the **same** intermediate vertex. I could not cancel its signed sum. No counterexample or implication to the frozen step.

## What compiles locally

Write `K = twist G τ Q`, `E_k = evenE G τ k`, and `w_k(x) = ∑ᵧ (A_G^k)[x,y]`. All vertices and sums are on the original `Fin n`. Set

```
Dᵢⱼ(x,y) = oddE K τ i x y * oddE K τ j x y − oddE G τ i x y * oddE G τ j x y.
h(i,j;r) = ∑ₓᵧ Eᵣ(x,y) Dᵢⱼ(x,y).
```

- **One endpoint.** `aligned_imbalance_rows`: for **each** `x` and all `i,j`, `∑ᵧ Dᵢⱼ(x,y) = 0`. Symmetry gives the column version. Thus any free weight `u(x)+v(y)` contributes zero, with arbitrary functions and no size bound. The odd-row Gram is the diagonal odd entry at length `i+j`. Pointwise closed-walk equality follows from the actual aligned cards (`card_tr`, `good`, `hagos_induction`); the equal even entries then give equal diagonal odd entries. `aligned_imbalance_same_orbit` also gives `Dᵢⱼ(x,y)=0` for `y=x` or `y=τ x`. This concerns **endpoints**, not steps inside the walks.
- **Two independent tips.** `opened_weight_zero`: for positive `i,j,p,q` with `i+j+p+q < n`, `∑ₓᵧ wₚ(x) w_q(y) Dᵢⱼ(x,y) = 0`. The new source is two paths of lengths `i,j` between `x,y`, with a length-`p` pendant path at `x` and a length-`q` pendant path at `y`. It has `i+j+p+q` vertices. Its tips are distinct **source labels**; their images are free and need not be distinct. `openEquiv` counts all four chains, checked `kelly_hom_count` gives the equality of counts, and sheet averaging isolates the two-odd part because both pendant row sums are even. This is a different test, not the three-arm balance.
- **What is left.** Define `dₚ(x,y;z) = Eₚ(x,z) − Eₚ(y,z) − (wₚ(x)−wₚ(y))/n`. For a free arm of length `p+q`, `covWeight` is the unnormalized sum `∑𝓏 dₚ(x,y;z) d_q(x,y;z)`. The two independent cancellations above and the even-row Gram identity give `sector_covariance`:

  ```
  covSector(i,j;p,q) := ∑ₓᵧ Dᵢⱼ(x,y) ∑𝓏 dₚ(x,y;z) d_q(x,y;z) = −2 h(i,j;p+q).
  ```

  In particular the vanished cross products include `wₚ(x)w_q(y)` **and** `w_q(x)wₚ(y)`. `ring_strict_covariance` takes the split `1, r−1` on each overlength sector. Its open test has `a+b+m ≤ 2(a+b)−2 < n` vertices by one winding cycle. All strict indicators, ties, connector length zero, repeated edges, possible longer cycles and within-orbit steps are unchanged. No argument asserts either original sector is individually zero.

## One missing obligation

`B2Window.StrictCovarianceCancellation` is a **Prop definition only**:

```lean
ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
  (fun _ G τ Q _ _ e f => ∀ m : ℕ, min e f + 2 < m → m ≤ e+f+2 →
    B2Window.longerCov G (B2Window.twist G τ Q) τ (e+2) (f+2) m = 0)
```

For `a=e+2`, `b=f+2`, `longerCov` is `[b<m] covSector(a,m;1,b−1) + [a<m] covSector(b,m;1,a−1)`. It equals `−2` times the requested strict sum. This is the residual in the **original** target proof, not another assumed input to the local results. Opening the arm pays for independent tips; it does not identify their joint centered contribution at a common tip. Integral H1, non-cut, parity minimality and exhaustiveness are still hypotheses, not used to fill that gap. Even its vanishing would still leave shortest-sector/sign extraction before `ProductPatternRing.RingJointMoments (fun e f => e+f+2)`.

## Artifacts and verdicts

Set `s=conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`. Files below are under `lean/Recon/Scratch/$s/`. Compile each with `cd lean && lake env lean Recon/Scratch/$s/<file>`.

| File | Verdict |
|---|---|
| `b2_cancel_r25d3_direct.lean` | Direct diagnostic, exit **1**. Alignment supplies a card iso `ix` at `u`, not the needed `(ix mate).val = τ u` for that iso. Not a claim that such preservation is impossible or would suffice alone. |
| `b2_cancel_r25d3.lean` | **Exit 0**, no errors/warnings. [Byte-identical archive](source.lean), SHA-256 `04c5362afd395a82d127fb5d0aaaa8a86c05006f90913306516356bbf554c80f`. Final 16 axiom reports, including `opened_weight_zero`, `aligned_imbalance_rows`, `sector_covariance`, `ring_strict_covariance`, all list `[propext, Classical.choice, Quot.sound]`. |
| `b2_cancel_r25d3_residual.lean` | Direct application of the new identity to `example : LongSectorCancellation`, exit **1**. Single remaining goal: `⊢ longerCov G (twist G τ Q) τ (E.length + 2) (F.length + 2) m = 0`, under all original binders. |

[Compiler commands, outputs and exit statuses](compile.log), including intermediate editing errors and final clean run. The text of `RingSettingFEmpty`, `twinDiff`, `RingJointMoments`, `sector`, `LongSectorCancellation` and the `B2` alias matches r25d2. Direct imports: `Mathlib`, `Recon.Checked.L_kelly_hom_count`, `Recon.Checked.L_found_matching_twist_normal_form` (imports the checked `…walk_degree_corank_one` Hagos helpers). The matching-twist real H1 theorem is **not** invoked. The source identifies the copied local r25d2 blocks; no Scratch import, theta-balance premise, notebook sign rule, or integral-to-real H1 assumption. Stopped at this formal handoff; no graph search, gate call or submission.
