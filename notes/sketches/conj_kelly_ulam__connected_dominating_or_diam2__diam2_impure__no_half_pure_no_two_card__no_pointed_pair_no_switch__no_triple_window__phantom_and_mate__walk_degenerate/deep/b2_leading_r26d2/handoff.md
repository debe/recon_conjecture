# B2 leading sector — r26d2 handoff (continuation of r26d1)

**Status: `WindingMassBalance` is still open.** It is now reduced, in both directions and
compiled locally, to one four-term identity (`TwinChordBalance`), which is literally the
window part of `B2` in twin-moment form. Nothing here is checked; B2 remains a local
candidate bridge with no implication to the frozen step `s`. No gate, desk, git or borg
action was taken; no graph enumeration or sampling.

`s = conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`

## Target (unchanged, `source.lean:860`)

```lean
def WindingMassBalance : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun _ G τ Q _ _ e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
       sideMass G τ Q e f m true = sideMass G τ Q e f m false)
```

All definitions and hypotheses of r26d1 are kept verbatim (lines 1–906 of `source.lean` are the
r26d1 source, minus its trailing axiom reports). Lines 908–1097 are copied verbatim from
`b2_cancel_r25d3.lean:316–504` (`opened_weight_zero` and its chain helpers). Everything after
line 1099 is new.

## What compiled locally (namespace `B2Leading`; every report is `[propext, Classical.choice, Quot.sound]`)

Equivalences between open candidates (none of the four is a theorem):

- `mass_iff_twin : WindingMassBalance ↔ TwinChordBalance`
- `leading_iff_twin : B2Window.LeadingSectorVanishing ↔ TwinChordBalance`
- `twin_iff_moment : TwinChordBalance ↔ TwinMomentWindow`, and `leading_iff_moment`
- `window_of_B2 : ProductPatternRing.RingJointMoments (fun e f => e + f + 2) → TwinMomentWindow`
  (the window statement is a literal restriction of `B2`).

So the leading-sector line is a restatement of the window part of B2, not a reduction of it.

Sign patterns (the degenerate cases asked for):

- `four_signs`: the rooted unweighted balance at three roots (the middle vertices of `A true`,
  `C true` and `A false`) forces `sign (W s t) = ± (-1)^(s xor t)`.
- `ring_sign_census`: in the ring setting with p = q = 2 and any connector lengths, the pool
  has exactly 4 edge sets, 2 of each sign. All four on one side, or a split by `s` only or by
  `t` only, cannot occur. No flaw in the target arises from a sign pattern.

Exact extraction:

- `winding_data`: middle vertices `pA s`, `pC t : Low τ`; `W (!s) t` and `W s (!t)` are the
  relabelings of `W s t` by the transpositions of the middle vertices.
- `slot_relabel`, `mass_relabel`, `alt_mass_gen`: for an arbitrary weight on ordered pairs of
  lower-sheet vertices, the alternating mass over the four windings only sees placements whose
  two cut points are the two middle vertices (both orders). `twin_slot` gives one such placement.
- `ring_extract`: for positive connector lengths and **every** `m` (not only the window) there
  is `c ≠ 0` with `sideMass⁺ − sideMass⁻ = c · Δ_m` and
  `sector G (twist G τ Q) τ (e+2) (f+2) m = −2 c · Δ_m`, where
  `Δ_m = evenE m xt yt + evenE m xf yf − evenE m xt yf − evenE m xf yt`.
- `twin_moment_eq`: `twinDiff τ RA ⬝ᵥ (A^m).mulVec (twinDiff τ RC) = 4 · Δ_m`.

Aligned-card / τ-symmetry question. `evenE` is τ-invariant in each argument and equal for `G`
and the twist (`even_left`, `even_right`, `evenE_twist`), so neither τ nor the card alignment
relates `evenE` at different vertex pairs (analysis, not a compiled impossibility). What the
aligned cards do give is the product-weight version:

- `weight_slice`, `four_extract_gen`, `product_dichotomy`, `ring_walk_twin`: for `0 < e`, `0 < f`
  and `p, q ≥ 1` with `e + f + 4 + p + q < n`,
  `(walkRow G p xt − walkRow G p xf) * (walkRow G q yt − walkRow G q yf) = 0`.
- `h1_split`, `ring_h1_split`: integral H1 applied to the integer twin indicator (no real H1
  bridge) separates each twin pair by some walk count or by the degree.
- `ring_twin_budget`: separating lengths `p, q ≥ 1` exist for both pairs, and every such pair
  satisfies `n ≤ e + f + 4 + p + q`.
- `RingSeparationBudget` (**Prop only**, plausibility unknown), `ring_empty_of_budget`,
  `window_of_budget : RingSeparationBudget → TwinMomentWindow`: a sufficient route under which
  the ring setting with p = q = 2 and positive connectors has no instance.

## What failed

No formal approach was abandoned (0 of the 2 allowed). The weighted balance itself was not
attempted beyond the reduction: no compiled input relates the joint weight `evenE m` at the
four middle-vertex pairs. `failed_residual.lean` (exit 1, one error) shows the exact open goal,
with `ring_twin_budget` and `ring_extract` in context:

```
⊢ B2Window.evenE G τ m xt yt + B2Window.evenE G τ m xf yf =
    B2Window.evenE G τ m xt yf + B2Window.evenE G τ m xf yt
```

under all ring binders, `ha' : E.length + 2 < m`, `hb' : F.length + 2 < m`,
`hm : m ≤ E.length + F.length + 2`, and `e1 … e4` naming `xt xf yt yf` as the middle vertices.

## ONE next blocker (Prop definition, `source.lean:1757`; equivalent to the target)

```lean
def TwinChordBalance : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun n G τ _ RA RC e f => ∀ m : ℕ, e + 2 < m → f + 2 < m → m ≤ e + f + 2 →
      ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        (RC true)[1]? = some yt → (RC false)[1]? = some yf →
        evenE G τ m xt yt + evenE G τ m xf yf = evenE G τ m xt yf + evenE G τ m xf yt)
```

Intended consumer: `leading_iff_twin` / `leading_iff_moment`, then the window of B2. It needs an
input this line has not used: no compiled step uses the non-cut hypothesis (`∀ S, Q ≠ cut S`),
and integral H1 enters only through `h1_split`.

## Reproduction

- Draft: `lean/Recon/Scratch/<s>/b2_leading_r26d2.lean` (2344 lines), archived byte-identical as
  `source.lean`. `cd lean && lake env lean Recon/Scratch/<s>/b2_leading_r26d2.lean` gives exit 0,
  0 errors, 12 unused-simp-argument warnings, 51 axiom reports, all standard.
- Probe: `lean/Recon/Scratch/<s>/b2_leading_r26d2_residual.lean`, archived as
  `failed_residual.lean`: exit 1, single error (the open goal above).
- Imports: `Mathlib`, `Recon.Checked.L_kelly_hom_count`,
  `Recon.Checked.L_found_matching_twist_normal_form`. No Scratch imports, no sorry/admit/axiom.
- `compile.log`: commands, exit codes, full output, intermediate fixes.

SHA-256:

```
1e25bdb10bdd057eeff733bfc947489cec98218735008b5758c19e5994126e19  source.lean
e5f2d0440098ff50ec14bfa6545ea1b54077c2f945710a7849d4a0dad1738789  failed_residual.lean
```
