# B2 ring setting: is it inhabited? — r27d1 handoff

**Nothing here is checked.** Everything below is compiled locally in one Scratch draft. B2 remains
a local candidate bridge with no implication to the frozen step `s`. No gate, desk, ledger, git or
borg action was taken. No graph enumeration or sampling.

`s = conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`

## Question

Is `ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)` with `0 < e`, `0 < f`
inhabited?

## Answer: structured, and neither EMPTY nor INHABITED can be settled cheaply

**Every instance of the ring setting is a non-reconstructible graph on `n ≥ 3` vertices.** This
holds for every side condition `P` and every connector length (compiled locally):

```lean
theorem ring_not_iso (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ProductPatternRing.RingSettingFEmpty P
      (fun _ G τ Q _ _ _ _ => ¬ Nonempty (G ≃g twist G τ Q))
theorem ring_not_reconstructible (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ProductPatternRing.RingSettingFEmpty P
      (fun _ G _ _ _ _ _ _ => ¬ Recon.Reconstructible G)
theorem ring_empty_of_conjecture (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    Recon.ReconstructionConjecture →
      ProductPatternRing.RingSettingFEmpty P (fun _ _ _ _ _ _ _ _ => False)
```

Consequences for the question:

- **INHABITED** would be a counterexample to the Kelly–Ulam conjecture (`G` and `twist G τ Q`
  are identically card-aligned, hence `Recon.Hypomorphic`, and not isomorphic). An explicit
  instance cannot be exhibited short of that. By McKay's verification for n ≤ 13 (UNVERIFIED in
  this repo) any instance would have n ≥ 14. The reviewer's route "construct a single explicit
  instance, then attempt the negated twin of `TwinChordBalance`" is closed.
- **EMPTY** is implied by the conjecture, so it cannot be refuted, and it is not derived here.
  `ring_empty_of_conjecture` settles the vacuity question only. It is circular as a route to the
  conjecture and must not be used as one.
- So the setting is a pure reductio context. `TwinChordBalance`, `TwinMomentWindow`,
  `WindingMassBalance`, `LeadingSectorVanishing` and B2's window cannot be falsified by an
  instance; each is useful only as a step toward `False`.

Mechanism (`iso_fiber`, `iso_twist_cut`; integral H1 enters only through `h1_split`): walk counts
and degrees of the twist equal those of `G` (`walkRow_twist`), they are isomorphism invariants
(`walkRow_iso`), and by `h1_split` they separate distinct τ-orbits. So an isomorphism
`G ≃g twist G τ Q` preserves every orbit, hence is a partial swap, hence `Q` is a cut. This is the
integral-H1 version of the checked `S_found_matching_twist_iso_cut` (which assumes real H1). Card
alignment is not used for `iso_twist_cut`; it is used only to get `Hypomorphic`.

### The requested consequence of emptiness (compiled locally)

```lean
theorem window_of_empty :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False) → TwinMomentWindow
```

with `twin_chord_of_empty` and `leading_of_empty` (via `twin_iff_moment`, `leading_iff_moment`).
The cases e = 0 or f = 0 use `leading_window_nonempty`.

### Structure of every instance with p = q = 2, 0 < e, 0 < f (compiled locally)

`ring_structure` (L = e + f + 4; xt, xf, yt, yf the middle vertices of the A- and C-routes):

1. `¬ Recon.Reconstructible G`;
2. `2 * (e + f + 6) ≤ n` (`ring_order_bound`; holds for all connector lengths). This sharpens
   `twice_cycle_length_le` (2L ≤ n) by the two off-cycle middle vertices;
3. there are separating lengths `p, q ≥ 1` with `2 (p + 1) ≤ n` and `2 (q + 1) ≤ n`
   (Krylov bound `walk_krylov`: agreement of walk counts for all `k ≤ n/2 − 1` gives agreement
   for all `k`; Cayley–Hamilton on the quotient matrix `quotMat` on the lower sheet);
4. every pair of separating lengths has `n ≤ L + p + q` (r26d2 `ring_twin_budget`);
5. for every `k` with `2 (k + L) ≤ n` the twins of each pair have equal walk counts; by 2 this
   covers k = 1, 2, so `deg xt = deg xf` and `deg yt = deg yf`.

So the smallest separating lengths satisfy `n/2 − L + 1 ≤ p*, q* ≤ n/2 − 1` and
`p* + q* ≥ n − L`. The reviewer's tight case (twins of different degree, n = 2L) cannot occur:
n ≥ 2L + 4 and the degrees agree. No contradiction follows from these bounds.

### Second idea: Krylov closure of the twin moments (compiled locally)

- `even_moment_closure`, `twin_moment_closure`: for τ-even vectors the Cayley–Hamilton threshold
  is `n/2`: vanishing of `u ⬝ᵥ A^m w` for all `m` with `2 (m + 1) ≤ n` gives vanishing for all `m`.
  In the setting `n/2 − 1 ≥ e + f + 5`, so this hypothesis reaches at least three lengths past the
  top `e + f + 2` of the window, and it also needs every `m ≤ max e f + 2`. No compiled input
  gives vanishing outside the window (m = 0 would follow from the disjoint supports, not compiled;
  arf C4.10(a) for `m ≤ min e f + 2` is paper only).
- `closure_threshold_cost`: if the Krylov sequence of `twinDiff τ RC` closes at threshold `d`
  (which is what a dimension bound `≤ d` gives), then the C-twins are separated by a walk count of
  length `< d` and `n + 4 ≤ 2 (e + f + 4 + d)`. For `d = e + f + 3`: `n ≤ 4 (e + f) + 10`.
  **Determination:** the dimension bound `e + f + 3` is not a consequence of anything compiled; the
  only compiled bound is `n/2 ≥ e + f + 6`, and assuming the bound forces `n ≤ 4 (e + f) + 10`.

## Failed approaches

None (0 of the 2 allowed). Four one-line compiler repairs are listed in `compile.log`.
Not attempted: the Krylov bound with the true Krylov dimension `r` of the all-ones vector in place
of `n/2` (it would sharpen item 3 to `p*, q* ≤ r − 1`).

## ONE next blocker (Prop, `source.lean`, namespace `B2Ring`)

```lean
def RingTwinAgreement : Prop :=
  ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
    (fun n G _ _ RA _ e f => 0 < e → 0 < f →
      ∀ xt xf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
        ∀ k : ℕ, 2 * (k + 1) ≤ n → walkRow G k xt = walkRow G k xf)
```

- `agreement_iff_empty` (compiled locally): `RingTwinAgreement` is equivalent to emptiness of the
  positive-connector setting. `window_of_agreement : RingTwinAgreement → TwinMomentWindow`.
- It is one-sided (the A-pair only) and has no existential. `ring_structure` item 5 already gives
  it for `2 (k + (e + f + 4)) ≤ n`. The missing lengths are the `e + f + 3` values
  `n/2 − (e + f + 4) < k ≤ n/2 − 1`, i.e. the two-tip test beyond the Kelly vertex budget
  `e + f + 4 + p + q < n` of `opened_weight_zero`.
- Honest status: it is a Prop, plausibility unknown, and by `ring_not_reconstructible` it is as
  strong as the conjecture for ring-type twists. The hypotheses are symmetric under exchanging the
  two A-routes; the only asymmetric input is integral H1.

## Reproduction

- Draft: `lean/Recon/Scratch/<s>/b2_ring_r27d1.lean` (2915 lines), archived byte-identical as
  `source.lean`. Lines 1–2292 are the r26d2 `source.lean` lines 1–2292 verbatim (its trailing
  axiom reports dropped); everything after is new, in `namespace B2Ring`.
- `cd lean && lake env lean Recon/Scratch/<s>/b2_ring_r27d1.lean`: exit 0, 0 errors, 22 axiom
  reports, all `[propext, Classical.choice, Quot.sound]`. Whole proofs compile; the only
  statement-only item is the Prop `RingTwinAgreement`.
- Imports: `Mathlib`, `Recon.Checked.L_kelly_hom_count`,
  `Recon.Checked.L_found_matching_twist_normal_form`. No Scratch imports, no sorry/admit/axiom.
- `cycle_plus_two` adapts the injection of `twice_cycle_length_le`
  (`deep/b2_window_r25d2/source.lean:467`, compiled locally there), with attribution in the source.
- `compile.log`: command, exit code, all axiom reports, full compiler output.

SHA-256:

```
c197b2d25dd9f27f863322eacb2dc4f44f3a41d866e0b2dfd1bfbfef77f256a0  source.lean
```
