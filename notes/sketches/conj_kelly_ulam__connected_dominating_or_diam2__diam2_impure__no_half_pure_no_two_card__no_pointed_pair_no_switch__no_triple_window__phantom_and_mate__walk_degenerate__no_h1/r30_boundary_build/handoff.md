# Round 30: boundary-card exclusion

**Status:** Complete local Lean draft of the assigned auxiliary proposition, not a gate submission or a checked increment. Stopped at the requested exclusion. No gate or ledger operations, shipping, additional hypotheses, or graph controls.

## Exact achieved type

`Recon.R30Astra2Review.boundaryCardExclusion : Recon.R30Astra2Review.BoundaryCardExclusion`. The definition is byte-identical to the review probe, including its original namespace and hypotheses. With the imports and opens of `source.lean.txt`:

```lean
def BoundaryCardExclusion : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
  (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n), x ≠ y →
  (targetRel (e x) (e y)).IsThreeCycle →
  σ x ∈ (targetRel (e x) (e y)).support → σ y ∈ (targetRel (e x) (e y)).support →
  let u := σ x
  let v := σ y
  let z := targetRel (e x) (e y) v
  let β := (extE (e x)).symm.trans σ
  ∀ w : Fin n,
    let f := fill e x w
    ¬ f.SameCycle w u → ¬ f.SameCycle w v → ¬ f.SameCycle w z →
    let τ := pullCol f u z
    ∀ j : Fin n, ¬ f.SameCycle w j →
      let k := (τ^[stride f w]) j
      ¬ (H.Adj (f w) k ↔ H.Adj (f w) j) →
      ∃ h c : Fin n, ((h = j ∧ c = k) ∨ (h = k ∧ c = j)) ∧ h ≠ u ∧ h ≠ v ∧
        let s := β.symm h
        let q := fill e x s
        s ≠ w ∧ s ≠ u ∧ s ≠ z ∧
        ∀ i ≤ lastPos f w, ∀ b : Fin n, ¬ f.SameCycle w b →
          ColumnLink f w u v z ((τ^[i]) (if b = u then z else b)) h →
          ¬ ((q (pos f w i) = f w ∧ q b = c) ∨
             (q (pos f w i) = c ∧ q b = f w))
```

## What the two maps impose

In the normalized source `A = lift (e x)`, put `f = fill e x w`, `t = f w`, and `B = H.Adj t`. A pivot-free hole cycle allows the pivot fold on every cycle row and the tie `B u ↔ B v`. The outside column update stays outside that cycle. If `B k ↔ B j` fails, `j,k` cannot both belong to `{u,v}`. The draft chooses one of them as `h` outside `{u,v}` and the other as `c`; `t` is on the cycle, so `t ≠ h`, and the differing bits give `c ≠ h`.

The actual other card is `s = β.symm h` with `q = fill e x s`. The new helper `fill_hole` gives `q s = h`. The identities `β w = t`, `β u = u`, `β z = v` give `s ≠ w,u,z` (not necessarily `s ≠ v`). For an eligible `i,b`, the fold at `pos f w i`, the row iteration through `f`, and the specified column link give `A.Adj (pos f w i) b ↔ B h`. A placement with unordered images `{t,c}` under `q` would make both source vertices survive deletion of `s`, since their images differ from `q s`. Applying the actual card at `s` to those survivors, using undirected symmetry for the reversed placement, would give `A.Adj (pos f w i) b ↔ B c`, a contradiction. No overlap agreement or marker preservation of either fill is assumed.

## Reproduction and dependencies

Set `STEP` to the long `no_h1` leaf directory containing this handoff. From the repository root:

```sh
(cd lean && lake env lean "Recon/Scratch/$STEP/r30_boundary_build.lean")
```

Exit 0, no Lean diagnostics, Lean 4.36.0 (3.876 seconds in the recorded run). `source.lean.txt` is an exact copy of the complete standalone Scratch source; SHA-256 `5a24c17eb9ca707ec020952fbae83e1273d06fb8dae5bc4a8adfe234791c9f59`. `compile.log` records compilation and the `lake env lean --stdin` diagnostic recipe (`OUT=notes/sketches/$STEP/r30_boundary_build`); `types.lean.txt` records the full printed type and all 19 axiom reports. The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

The only imports are Mathlib, the frozen statement module, and the checked `…__pointed_pair_symmetric` module for `extE`, `extE_a`, and `extE_adj` (unchanged from `2113de6` on main `a4a277a`; working HEAD `dafeb73`). The frozen reconstruction statement is not a premise or used as a declaration. The selected Astra2 normalization, fold, and row/link helpers are copied local draft dependencies from the independently reproduced source (SHA-256 `c7feac35e751c397b25754498a570a9ed28a849480ad7af6b6c7d45e0eb7aeff`); there are no Scratch imports. The new theorem consumes the boundary mismatch as a premise, so it does not depend on the local `runObstruction` theorem.

## Remaining mathematical gap

This exclusion restricts the images in a *different* actual card but does not force any forbidden placement. In particular `{q⁻¹ t,q⁻¹ c}` can lie wholly within one block or at columns without the required link; the original hole cycle can also meet a pivot, leaving no pivot-free witness from `runObstruction`. The unresolved forcing obligation is to derive a conflict or an explicit whole-graph repair from the full family despite these escape routes, with no agreement or marker preservation assumed. `Recon.R30Astra2.ThreeCycleBothHoles` remains an uninhabited-in-the-draft proposition definition; the existence of its short relative cycle remains unforced for the frozen target. There is no reconstruction claim.
