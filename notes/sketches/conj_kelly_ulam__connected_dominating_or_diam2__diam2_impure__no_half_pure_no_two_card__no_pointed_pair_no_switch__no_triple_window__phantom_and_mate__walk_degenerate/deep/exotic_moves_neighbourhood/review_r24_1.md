# Red-team review r24_1: `deep_exotic_moves_neighbourhood_r24_1.lean`

Reviewer: red team (holder carrier-deep, lease renewed at start). Draft not edited
(sha256 checked before and after). Nothing below is checked; no ledger state changed.

## Verdict

**No concrete flaw found.** The assigned obligation (Line B) has a complete proof that compiles,
and its type is definitionally the assigned statement. This is a local development artifact. It is
not a ledger result: Line B is not a step, and no kernel-checked path connects it to the frozen
`walk_degenerate` statement.

## Reproduction

- `cd lean && lake env lean Recon/Scratch/<step>/deep_exotic_moves_neighbourhood_r24_1.lean`
  gives exit 0 and no errors or warnings. All 11 `#print axioms` list only
  `propext`/`Classical.choice`/`Quot.sound`, and two of them list fewer. There is no `sorry`.
- Imports: `Mathlib` and `Recon.Basic` only. No `Recon.Checked.*` or Scratch import, so nothing
  circular.
- Independent fidelity wrapper (reviewer scratchpad, not in repo): I concatenated the draft with
  `namespace CarrierTargets` from `carrier_targets.lean`. I also added my own transcription
  `Assigned` of the task's statement, typed from the task text and not copied from the draft.
  Compiled with exit 0:
  - `example : Assigned := exotic_moves_neighbourhood`
  - `example : CarrierTargets.ExoticMovesNeighbourhood := exotic_moves_neighbourhood`
  - `example : CarrierTargets.CarrierDichotomy := carrier_dichotomy`
  - `example : Assigned = CarrierTargets.ExoticMovesNeighbourhood := rfl`

## Inference check (Line B)

1. `extIso` extends `w` to `G` by fixing `x`. This is valid because `hN` gives preservation of
   `N(x)`. The case split in `map_rel_iff'` covers all four cases.
2. `hcomm`: the extension commutes with τ. At `x` this uses `τ x = x`. Off `x` it uses the
   commutation hypothesis with `u := τ v`.
3. CO applied to this automorphism makes `w` orbitwise on the card.
4. `orbitwise` (verbatim from checked `L_found_orbitwise_involution_rigidity`, where it is
   `private`) proves this: Fix τ ⊆ Fix w, and equal `ncard` on a finite type gives equal sets, so
   `w = t` pointwise. This step needs `Finite ({x}ᶜ)`, which holds automatically.
5. Unused hypotheses: `Involutive τ`, `τ ∈ Aut G` and `Involutive w`. The handoff discloses this.
   It is harmless: the theorem is stronger than the target.

Non-vacuity, one hand control and no search: take the path a–x–a′ with τ = (a a′). The
τ-commuting automorphisms are {id, τ}, so CO holds. With w = swap on the card, every hypothesis
holds and the conclusion is non-trivial. With w = id, the count hypothesis fails as it should
(2 ≠ 0).

## Other items (spot-checked)

- `carrier_trichotomy` / `dihedral_core` give `w = ρ^{r/2}τ`. The conjugacy cases are correct.
  The transported fixed count uses `fixed_count`, also verbatim from the checked file. The type
  matches `CarrierTargets.CarrierDichotomy` (see above).
- `carrier_of_pair_rigid_connected`: the proof goes through the set S of pair vertices where
  w = τ.
  - If S is a proper non-empty subset of P, the cut hypothesis gives a,b with
    G(a,b) ≠ G(a,τb). But w maps (a,b) to (τa,b), and G(τa,b) ↔ G(a,τb). Contradiction.
  - If S = P, the exotic count forces w to fix F∖x, so w = τ.
  - If S = ∅, |P| ≤ |F| − 1 contradicts |F| ≤ |P|.
  - P = ∅ falls into the S = ∅ case. Correct.
  - The hypotheses are satisfiable, for example with F = {x,y} and a single pair, so the theorem
    is not vacuous.
- `carrier_of_pair_rigid_of_le_two_fixed`: x, f and w f are three distinct τ-fixed vertices.
  Correct.

## Caveats (not flaws, but they limit what the artifact is worth)

1. **Not connected to the frozen step.** `PairCO` ⇔ Aut(𝔾_I)=1 (C1.11 (b)), Fact L and the gluing
   C1.12/C1.15 are paper only, as the handoff says. So is the use of `CO(G)` in the step setting:
   under H1, Aut(G) = E(G) would supply it, but that is also unformalized. Line B and the PairPart
   lemmas are kernel-checked facts about hypotheses that nobody has yet derived from the step's
   Lean statement.
2. **`GluingAtFixed` is a `def … : Prop`.** `pairRigidConnectedReconstruct_of_gluing` is an
   implication between two candidate Props and proves neither. The handoff labels it correctly.
   - My own paper check of the handoff's colour-count sketch:
     - Γ is independent of x because γ_y γ_x⁻¹ ∪ id_F satisfies the PairCO premises.
     - c(g_x f) = γ_x(c f) uses the agreement hypothesis.
     - If Γ(c x₀) = B ≠ A = c x₀, then m(B) = m(A) − 1. Every x ∈ F then has colour A (a colour
       outside {A,B} gives m(A) = m(B); colour B gives m(A) = m(B) − 1). So |F| = 1,
       contradicting `∃ x ≠ y` fixed.
   - I found no failing inference, and I see no counterexample shape. This is UNVERIFIED and paper
     only.
   - The agreement hypothesis `∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)` matches the notebook's
     K = G^Q (flips only on pair–pair edges), but nothing kernel-checks that.
3. **Not gate-shaped as is:** several namespaces, `#print` lines, and helpers outside a
   `Recon.Checked.L_<id>` namespace. This only matters if someone later freezes a target for it.

## Recommendation

`build`: Scratch-level formal work on `PairPart.GluingAtFixed`, keeping the statement as
elaborated in the draft. Its expected Lean cost is restricting carriers to P plus `ncard` colour
counts. This is development work. Calling a compiled `GluingAtFixed` progress on the step would
still need a kernel-checked bridge from the frozen statement to the `PairCO`/agreement/`K = G^Q`
hypotheses, and no such bridge exists.
