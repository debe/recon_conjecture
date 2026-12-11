# Formal handoff: fixed-vertex carrier dichotomy (Line A), sitting r24_1

Status words: everything below is a **local compiler artifact** in Scratch. Nothing here is
checked, submitted or proposed. No ledger change was made.

## Draft and compile command

- Draft: `lean/Recon/Scratch/<step>/deep_carrier_dichotomy_r24_1.lean` (315 lines,
  sha256 `dfe4e11f…b96a44`), `<step>` = the leased `…__walk_degenerate` step.
- Command: `cd lean && lake env lean Recon/Scratch/<step>/deep_carrier_dichotomy_r24_1.lean`
- Output (2026-12-11, Lean v4.36.0 / Mathlib v4.36.0): no output, exit code 0.
- Complete proofs, not statement probes. Imports: `Mathlib`, `Recon.Basic` only.
- Axioms (checked on a scratchpad copy with the print-axioms command appended; the draft itself
  has no hash command): `propext`, `Classical.choice`, `Quot.sound` for every theorem below.
- Gate style: token scan for the forbidden words, double quotes and hash commands is clean. It
  was not run through `gate.py` (no frozen target exists for it).
- Verbatim match: in the same scratchpad copy,
  `example : CarrierTargets.CarrierDichotomy := CarrierDichotomyR24.carrier_dichotomy`
  typechecks against the definition pasted from `carrier_targets.lean`.

## What compiles (namespace `CarrierDichotomyR24`)

1. `two_involutions` (abstract, any group):
   ```lean
   theorem two_involutions {Γ : Type*} [Group Γ] (τ θ : Γ) (hτ : τ * τ = 1) (hθ : θ * θ = 1)
       (hfin : IsOfFinOrder (τ * θ)) :
       (∃ h : Γ, h * θ = τ * h) ∨
       (∃ w : Γ, w * w = 1 ∧ w * τ = τ * w ∧ w ≠ τ ∧
         ((∃ c : Γ, c * θ = w * c) ∨ (∃ c : Γ, c * τ = w * c)))
   ```
   Proof route (simpler than C1.6 (c); no 2-part decomposition of the order): ρ := τθ,
   r := orderOf ρ, τρ^i = ρ^(-i)τ. r = 2s+1: h := ρ^(s+1). r = 2s: w := τρ^s; s = 2t+1 gives
   c := ρ^(-t) with cθ = wc; s = 2t gives c := ρ^(-t) with cτ = wc.
2. `carrier_dichotomy`: exactly the assigned obligation (= `CarrierTargets.CarrierDichotomy`).
3. `carrier_dichotomy_strong`: same hypotheses; the fixed-count clause of the second
   alternative is replaced by the stronger
   `(∃ c : card K x ≃g card G x, ∀ v u, u.1 = τ v.1 → c u = w (c v)) ∨
    (∃ c : card G x ≃g card G x, ∀ v u, u.1 = τ v.1 → c u = w (c v))`,
   i.e. the exotic w is the transport of τ along a card map K−x → G−x or along an automorphism
   of G−x. `carrier_dichotomy` is derived from it (`ncard_fixed_of_transport`).
4. `carrier_of_no_exotic`: C1.14 (a) at a τ-fixed vertex. Hypothesis NI(G−x) (every involution
   of the card commuting with τ with the fixed count of τ agrees with τ) gives the equivariant
   card map. This is the form C1.15 consumes.
5. `carrier_or_moving_exotic_of_line_b (hB : <Line B statement verbatim>)`: CONDITIONAL glue.
   Given Line B (`CarrierTargets.ExoticMovesNeighbourhood`, open, not proved here), under CO(G)
   the second alternative gains `∃ v, ¬ (G.Adj x v.1 ↔ G.Adj x (w v).1)`.
6. Helpers: `ncard_fixed_conj` (fixed counts under conjugation by a bijection), `restr` (a
   `def`: τ restricted to the card at a τ-fixed x, as a card automorphism).

## Dependencies actually used

- Mathlib only: the group on `r ≃r r` (`Mathlib/Algebra/Order/Group/End.lean`), `conj_zpow`,
  `inv_zpow'`, `zpow_add`, `zpow_neg`, `zpow_add_one`, `zpow_natCast`, `pow_orderOf_eq_one`,
  `IsOfFinOrder.orderOf_pos`, `pow_ne_one_of_lt_orderOf`, `isOfFinOrder_of_finite`,
  `Finite.of_injective`, `Nat.even_or_odd'`, `Set.ncard_image_of_injective`, `RelIso.ext`.
- `Recon.Basic` (`Recon.card`), trusted.
- NOT used: `exists_equivariant_iff` (scratch; the direct construction `f.trans h` is inline)
  and `L_found_orbitwise_involution_rigidity` (its record says checked; not needed here).

## Remarks for the consumer

- The two alternatives are not exclusive, and no fixed-count hypothesis on the card map is
  needed: θ = f τ f⁻¹ is a conjugate of τ on the same vertex set.
- Hand control (one explicit instance, COMPILED, complete proof):
  `lean/Recon/Scratch/<step>/deep_carrier_dichotomy_r24_1_control.lean`, theorem
  `CarrierDichotomyControl.first_alternative_can_fail`: n = 5, τ = (0 1), x = 4, G = the
  single edge 01, K = the single edge 23. All hypotheses of Line A hold and no τ-equivariant
  card map exists. Same compile command on that file: no output, exit code 0; axioms
  `propext`, `Classical.choice`, `Quot.sound` (plain `decide`, no native evaluation). So the
  exotic alternative cannot be dropped at this generality (w = (2 3) there). CO(G) fails in
  this instance, since (2 3) extends to G; it does not test the composite with Line B.

## Next obligation (one)

Line B, statement already elaborated as `CarrierTargets.ExoticMovesNeighbourhood` in
`lean/Recon/Scratch/<step>/carrier_targets.lean` (fully quantified there; it is the `hB`
binder of item 5). With it, item 5 becomes unconditional. Sketch (not formalized here): an
exotic w preserving N(x) extends by x ↦ x to an automorphism of G commuting with τ; CO makes
it orbitwise, so Fix τ ⊆ Fix w on the card; equal finite counts give equality, hence w = τ.
After Line B the residual obstruction is exactly: CO(G), x τ-fixed, an involution w of G−x
commuting with τ, w ≠ τ, with the fixed count of τ, a transport of τ (item 3), and
w(N(x)) ≠ N(x).
