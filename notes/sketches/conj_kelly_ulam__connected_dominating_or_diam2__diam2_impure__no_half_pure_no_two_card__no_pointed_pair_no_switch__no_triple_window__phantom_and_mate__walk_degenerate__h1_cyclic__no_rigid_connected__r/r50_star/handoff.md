# Round 50 handoff: `StarConstant` (ML at one rigid orbit), R = `…__h1_cyclic__no_rigid_connected__r`

Status: **nothing checked, nothing submitted, no gate command, no desk/git/borg write.** All
items are local compiler artifacts (Scratch) or marked as hand remarks. `StarConstant` is
**not decided**.

## Outcome: C, with a partial A and with B closed off formally

1. **B is not available below a counterexample to the conjecture (compiled).**
   `starConstant_iff_recon : StarConstant ↔ Recon.ClassReconstructible OneRigidR`, hence
   `starConstant_of_rc : Recon.ReconstructionConjecture → StarConstant` and
   `not_rc_of_not_starConstant`. A failing instance of `StarConstant` is a pair of
   hypomorphic, non-isomorphic graphs. By McKay's verification (n ≤ 13; UNVERIFIED here) no
   explicit graph on at most 13 vertices can be a B-witness, and for a B-witness the twist `K`
   is never isomorphic to `G` (`cut_of_iso`: under real H1 an isomorphism `K ≃g G` forces a
   global cut). So no construction was attempted.
   Consequence: `StarConstant` is not a lemma smaller than the class statement; it IS
   reconstructibility of `OneRigidR` (real H1 + one moved vertex with rigid quotient deletion).
2. **Partial A (compiled, all n): component flips.** A cut witness off the orbit of `u` may be
   complemented on any component of the matching graph minus that orbit (`star_flip`), so the
   star discrepancy only has to be constant inside each component (`cut_of_local`). This gives
   `rigidHubPlus_reconstructible : Recon.ClassReconstructible RigidHubPlus` with
   `RigidHub ⊆ RigidHubPlus` (`rigidHubPlus_of_rigidHub`): the gluing chain of round 48 is
   required only between matching neighbours of `u` in ONE component of `M − orb(u)`.
   Special case with no second rigid orbit: `starBridge_reconstructible` (`StarBridge`: one
   rigid `u`; matching neighbours of `u` in one component of `M − orb(u)` lie in one orbit,
   i.e. every matching edge at `orb(u)` is a bridge of the matching graph).
3. **C: the exact blocker, compiled as defs with compiled equivalences.**
   `starConstant_iff_starLocal : StarConstant ↔ StarLocal` and
   `starConstant_iff_starNormal : StarConstant ↔ StarNormal`.
   - `StarLocal`: for EVERY cut witness `S` off `orb(u)`, the discrepancy agrees on two
     matching neighbours of `u` joined in `M − orb(u)` (the `∃ S` of round 48 becomes `∀ S`;
     this is "every cycle of `M` through the rigid orbit is `Q`-even").
   - `StarNormal` (smallest form): the twist `Q` is supported on the star of `orb(u)`, so `K`
     and `G` differ only in edges at `u`, `t u` (in particular `K − u − t u = G − u − t u`
     literally); claim: `Q(u, x) ↔ Q(u, y)` for matching neighbours `x`, `y` of `u` joined in
     `M − orb(u)`.
   Reason it blocks: the checked descent (b) is used up at `orb(u)` (it only says `Q` is a cut
   off that orbit, which the normal form already has). What is left is one cycle through the
   rigid orbit, and the only cards that can see it are `K − u ≅ G − u` (a one-vertex extension
   of the common graph `G − u − t u`, where H1 is lost) and the cards at other vertices (where
   rigidity is not assumed). The checked `found_pinned_parity_reconstruction` closes it under
   p2 (card map pinned at `t u`) and p3 (degree parity); nothing here removes p2 or p3.

## Files

- Draft: `lean/Recon/Scratch/<R>/r50_star.lean` (972 lines; sha256 `fa51e8f4…7868`).
  Byte-identical copy: `r50_star.lean.txt` (checked with `cmp`). It is the round-48 core
  (lines 1–304, unchanged, namespace renamed to `Recon.Scratch.R50`) + the round-50 tail
  (`r50_tail.lean.txt`); `gen.py.txt` assembles them.
- Command: `cd lean && lake env lean Recon/Scratch/<R>/r50_star.lean` (run through
  `borg schedule run --label recon-think --`). Exit 0, about 15 s; output in `compile.log`.
- **No `sorry`** (0 occurrences). All 17 `#print axioms` lines: `propext, Classical.choice,
  Quot.sound`. Whole proofs compile; the only statement-only items are the three candidate
  defs `StarConstant`, `StarLocal`, `StarNormal`.
- Imports beyond Mathlib: `Recon.Checked.L_found_matching_twist_iso_cut` (helper
  `row_sum_eq`; brings `L_found_orbit_deletion_separation.orbit_sep`),
  `Recon.Checked.L_found_pinned_parity_reconstruction` (`alignedTwist`, `isoOfGlobalCut`,
  `reconstructibleOfAligned`; via it `L_found_pair_deletion_descent` (theorem, part b; `O`,
  `atO`, `D`, `block`, `Tw`, `ot`, `same`) and `L_found_pinned_normal_form` (`apexMatch`,
  `apexMatchLeft`, `apexSw`, `apexDiscrepancy`)), `L_<…no_rigid_connected>__p`
  (`real_of_integral`). All read from the working tree; status on main not re-verified by me
  beyond the round-48 review.

## Statements (compiled with proofs unless marked)

```lean
abbrev MOne t G u : SimpleGraph (Fin n) :=          -- matching graph minus orb(u), + t-edges
  SimpleGraph.fromRel (fun a b => a = t b ∨ (apexMatch t G a b ∧ atO t a ≠ atO t u ∧ atO t b ≠ atO t u))
abbrev OffCut t G Q u S : Prop := ∀ x y, atO t x ≠ atO t u → atO t y ≠ atO t u →
  apexMatch t G x y → (Q (atO t x) (atO t y) ↔ ¬ (atO t x ∈ S ↔ atO t y ∈ S))
abbrev Rho t Q S u y : Prop := (Q (atO t u) (atO t y) ↔ atO t y ∈ S)

theorem star_flip (ht : Function.Involutive t) (u) (S) (hS : OffCut t G Q u S)
    (hloc : ∀ x y, apexMatch t G u x → apexMatch t G u y → (MOne t G u).Reachable x y →
      (Rho t Q S u x ↔ Rho t Q S u y)) :
    ∃ S', OffCut t G Q u S' ∧ ∀ y, apexMatch t G u y → Rho t Q S' u y
theorem cut_of_local (ht) (hg) (qs) (qm) (u) (S) (hS) (hloc) :
    ∃ S2, ∀ x y, Q (atO t x) (atO t y) ↔ apexMatch t G x y ∧ ¬ (atO t x ∈ S2 ↔ atO t y ∈ S2)
theorem step_rho (ht) (hg) (hspan) (qs) (qm) (tw) (cards) (u) (S) (hS : OffCut t G Q u S) (a b)
    (hstep : Step t G u a b) : (Rho t Q S u a ↔ Rho t Q S u b)
theorem cut_of_rigid_hub_plus (ht) (hg) (hspan) (qs) (qm) (tw) (cards) (u) (hu : t u ≠ u)
    (qa : RigidAt t G (atO t u))
    (hconn : ∀ x y, apexMatch t G u x → apexMatch t G u y → (MOne t G u).Reachable x y →
      Relation.TransGen (Step t G u) x y) : ∃ S, <global cut>
theorem rigidHubPlus_reconstructible : Recon.ClassReconstructible RigidHubPlus
theorem rigidHubPlus_of_rigidHub (n) (G) : RigidHub n G → RigidHubPlus n G
theorem starBridge_reconstructible : Recon.ClassReconstructible StarBridge
theorem orbitwise_of_iso (ht) (hg) (hspan) (tw : Tw (G := G) (K := K) Q) (e : K ≃g G) :
    ∀ x, e x = x ∨ e x = t x
theorem cut_of_iso (ht) (hg) (hspan) (qm) (tw) (e : K ≃g G) : ∃ S, <global cut>
theorem starConstant_iff_recon : StarConstant ↔ Recon.ClassReconstructible OneRigidR
theorem starConstant_of_rc : Recon.ReconstructionConjecture → StarConstant
theorem not_rc_of_not_starConstant : ¬ StarConstant → ¬ Recon.ReconstructionConjecture
theorem oneRigid_reconstructible_of_starConstant : StarConstant → Recon.ClassReconstructible OneRigid
theorem starConstant_iff_starLocal : StarConstant ↔ StarLocal
theorem starConstant_iff_starNormal : StarConstant ↔ StarNormal
```

`StarConstant` is the round-48 text, unchanged. `RigidHubPlus`, `StarBridge`, `OneRigid`,
`OneRigidR` are written with the Scratch abbreviations (`IntH1`, `RigidAt`, `apexMatch`,
`MOne`, `Step`); for a proposal or a reduction child they must be inlined in statement style,
as `RigidHub` was.

```lean
/-- OPEN, statement only.  Next obligation. -/
def StarNormal : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Equiv.Perm (Fin n)),
    Function.Involutive t → (∀ x y, G.Adj (t x) (t y) ↔ G.Adj x y) →
    (∀ f : Fin n → ℝ, (∀ x, f (t x) = f x) → f ∈ Submodule.span ℝ
      (Set.range (fun k : ℕ => ((G.adjMatrix ℝ)^k).mulVec (fun _ => (1 : ℝ))) ∪
       Set.range (fun d : ℕ => fun x : Fin n => if G.degree x = d then (1 : ℝ) else 0))) →
    ∀ Q : O t → O t → Prop, (∀ p q, Q p q → Q q p) →
    (∀ x y, Q (atO t x) (atO t y) → apexMatch t G x y) → Tw (G := G) (K := K) Q →
    (∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) →
    ∀ u : Fin n, t u ≠ u → RigidAt t G (atO t u) →
    (∀ x y, Q (atO t x) (atO t y) → atO t x = atO t u ∨ atO t y = atO t u) →
    ∀ x y, apexMatch t G u x → apexMatch t G u y → (MOne t G u).Reachable x y →
      (Q (atO t u) (atO t x) ↔ Q (atO t u) (atO t y))
```

## Intended use

- `RigidHubPlus` extends the hypotheses under which the `__h` argument runs (containment
  `RigidHub ⊆ RigidHubPlus` compiled; strictness not shown).
  Consumer: a reduction of `__x` (= r's class ∧ ¬RigidHub) into `RigidHubPlus` (provable from
  this file after inlining) and the class ∧ ¬RigidHubPlus; the same for the E-twin (no metric
  conjunct is used).
- `StarNormal` is the statement a next thinker should attack; `starConstant_iff_starNormal`
  and `starConstant_iff_recon` are its compiled consumers (it gives `OneRigidR`, hence
  `OneRigid`, reconstructible, which would shrink both remainders to graphs with no rigid
  pair orbit).

## Transfer check (infinite graphs, 3-uniform hypergraphs, tournaments)

- `star_flip`, `cut_of_local`, `offCut_diff`, the step from `RigidHub` to `RigidHubPlus`, and
  the normalisation `starLocal_of_starNormal` (sheet swap + card transport) are F2 cut-space
  logic and transport of structure. They hold verbatim for infinite graphs, hypergraphs and
  tournaments, so they cannot decide anything alone; reconstruction content sits only in the
  checked inputs (descent (b), `alignedTwist`).
- `orbitwise_of_iso` / `cut_of_iso` use finiteness and the adjacency matrix (walk-vector span
  + `orbit_sep`), no cards.
- `starConstant_iff_recon` is an equivalence; it carries no reconstruction content.

## Unclear / not done

1. `StarConstant` itself: open. No card-level count forcing the star discrepancy to be
   constant on one component was found; nothing in this file uses the card at `u`.
2. Whether `RigidHubPlus ∖ RigidHub` or `StarBridge` is non-empty, and whether either meets
   the leaf `RBody`: unknown (no named graph was computed in this round). Non-vacuity of
   `RigidHubPlus` is inherited from `RigidHub` (C19^5 − v, round-48 review).
3. Hand remark (NOT compiled): with a pinned card map at `u` (checked
   `found_pinned_normal_form`), `a(κ⁻¹x) = a(x) + j(x)` and `tκt = κ⁻¹` give that the set of
   AGREEING matching neighbours (lift of `{y : matching u y ∧ (Q i y ↔ y ∈ S)}`) is κ-invariant
   and that the discrepant set `J` meets every κ-orbit in an even number of points. So p3 could
   be weakened to: no κ-orbit meets the lift of `N_M(i)` in a positive even number of points.
   Not built; p2 is still needed.
4. Real H1 ⇒ integral H1 was not compiled, so the equivalence is stated for `OneRigidR`; the
   integral class `OneRigid` is only shown to be a consumer.

## Next obligation

`StarNormal` (text above), or first its pinned sub-case: add the hypothesis
`∃ f : Recon.card K u ≃g Recon.card G u, (f ⟨t u, _⟩).val = t u` and drop p3 (no compiled
consumer for that sub-case). The consumers of `StarNormal` compile in `r50_star.lean`.
