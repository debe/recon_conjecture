# Handoff: `PairPart.GluingAtFixed` build (round 28b)

**Status: COMPILED** (compiled locally only). Nothing here is checked; no gate run, no ledger write.
No lemma is sorried.

- Draft: `lean/Recon/Scratch/<C>/gluing_at_fixed_r28.lean`, where `<C>` = `…__walk_degenerate__h1_cyclic`.
  Byte-identical copy: `source.lean` (this directory). Compile record: `compile.log`.
- Command: `cd lean && lake env lean Recon/Scratch/<C>/gluing_at_fixed_r28.lean`. Exit 0, with no errors
  and no warnings. `#print axioms` for `gluing_at_fixed`, `pair_rigid_connected_reconstruct`, `pp_indep`,
  `carrier_of_pair_rigid_connected` and `pairRigidConnectedReconstruct_of_gluing` lists only `propext`,
  `Classical.choice` and `Quot.sound`. `carrier_perm` lists `propext` and `Quot.sound`.
- Imports: `Mathlib` and `Recon.Basic` only.
- Statement fidelity: lines 15–823 of the draft are a verbatim copy of r24 lines 3–811 (`diff` is
  empty, see `compile.log`). This copy includes `def GluingAtFixed` (draft line 785, r24 line 773) and
  the r24 consumer. The new theorem is checked against the copied def by `example : GluingAtFixed :=
  gluing_at_fixed`.

## What compiles (new block, namespace `Recon.Scratch.PairPart`)

1. `carrier_perm`: a carrier `g : card K x ≃g card G x` at a τ-fixed `x` extends, by fixing `x`, to
   `h : Perm (Fin n)` with `h x = x`, `h ∘ τ = τ ∘ h`, and `G.Adj (h a) (h b) ↔ K.Adj a b` for `a, b ≠ x`.
   It uses r24's `extPerm`.
2. `pp τ h hc`: the "pair part" `ofSubtype (h.subtypePerm _)` on `P = {v | τ v ≠ v}`, which is the
   identity on `F = Fix τ`. Lemmas: `pp_fixed`, `pp_moved`, `pp_comm`, `pp_moved_iff`.
3. `pp_indep`: under the PairCO hypothesis, for two carrier extensions `h₁, h₂` (at fixed `x₁, x₂`)
   and every `u`, `pp h₁ u = pp h₂ u ∨ pp h₁ u = τ (pp h₂ u)`. PairCO is applied to
   `pp h₁ * (pp h₂)⁻¹`.
4. `gluing_at_fixed : GluingAtFixed`, a complete proof. Fix `q := pp h_{x₀}`. The main step proves
   colour stability, `∀ a ∈ F, ∀ u ∈ P, G.Adj a (q u) ↔ G.Adj a u`. Then `q` itself is an isomorphism
   `K ≃g G`, checked by cases on F/P membership of the two endpoints, using agreement at F.
   - Colour stability is a count over `Finset.univ.filter`. For each fixed `x`,
     `#{f ∈ F∖x : col f = col a} = #{f ∈ F∖x : col f = Γ(col a)}`, by `Finset.card_bij'` with
     `h_x` and `h_x⁻¹`.
   - If `Γ(col a) ≠ col a` and some `z ∈ F` carries `Γ(col a)`, then the counts at `x = a` and at
     `x = z` differ by 2 (two `insert` identities, then `omega`).
   - If no `z` carries `Γ(col a)`, the counts at a second fixed `y ≠ a` give `≥ 1` against `0`.
   - This is the r24 paper sketch, slightly simplified. No case split on `|F| = 2` is needed.
   - The hypotheses used are: involutive τ, τ-symmetry of `G`, agreement at F, PairCO, two distinct
     fixed points, and the carriers. τ-symmetry of `K` (`hK`) is not used.
5. `pair_rigid_connected_reconstruct : PairRigidConnectedReconstruct`, now unconditional (compiled
   locally). It is `pairRigidConnectedReconstruct_of_gluing gluing_at_fixed`.

## What this gives in the h1_cyclic setting

Nothing yet at the ledger level. Both theorems are about abstract `G, K, τ` and mention neither the
class of C nor H1 nor hypomorphism. Read in C's setting (G in class(C), τ an H1 involution in
Aut G), the consumer says the following. Suppose:
- τ satisfies PairCO;
- M is connected (cut form);
- `2 ≤ |F| ≤ |P|`.

Then every τ-symmetric `K` that agrees with `G` on all pairs meeting F, and has `K − x ≅ G − x` at
every fixed `x`, is isomorphic to G. Note that M connected is compatible with C's "M has a cycle":
neither excludes the other.

## What is still needed to turn this into a sub-reduction of C

1. **Bridge (the real gap, mathematical, paper-only and UNVERIFIED):** a hypomorph of G is
   represented by such a `K`. As a fully quantified candidate Prop (elaborates in principle; not
   compiled here):

   ```lean
   ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)), 3 ≤ n →
     (<class of C> n G) → Function.Involutive τ → (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) →
     (<integral-H1 clause of C for τ>) → Recon.Hypomorphic G H →
     ∃ K : SimpleGraph (Fin n), Nonempty (K ≃g H) ∧ (∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b) ∧
       (∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)) ∧
       ∀ x, τ x = x → Nonempty (Recon.card K x ≃g Recon.card G x)
   ```

   This is the notebook's "K = G^Q, flips only on pair–pair edges" plus same-vertex card matching at
   fixed points. Neither is formalized, and `Hypomorphic` only gives `G − x ≅ H − σ x` for an
   unknown σ. I consider this the hard part (it is close to the ML core), not an API gap.
2. **Regime hypotheses.**
   - PairCO, M connected (cut form) and `2 ≤ |F| ≤ |P|` are not consequences of C's class. They would
     be a split condition of a reduction of C: a child `C ∧ ∃ τ H1 with PairCO ∧ Mcut ∧ 2 ≤ |F| ≤ |P|`
     and its complement.
   - The first child closes from `pair_rigid_connected_reconstruct` plus the bridge in item 1.
   - Without the bridge, such a reduction only moves the whole difficulty into that child.
   - The case F = ∅ and the case `|F| = 1` are not covered at all (`GluingAtFixed` needs two fixed
     points).
3. **Gate shape (cheap API work).** To submit, the helper block must move into
   `namespace Recon.Checked.L_<target>`. The `#print` lines and the extra namespaces must be removed.
   The used r24 helpers (`extPerm`, `carrier_dichotomy` chain) must be inlined there, because
   Scratch is not importable.

## Release reason for the remaining work

`missing_lemma` (mathematical): the bridge Prop above. This is the next obligation before
`GluingAtFixed` has ledger value for C.
