# Handoff: bridge + `h1_rigid_connected` class theorem (round 28b)

**Status: COMPILED** (compiled locally only). Nothing here is checked: no gate run, no ledger write.
There are no placeholders and no extra hypotheses.

- Draft: `lean/Recon/Scratch/<C>/h1_rigid_connected_r28.lean` (1075 lines), where `<C>` = `…__walk_degenerate__h1_cyclic`.
  Byte-identical copy: `bridge_source.lean` (this directory, same sha256). Compile record: `bridge_compile.log`.
- Axiom probe (not gate-shaped, has `#print`): `lean/Recon/Scratch/<C>/h1_rigid_connected_r28_axioms_probe.lean`.
  It is the draft plus an independent restatement `def candidateChild : Prop := <statement verbatim>`
  and `example : candidateChild := …main_class`.
- Command: `cd lean && lake env lean Recon/Scratch/<C>/h1_rigid_connected_r28.lean`. Exit 0, no errors, no warnings.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `main_class`, `Bridge.bridge`,
  `PairPart.pair_rigid_connected_reconstruct` and `PairPart.gluing_at_fixed`.
- Imports: `Mathlib`, `Recon.Basic`, `Recon.Statements.S_found_matching_twist_normal_form` and
  `Recon.Checked.L_found_matching_twist_normal_form`. `desk.py status` reports the last one as checked.

## Exact statement compiled (verbatim, no fix needed)

`theorem main_class : Recon.ClassReconstructible (fun n G => ∃ τ : Fin n ≃ Fin n, ((…H1 triple…)) ∧ (PairCO) ∧ (Mcut) ∧ |F| ≤ |P| ∧ (two fixed points))`.
The text is character-for-character the candidate given in the task; see `bridge_source.lean`, line 1067.
**No statement change.** Note the grouping: the first three conjuncts (involutive, automorphism, H1) sit
in their own parentheses, so the destructuring is `⟨τ, ⟨hinv, haut, hH1⟩, hCO, hMcut, hF, h2⟩`.
This is harmless, but a reviewer should know it is there.

## Gate shape

- Everything sits in `namespace Recon.Checked.L_<C>__h1_rigid_connected`. Nested sub-namespaces are
  `ExoticMovesNeighbourhood`, `DihedralCore`, `CarrierDichotomy`, `PairPart` and `Bridge`.
  `gate.shape_check` permits nesting.
- I ran gate.py's `FORBIDDEN_RE` list and `set_option` scan on the body: all clean. I also ran
  `shape_check` with the planned final line appended: it passes.
  This was a local Python call of the gate functions, not `gate.py precheck`.
- **To submit, after the child statement exists:**
  1. Add `import Recon.Statements.S_<C>__h1_rigid_connected`.
  2. Append after the `end` line, as one line:
     `theorem Recon.Checked.L_<C>__h1_rigid_connected : Recon.Statements.S_<C>__h1_rigid_connected := Recon.Checked.L_<C>__h1_rigid_connected.main_class`.
     This assumes the statement body is exactly the Prop above, so that the `def` unfolds by defeq.
  3. Run `gate.py precheck`.
- The four helper blocks are copied mechanically from `gluing_at_fixed_r28.lean` lines 27–1108 by
  a script. The script strips comments, rewrites `namespace/end Recon.Scratch.X` to `namespace/end X`,
  rewrites `open Recon.Scratch.CarrierDichotomy` to `open CarrierDichotomy`, and drops the
  `example : GluingAtFixed`. Nothing else is changed.

## The bridge (new, namespace `Bridge`)

`Bridge.bridge`. Fix `n ≥ 3`, `G`, `H` and `τ` with τ involutive (`∀ x, τ (τ x) = x`), τ an automorphism of `G`, and integral H1
(verbatim the normal-form hypothesis). If `Recon.Hypomorphic G H`, then there is a `K` with:
- `Nonempty (K ≃g H)`;
- `∀ a b, K.Adj (τ a) (τ b) ↔ K.Adj a b`;
- `∀ a b, τ a = a → (K.Adj a b ↔ G.Adj a b)`;
- `∀ x, Nonempty (card K x ≃g card G x)`, at every `x` and not only at fixed points.

Proof, exactly the route in the task:
1. `K := H.comap σ`. `comapIso : H.comap σ ≃g H` is `σ` itself. `cardTransport` is
   `σ.subtypeEquiv : card K x ≃g card H (σ x)`, with `map_rel_iff'` closed by `rfl`.
2. `NF.1` of the checked normal form, applied to `K`, gives `Q ⊆ M.edgeSet` with `K = twist Q`.
3. τ-symmetry follows from `min (τ x) (τ (τ x)) = min x (τ x)` and `haut`, using `simp only`.
4. Agreement at a fixed `a` holds because `s(a, rep b) ∈ M.edgeSet` would need `a < τ a = a`.

Only part 1 of the normal form is used.

`main_class` = `bridge` + `PairPart.pair_rigid_connected_reconstruct` (fed with `fun x _ => hcards x`), then
`eKG.symm.trans eKH`.

## Caveats for the reducer

- `main_class` is a standalone `ClassReconstructible` theorem. Its class does not mention C's class.
  Using it as a child of C needs the reduction's R-file to split C's class into "∃ τ with this whole
  bundle" and its complement children. The complement covers:
  - no H1 involution with PairCO;
  - M not connected in cut form;
  - `|F| > |P|`;
  - `|F| ≤ 1`.

  Whether that complement is genuinely smaller is the reducer's question. Nothing here addresses it.
- `GluingAtFixed` does not use τ-symmetry of `K`. The bridge supplies it anyway.
