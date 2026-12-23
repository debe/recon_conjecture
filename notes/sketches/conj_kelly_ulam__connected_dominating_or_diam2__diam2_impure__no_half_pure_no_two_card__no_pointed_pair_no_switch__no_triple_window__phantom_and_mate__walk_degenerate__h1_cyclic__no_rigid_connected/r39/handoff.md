# Round 39 handoff: D-cyc (`…__h1_cyclic__no_rigid_connected`), Lean-first

Status: **nothing checked, nothing submitted, nothing recorded.** Everything below is a local
compiler artifact or a `--dry` reduction check. `S` is the frozen step
`conj_kelly_ulam__…__walk_degenerate__h1_cyclic__no_rigid_connected`; `SIB` is the checked sibling
`…__h1_cyclic__h1_rigid_connected` (checked on main, r28b). Drafts live in
`lean/Recon/Scratch/<S>/` (gitignored); copies are next to this file as `*.lean.txt`.
Reproduction and full output: `compile.log` (same directory).

Notation: `F = {v | τ v = v}`, `P = {v | τ v ≠ v}`; H1 is the integral kernel form of the statements.

## (a) Where the checked consumer uses each hypothesis

Checked file: `lean/Recon/Checked/L_<SIB>.lean`. `main_class` (l. 1061) = `Bridge.bridge` (H1 only)
then `PairPart.pair_rigid_connected_reconstruct` = `carrier_of_pair_rigid_connected` (carrier at
every fixed x) then `gluing_at_fixed`.

| Hypothesis (Lean, library form) | Used at | Needed or convenience |
|---|---|---|
| rigid pair part `∀ g : Equiv.Perm (Fin n), (∀ v, τ v = v → g v = v) → (∀ v, g (τ v) = τ (g v)) → (∀ a b, τ a ≠ a → τ b ≠ b → (G.Adj (g a) (g b) ↔ G.Adj a b)) → ∀ v, g v = v ∨ g v = τ v` | (i) l. 619 `pair_part_orbitwise`: the exotic card involution `w` acts as id or τ on each moved vertex; (ii) l. 813/860 `pp_indep` inside `gluing_at_fixed`: pair parts of two carriers differ orbitwise | **needed twice** in this proof. Use (i) and the whole gluing can be replaced at a single fixed vertex by quotient-rigidity of the card (draft q below) |
| cut-connected matching graph `∀ S : Set (Fin n), (∀ a ∈ S, τ a ≠ a) → (∀ a ∈ S, τ a ∈ S) → S.Nonempty → (∃ b, τ b ≠ b ∧ b ∉ S) → ∃ a ∈ S, ∃ b, τ b ≠ b ∧ b ∉ S ∧ ¬ (G.Adj a b ↔ G.Adj a (τ b))` | only l. 648, in `carrier_of_pair_rigid_connected`, branch "`w = τ` on a proper nonempty part of P" | **convenience**: it only excludes one shape of the exotic involution. Not used by the gluing or the bridge. Removed in draft g |
| `{v : Fin n \| τ v = v}.ncard ≤ {v : Fin n \| τ v ≠ v}.ncard` | only l. 698 (`omega`), same lemma, branch "`w` fixes every moved vertex" | **convenience**, same role. Removed in draft g |
| `∃ x y, x ≠ y ∧ τ x = x ∧ τ y = y` | only `gluing_at_fixed`: l. 844/853 (`x₀` defines the pair permutation `q`), l. 970 (`y ≠ a` in the counting branch) | **needed** for the counting gluing; not needed when the card at one fixed vertex is quotient-rigid (draft q) |
| H1, `3 ≤ n` | only `Bridge.bridge` (l. 1022) via part 1 of `L_found_matching_twist_normal_form` | needed |

Also: `PairPart.carrier_of_pair_rigid_of_le_two_fixed` (l. 570, unused by `main_class`) already
gives carriers from rigid + `|F| ≤ 2` with no connectedness and no `|F| ≤ |P|`.

Exact shape of the obstruction (compiled, `carrier_or_exotic`): under a rigid pair part, at a fixed
x either a τ-equivariant card isomorphism exists or there is an **exotic datum**: an involution π
of `Fin n`, `π x = x`, π fixes every moved vertex, π moves some vertex, π preserves adjacency off x,
and a τ-invariant `S ⊆ P` with no matching edge leaving it and
`{b | τ b ≠ b ∧ b ∉ S}.ncard = {f | π f ≠ f}.ncard`. Connected + `|F| ≤ |P|` exclude it
(`no_exotic_of_connected`, compiled).

## (b) What compiles (all exit 0; axioms `propext, Classical.choice, Quot.sound` only)

Command: `cd lean && lake env lean Recon/Scratch/<S>/<file>.lean`. Each `*_axioms.lean` is the
draft plus a statement-match `example` (the theorem proves the child's `statement_lean` string
elaborated under `namespace Recon.Statements; open SimpleGraph`) and the axiom prints. The gate's
forbidden-token regexes report no hit on the three drafts.

| File | Full proofs (not statement probes) | Imports beyond Mathlib, Recon.Basic |
|---|---|---|
| `r39_no_exotic.lean` (232 l.) | `carrier_or_exotic`, `main_thm` (class g), `no_exotic_of_connected` | `Recon.Checked.L_<SIB>` |
| `r39_fixed_quotient.lean` (211 l.) | `bridge_twist` (bridge + local twist form), `glue_of_quotient_rigid`, `main_thm` (class q) | `L_<SIB>`, `S_/L_found_matching_twist_normal_form` |
| `r39_pinned_pair.lean` (182 l.) | `walk_cast`, `real_of_integral` (**integral H1 ⇒ real span H1**), `main_thm` (class p) | `S_/L_found_pinned_parity_reconstruction` |
| `r39_reduction_probe.lean` | the R-implication with the four child Props inlined | `S_<S>` |
| `reduction_r39.lean` | the R-file; compiles only inside the gate (child statement modules do not exist yet) | — |

The three classes (standalone, none restricted to S's class):
- **g**: `∃ τ, H1 ∧ rigid pair part ∧ two fixed vertices ∧ ¬ exotic datum`. Contains the checked
  `SIB` class; assumes neither connectedness nor `|F| ≤ |P|`. Covers rigid + `|F| = 2` outright.
- **q**: `∃ τ, H1 ∧ ∃ x, τ x = x ∧ QR x`, where `QR x` := every permutation `e` with `e x = x`,
  commuting with τ and preserving the unsigned pair type off x (`a~b ∧ a~τb`, `a~b ∨ a~τb`) is
  orbitwise. One fixed vertex, no rigid pair part, no matching-graph hypothesis: it reaches
  `|F| = 1` and non-rigid pair parts. Proof: `CarrierDichotomy.carrier_dichotomy` + `QR` kills
  the exotic involution and makes the carrier orbitwise, so it extends over x.
- **p**: `∃ τ, H1 ∧ ∃ u, τ u ≠ u ∧` the three hypotheses of the checked
  `found_pinned_parity_reconstruction`. First class below `walk_degenerate` that reaches
  fixed-point-free τ. New ingredient is only `real_of_integral`: until now no checked or local
  lemma connected the real-span `found_*` results (`found_pinned_*`, `found_matching_twist_iso_cut`,
  `found_pair_deletion_descent`, `found_orbit_deletion_separation`) to the integral-H1 tree.

To make a draft gate-ready once its child exists: add `import Recon.Statements.S_<S>__<slug>` and,
after the `end`, the one line
`theorem Recon.Checked.L_<S>__<slug> : Recon.Statements.S_<S>__<slug> := Recon.Checked.L_<S>__<slug>.main_thm`.
The namespaces already use the slugs g, q, p. Not prechecked (the children do not exist).

## (c) Reduction draft

`notes/sketches/<S>/reduction.json` (by `debe/r39-dcyc`), proof file
`lean/Recon/Scratch/<S>/reduction_r39.lean` (three `by_cases`), generator `mkred.py.txt`.

| Slug | Child | Local state |
|---|---|---|
| `g` | class g above | full proof compiles |
| `q` | class q above | full proof compiles |
| `p` | class p above | full proof compiles |
| `r` | `S`'s class `∧ ¬A_g ∧ ¬A_q ∧ ¬A_p` (the remainder) | open |

`python3 tools/gate.py check-reduction notes/sketches/<S>/reduction.json --dry` →
`dry run ok, children would be: ['<S>__g', '<S>__q', '<S>__p', '<S>__r']`, `PRECHECK PASSED`,
exit 0. Not run without `--dry`. `git status` unchanged by it.

Alternative split kept in view (also dry-passed earlier in the session, before p existed):
`g, q, b, f` with `b` = remainder with some H1 involution having a fixed vertex and `f` = every H1
involution fixed-point-free. With four children at most, taking p costs the fixed/free split of
the remainder; whoever attacks `r` can still case-split inside a proof.

## (d) Blockers and unclear points

1. **Id length (hard, human decision).** `desk.py` has `MAX_ID_CHARS = 200`; `S` has 197
   characters, so a child slug has **one** character. Descriptive slugs
   (`h1_rigid_no_exotic`, …) are REJECTED; the draft uses `g, q, p, r`, which pass but do not say
   what the steps claim. Children would sit at 200 characters: **no further reduction below
   them**. The E-twin `…dominating_edge_impure…__h1_cyclic__no_rgd_conn` is already at 200:
   **it cannot be reduced at all**, so none of g, q, p can be ported to E-cyc as children
   (the three drafts themselves never use the first conjunct and would port verbatim).
   Raising the limit or re-rooting is a trusted change.
2. **The remainder `r` is open.** Exact Lean statement: the `r` entry of `reduction.json`. In words:
   S's class, and for every H1 involution τ: (a) rigid pair part + two fixed vertices ⇒ an exotic
   datum exists; (b) at every fixed x the unsigned decorated quotient of `G − x` has a nontrivial
   automorphism; (c) no moved u satisfies the three pinned-pair conditions. No Lean or paper
   argument for it.
3. **Unclear: how much of S the three classes cover.** Each is a full local proof of a standalone
   class; no member of S's class is known at all (r28: non-emptiness open), so whether
   g, q or p meet S's class is not established. Non-vacuity of the hypotheses themselves was only
   checked by hand on tiny graphs (P3 for q, the paw for g), not in Lean.
4. **Unclear: fidelity of the English for `QR`.** The Lean is vertex-level (permutations
   commuting with τ, unsigned pair types); the English paraphrase "the decorated quotient of
   `G − x` has no nontrivial automorphism" is my hand argument, not compiled. Children of a
   reduction need no fidelity pass, but a red-team read is advisable.
5. **`p` and `r` use `by classical exact (…)`** inside the class predicate (for `G.adjMatrix ℕ`,
   `G.degree`), as the `found_pinned_*` statements do at top level. The dry run and the
   statement-match example accept it; the instances are the classical ones.
6. **Not done:** a spectral class from the checked `found_pinned_pair_separation` (unique partner
   + disjoint fixed/anti-fixed spectra of the pair deletion) is now reachable through
   `real_of_integral`, but there is no fifth child slot; `real_of_integral` could instead be
   proposed as a `found` root (needs fidelity reviews and human approval).

## Next obligation

Decide (human) on blocker 1. If the reduction is recorded as drafted, `g`, `q`, `p` are three
direct builds from the archived drafts (add the import and final line, `gate.py precheck`, then
`check`); the next formal target is `r`.
