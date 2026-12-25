# Round 52 handoff: the obstructed pinned case with a second card (R = `…__h1_cyclic__no_rigid_connected__r`, leaf `R__x__rest`)

Status: **nothing checked, nothing submitted, no gate command, no desk/git/borg write.** Every
item is a local compiler artifact (Scratch) or is marked as a hand remark / open def.

## Outcome: A (with the residual stated as an open def, B-style)

Notation: `i = orb(u)`, `j = orb(y)`, `M` = matching graph on `t`-orbits, `X_v = G − v − t v`,
`A_v = N(t v) ∩ X_v`, `L_v` = matching neighbours of `v` (vertices of `X_v` adjacent to exactly
one of `v`, `t v`). An *obstruction* at `v` is `(κ, J)`: `κ ∈ Aut X_v` odd, inverted by `t`,
`J ⊆ L_v` `t`-invariant, `κ A_v = A_v Δ J` (the output shape of the checked pinned normal form).

1. **One-card correction to round 51.** A FULL obstruction (`J = L_u`) is harmless: the star
   discrepancy is constant, so the checked `cut_of_flag` (in `…__r__h`) closes the cut with
   `S ∪ {i}`. p3x (`J = ∅`) is therefore not the ceiling of the one-card argument; the ceiling
   is "`J` constant on `L_u`" (`JConst`). Compiled: `yCond_of_full`.
2. **Second card (compiled, all n).** Let `y` be a second moved vertex, `j ≠ i`, with p1 (rigid
   decorated quotient deletion at `j`). The checked descent (b) at `j` (it uses the cards at
   `y`, `t y`) gives a cut witness `S₂` off `j` with star discrepancy `J₂`; if p2 also holds at
   `y`, descent (a) + `pinOfCard` + the checked pinned normal form at `y` make `J₂` the jump
   set of an obstruction `κ₂` at `y`. The two stars differ by a matching cut:
   `compat_of_offcuts : Compat G t u y J₁ J₂` with witness `D = S Δ S₂` (pure logic).
   Hence `two_card_cut`: under `YCond G t u` the twist `Q` is a global cut.
3. **Class and consumer (compiled).** `pinObsY_reconstructible : ClassReconstructible PinObsY`;
   statement-style text `PinObsYS` (2601 characters, `class_text.txt`), `pinObsYS_iff := Iff.rfl`,
   `pinObsYS_reconstructible`; `split_pinObsYS`; `rest_of_rest_pinObsYS` (D-cyc leaf) and
   `rest_of_rest_pinObsYS_E` (E-cyc twin leaf), both stated against the trusted statement
   modules. `pinObsYS_of_pinX`: the class text of the checked `…__r__x__pin_x` is contained in
   `PinObsYS` (stated against the trusted module).
4. **Residual (open def).** For a doubly pinned pair `(u, y)` the argument stops exactly at a
   `ResidualPair`: obstructions `(κ₁, J₁)` at `u` and `(κ₂, J₂)` at `y`, both non-constant,
   with `star(u, J₁) Δ star(y, J₂)` a matching cut. `pinObsY_or_residual` compiles the
   dichotomy. `S_pin_residual := ClassReconstructible PinResidual` is an OPEN def.

## The class

`YCond G t u` (the second-card condition; conditions on `(G, t, u, y, κ₁, κ₂)` only):

```lean
∀ κ₁ J₁, InL G t u J₁ → Obs G t u κ₁ J₁ →
  JConst G t u J₁ ∨
  ∃ (y : Fin n) (hy : t y ≠ y), atO t u ≠ atO t y ∧ RigidAt t G (atO t y) ∧
    ∀ J₂, InL G t y J₂ → (PinAt G t y hy → ∃ κ₂, Obs G t y κ₂ J₂) →
      Compat G t u y J₁ J₂ → JConst G t y J₂
```

`Compat G t u y J₁ J₂ := ∃ D α β, (D t-invariant) ∧ (D constant along matching edges off i, j) ∧
(J₁ = (α ↔ D) on L_u off j) ∧ (J₂ = (β ↔ D) on L_y off i) ∧ (u, y matched → ((J₁ y ↔ J₂ u) ↔ (α ↔ β)))`.
With `α = ¬D u`, `β = ¬D y` this says: `star(u, J₁) Δ star(y, J₂) = δD` on the matching graph.

`PinObsY n G := ∃ t, IntH1 G t ∧ ∃ u (hu : t u ≠ u), RigidAt t G (atO t u) ∧ PinAt G t u hu ∧ YCond G t u`.

Sufficient conditions compiled at the triple level:
- `yCond_of_noObs` (p3x), `yCond_of_full` (every obstruction empty or full);
- `yCond_of_link`: every non-constant obstruction `J₁` is separated by a second rigid orbit `j`
  (`x ∈ J₁`, `x' ∈ L_u ∖ J₁`, both off `j`, joined in `MOff t G u y`); no p2 at `y` needed
  (`not_compat_of_link`);
- `yCond_of_two_pin`: a second vertex `y` with p1 ∧ p2 and `¬ ResidualPair G t u y`.

## Honesty

- `PinObsY` / `PinObsYS` mention no `K`, no deck, no reconstructibility: conditions on
  automorphisms of the two pair deletions, the attachments, the matching graph and two
  rigidity/uniqueness statements. Not a class statement in disguise. But like `NoObstruction`
  it is, by construction, the weakest hypothesis under which normal form at `u` + descent (b)
  / normal form at `y` force the cut: nothing beyond those checked inputs and F2 logic.
- "Genuinely handles obstructed triples": `yCond_of_full`, `yCond_of_link`, `yCond_of_two_pin`
  have hypotheses that allow `¬ NoObstruction` at `u`. NOT shown: that any graph satisfies them
  while failing PinX and RigidHub. The one explicit obstructed example on record (round-51
  review §3, net + apex with `A = {0}`, `N(u) ∩ X = {1}`; UNVERIFIED by me) is a full
  obstruction with `L_u` a single orbit, so it is also in the checked `RigidHub` (`Step` by
  equal orbits). Whether `PinObsY` meets `R__x__rest` is **unknown** (no member of the leaf is
  known). `R__x__rest ∧ ¬PinObsYS` may be no smaller in content than `R__x__rest`.
- The S-clause (p2 fails at `y`) overlaps the round-48/50 gluing idea (`step_rho`): here only
  ONE link across each obstruction is required, and p2 at `u` is used; `RigidHub` needs all
  matching neighbours chained and no p2. Neither contains the other as far as shown.
- `S_pin_residual` is an openly stated class statement (reconstructibility of `PinResidual`),
  NOT progress. `pinObsY_or_residual` is a `by_cases`; it carries no information beyond
  `yCond_of_two_pin`.
- Hand remark (NOT compiled), C-flavoured: in a residual pair the star twist
  `K₁ = G twisted on star(u, J₁)` is isomorphic (sheet swap on `D`) to
  `K₂ = G twisted on star(y, J₂)`, and `K₁ − u ≅ G − u` via `κ₁`, `K₂ − y ≅ G − y` via `κ₂`.
  So `K₁` shares the four cards at `u, t u, y, t y` with `G`: no argument that uses only those
  cards' normal forms can close a residual pair. A third orbit or a global (H1 / all-cards)
  input is required. Smallest residual shape: `J₁ = {y, t y}`, `J₂ = {u, t u}` (twist on the
  single block `i × j`, a 2-switch on `{u, t u, y, t y}`), with `κ₁ A_u = A_u Δ {y, t y}` and
  `κ₂ A_y = A_y Δ {u, t u}`.

## Files

- Draft: `lean/Recon/Scratch/r52/r52_card.lean` (476 lines, sha256 `e05acf3f…de88`), generated
  from `body.lean.txt` by substituting the long step names and `class_text.txt`.
  Byte-identical archive: `r52_card.lean.txt` (`cmp`). 0 `sorry`.
- Statement probe: `lean/Recon/Scratch/r52/r52_stmt_probe.lean` (archive
  `r52_stmt_probe.lean.txt`): `Recon.ClassReconstructible (fun n G => <class_text>)` elaborates
  with `import Recon.Basic` only, in `namespace Recon.Statements`, `open SimpleGraph`.
  Statement only.
- Command: `cd lean && borg schedule run --label r52 -- lake env lean Recon/Scratch/r52/r52_card.lean`
  (and the same for the probe). Both exit 0, no errors, no warnings; output in `compile.log`.
  All 15 `#print axioms` lines: `propext, Classical.choice, Quot.sound`.
- Imports beyond Mathlib: `Recon.Checked.L_found_pinned_parity_reconstruction`
  (`alignedTwist`, `pairIso`, `pinOfCard`, `isoOfGlobalCut`, `reconstructibleOfAligned`; via it
  `L_found_pinned_normal_form` (theorem, `apexMatch`, `apexJ`) and
  `L_found_pair_deletion_descent` (theorem part b, `O`, `atO`, `U`, `V`, `Tw`, `ot`, `memU`)),
  `Recon.Checked.L_…__r__h` (`cut_of_flag`, `apexMatch_symm`, `RigidAt`, `glue_aux`, `MOff`),
  `Recon.Checked.L_…no_rigid_connected__p` (`real_of_integral`), and three trusted statement
  modules (`S_…__r__x__rest`, its E-twin, `S_…__r__x__pin_x`) for the consumers only.
  `desk.py status` in the working tree: `__h`, `__p`, `__pin_x` are `checked`; `__rest` is
  `frozen`. Status on `origin/main` (`f01381a`) not separately re-verified.

## Compiled declarations (namespace `Recon.Scratch.R52`; whole proofs unless marked)

```lean
abbrev InL, Obs, JConst, PinAt, Compat, YCond, NoObs, ResidualPair      -- Props on (G, t, v, …)
theorem apexJ_inL (ht) (hg) (v) (Q) (S) : InL G t v (fun x => apexJ G v Q S x.val)
theorem cut_of_const (ht) (hg) (qs) (qm) (v) (S) (hS : <off-cut at v>) (hc : JConst …) : ∃ S2, <global cut>
theorem twist_inv
theorem compat_of_offcuts (ht) (hg) (qs) (u y) (hne) (S S₂) (hS) (hS₂) :
    Compat G t u y (fun x => apexJ G u Q S x.val) (fun x => apexJ G y Q S₂ x.val)
theorem two_card_cut (ht) (hg) (hspan) (qs) (qm) (tw) (cards) (u) (hu) (qa : RigidAt t G (atO t u))
    (f : Recon.card K u ≃g Recon.card G u) (hf : (f ⟨t u, hu⟩).val = t u) (hY : YCond G t u) :
    ∃ S, ∀ x y, Q (atO t x) (atO t y) ↔ apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S)
def IntH1, PinObsY, PinObsYS
theorem pinObsY_reconstructible : Recon.ClassReconstructible PinObsY
theorem pinObsYS_iff (n) (G) : PinObsYS n G ↔ PinObsY n G
theorem pinObsYS_reconstructible : Recon.ClassReconstructible PinObsYS
theorem yCond_of_noObs, yCond_of_full, not_compat_of_link, yCond_of_link, yCond_of_two_pin
theorem pinObsYS_of_pinX : ∃ P, (S_…__r__x__pin_x = ClassReconstructible P) ∧ ∀ n G, P n G → PinObsYS n G
def PinResidual; def S_pin_residual : Prop        -- OPEN, statement only
theorem pinObsY_or_residual … : YCond G t u ∨ ResidualPair G t u y
theorem split_pinObsYS (P) : ClassReconstructible (fun n G => P n G ∧ ¬ PinObsYS n G) → ClassReconstructible P
theorem rest_of_rest_pinObsYS : ∃ P, (S_…__r__x__rest = ClassReconstructible P) ∧
    (ClassReconstructible (fun n G => P n G ∧ ¬ PinObsYS n G) → S_…__r__x__rest)
theorem rest_of_rest_pinObsYS_E   -- same for the E-cyc twin leaf
```

## NOT compiled / not done

- `S_pin_residual`: open def. No proof, no refutation.
- The hand remark on shared cards in a residual pair (construction of `K₁`, the sheet swap and
  the two card maps).
- Non-emptiness of `PinObsY ∖ (PinX ∪ RigidHub)` and of `PinObsY ∩ R__x__rest`: unknown; no
  enumeration was run.
- No reduction bundle, no `check-reduction --dry`. The consumers find the leaf class text by
  unification (`rfl`); a bundle must paste the leaf text verbatim and append
  `∧ ¬ <class_text.txt>` for the remainder child, as round 51 did with its generator. Child 1
  would be `Recon.ClassReconstructible (fun n G => <class_text.txt>)` (the probe).
- Gate hygiene for a child-1 L-file: drop `#print`, avoid the forbidden word in comments
  (the word for a Lean type-class appears in doc comments here), move helpers into the gate
  namespace, drop the trusted-statement imports of the consumers.

## Transfer check (tournaments, 3-uniform hypergraphs, infinite graphs)

- New steps (`compat_of_offcuts`, `cut_of_const`, `not_compat_of_link`, the `yCond_*` lemmas)
  are F2 cut-space logic on the matching graph. They hold verbatim wherever two off-orbit cut
  witnesses exist, so they carry no reconstruction content and decide nothing alone.
- All reconstruction content is in the checked inputs: `alignedTwist` (real H1, symmetric
  adjacency matrix, card row counts), descent (a)/(b) (`orbit_sep`, finite quotient rigidity),
  `pinOfCard` (p2), pinned normal form (`oddCorrection`: finite group). Tournaments /
  hypergraphs: the twist `K.Adj x y ↔ G.Adj x (t y)` and `apexMatch` need a symmetric binary
  adjacency; nothing new here touches that. Infinite graphs: odd order of `κ` and the finite
  quotient are used inside the checked inputs only. No claim is made that the hypotheses hold
  or fail in those settings.

## Next obligation

Close or refute a `ResidualPair` with a THIRD input. Exact Lean target (text in the draft):

```lean
def S_pin_residual : Prop := Recon.ClassReconstructible PinResidual
```

First smaller lemma to try (fully quantified, in the abbreviations of the draft): for
`G, t` (involutive automorphism, real H1), `Q` symmetric matching twist with `Tw`, all cards
aligned, `u, y` moved in distinct orbits, `RigidAt` at both, and `Q` equal to the single block
`{atO t u, atO t y}` (so `J₁ = {y, t y}`, `J₂ = {u, t u}`): show that `Q` is a global cut
`∃ S, ∀ x y, Q (atO t x) (atO t y) ↔ apexMatch t G x y ∧ ¬ (atO t x ∈ S ↔ atO t y ∈ S)`
(equivalently: the matching edge `{i, j}` is a bridge of the matching graph; a single-block
twist on a bridge IS a cut and is card-aligned, so the claim `¬ apexMatch t G u y` would be
false). Inputs available: the cards at vertices `z` outside the four, where `K − z` and
`G − z` differ by the same 2-switch. Candidate statement only; not tested, not compiled.
