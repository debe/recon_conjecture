# Round 51 handoff: the pinned sub-case of `StarNormal` (R = `…__h1_cyclic__no_rigid_connected__r`, X = `R__x`)

Status: **nothing checked, nothing submitted, no gate command, no desk/git/borg write.** Every
item below is a local compiler artifact (Scratch) or is marked as a hand remark / open def.

## Outcome: A for the weakened p3, B for "p3 dropped", C not found

1. **A (compiled, all n).** The remark-3 weakening of round 50 is correct, and a still weaker
   hypothesis suffices. In the pair deletion `X = G − u − t u` write `T = t|X`, `A = N(t u) ∩ X`,
   `L` = vertices of `X` adjacent to exactly one of `u`, `t u`.
   - p3 (checked `…__p`): every odd-order `κ ∈ Aut X` inverted by `T` preserves `G`-degree parity.
   - **p3w** (`OrbitCount`): for every such `κ` and every `x`, the number of `k < orderOf κ` with
     `κ^k x ∈ L` is not a positive even number.
   - **p3x** (`NoObstruction`): no such `κ` satisfies `κ A = A Δ J` for a non-empty
     `T`-invariant `J ⊆ L`.

   Compiled: p3 ⇒ p3w ⇒ p3x, and p1 ∧ p2 ∧ p3x (integral H1) is reconstructible:
   `pinX_reconstructible : Recon.ClassReconstructible PinX`, with `Pin ⊆ PinW ⊆ PinX`
   (`Pin` = verbatim class text of the checked `…__p`). `StarNormalPinnedX` / `StarNormalPinnedW`
   (= `StarNormalPinned` + p3x / p3w) compile as theorems.
   Consumer at the leaf, compiled against the trusted statement module of X:
   `x_of_rest_pinX : ClassReconstructible (fun n G => <X class text, verbatim> ∧ ¬ PinX n G) → S_…__r__x`
   (same for `PinW`). So `PinX` can become a reduction child of X; the other child is
   "X ∧ ¬PinX".
2. **B (compiled).** p2 is exactly what buys the pin: `pinned_of_p2` — under the `StarNormal`
   hypotheses and p2 at `u`, EVERY card isomorphism `K − u ≃g G − u` fixes `t u`. The remaining
   blocker for "p3 dropped" is a compiled def with a compiled equivalence:
   `starNormalPinned_iff_obs : StarNormalPinned ↔ StarNormalPinnedObs`, where
   `StarNormalPinnedObs` is `StarNormalPinned` restricted to triples `(G, t, u)` with
   `¬ NoObstruction G t u`. `StarNormalPinned` itself (p3 dropped entirely) is **open**; it is a
   def, not a theorem.
3. **C: no flaw found in remark 3.** `agree_invariant` (the agreeing set `L ∖ J` is
   `κ`-invariant) and `orbit_even` (`J` meets every `κ`-period in an even number of points; no
   oddness needed) compile.

### Honesty about the new defs

- `PinW`, `PinX` are conditions on `(G, τ, u)` only (automorphisms of `G − u − τu` and the
  attachment of `τu`); they mention no `K`, no deck, no reconstructibility. They are **not**
  class statements in disguise. But `NoObstruction` is by construction the weakest hypothesis
  under which the checked pinned normal form alone forces the cut: it is the normal form's
  output `(κ, J)` with "J = ∅" demanded. It uses the card at `u` only. So `PinX` is the ceiling
  of the one-card argument: the checked normal form plus an F2 telescoping count, nothing more.
- `StarNormalPinned` and `StarNormalPinnedObs` **are** relativised class statements (cf.
  `cutAll_iff`): `StarNormalPinned` is implied by `ClassReconstructible OneRigidR` and (via
  `pinned_of_p2`; chain not compiled) would give reconstructibility of real-H1 ∧ p1 ∧ p2.
  The equivalence in B only removes the part closed by A; it does not make the rest smaller in
  logical strength.
- Strictness `Pin ⊊ PinW ⊊ PinX` is **unknown** (no witness; no enumeration was run).
  Whether `PinX` meets X at all is unknown (no member of X is known). Inside X the conjunct
  ¬`Pin` holds, so `X ∩ PinX` = graphs of X with some `(τ, u)` satisfying p1, p2, p3x and
  failing p3.
- Not closed: X ∩ {p1, p2, obstruction}. The ideal sub-class X ∩ OneRigid ∩ {p2 at u}
  ("only p3 fails") is **not** closed as a whole.

## Files

- Draft: `lean/Recon/Scratch/r51/r51_pin.lean` (629 lines, sha256 `53c1c92c…ee5a`), generated
  by `gen.py.txt` from `body.lean.txt` (the generator inlines the long class texts and copies
  the X class text verbatim from the trusted statement file of X).
  Byte-identical archive: `r51_pin.lean.txt` (checked with `cmp`).
- Command: `cd lean && borg schedule run --label r51 -- lake env lean Recon/Scratch/r51/r51_pin.lean`.
  Exit 0, no errors, no warnings; output in `compile.log`. **0 `sorry`.** All 17
  `#print axioms` lines: `propext, Classical.choice, Quot.sound`.
- Imports beyond Mathlib: `Recon.Checked.L_found_pinned_parity_reconstruction` (helpers
  `alignedTwist`, `pairIso`, `pinOfCard`, `isoOfGlobalCut`, `reconstructibleOfAligned`; via it
  `L_found_pinned_degree_parity_cut` (`degreeSplit`, `fullCut`), `L_found_pinned_normal_form`
  (the theorem, `apexMatch`, `apexJ`), `L_found_pair_deletion_descent` (`O`, `atO`, `U`, `V`,
  `D`, `block`, `aut`, `invU`, `ot`, `Tw`)), `Recon.Checked.L_…no_rigid_connected__p`
  (`real_of_integral`), and the trusted statement module `S_…__r__x` (only for the two
  `x_of_rest_*` consumers). `desk.py status` in the working tree: the four `found_*` steps and
  `…__p` are `checked`, `…__r__x` is `frozen`; status on `origin/main` was confirmed by the
  round-50 review, not re-verified by me.

## Compiled declarations (namespace `Recon.Scratch.R51`; whole proofs unless marked)

```lean
lemma ncard_lt_filter (N) (P) [DecidablePred P] :
    {k | k < N ∧ P k}.ncard = ((Finset.range N).filter P).card
lemma agree_invariant (κ : Xg ≃g Xg) (T) (A J) (hInv : ∀ x, κ (T (κ x)) = T x) (hJT) (hJS)
    (hAttach : ∀ x, A (κ.symm x) ↔ ¬ (A x ↔ J x)) (x) :
    ((¬ (A (κ.symm x) ↔ A (T (κ.symm x)))) ∧ ¬ J (κ.symm x)) ↔ ((¬ (A x ↔ A (T x))) ∧ ¬ J x)
lemma orbit_even_aux
lemma orbit_even (κ) (A J) (hAttach) (x) :
    Even ((Finset.range (orderOf κ⁻¹)).filter (fun k => J ((κ⁻¹ ^ k) x))).card
lemma no_jump_of_orbit_count (κ) (T) (A J) (hOdd) (hInv) (hJT) (hJS) (hAttach)
    (hW : <orbit count never positive even>) : ∀ x, ¬ J x
def NoObstruction (G) (t) (u) : Prop        -- p3x, Scratch abbreviations
def OrbitCount (G) (t) (u) : Prop           -- p3w, Scratch abbreviations
theorem noObstruction_of_orbitCount (ht) (hg) (u) : OrbitCount G t u → NoObstruction G t u
theorem orbitCount_of_degreeParity (ht) (hg) (u) (hu) (dp : <p3>) : OrbitCount G t u
def S_pinned_no_obstruction_cut : Prop      -- = S_found_pinned_degree_parity_cut with p3 → p3x
theorem pinned_no_obstruction_cut : S_pinned_no_obstruction_cut
def S_pinned_orbit_parity_cut : Prop        -- … with p3 → p3w
theorem pinned_orbit_parity_cut : S_pinned_orbit_parity_cut
def S_pinned_no_obstruction_reconstruction : Prop   -- = S_found_pinned_parity_reconstruction, p3 → p3x
theorem pinned_no_obstruction_reconstruction : S_pinned_no_obstruction_reconstruction
def S_pinned_orbit_parity_reconstruction : Prop     -- … with p3 → p3w
theorem pinned_orbit_parity_reconstruction : S_pinned_orbit_parity_reconstruction
def Pin, PinW, PinX : (n : ℕ) → SimpleGraph (Fin n) → Prop   -- statement style, integral H1
theorem pinX_reconstructible : Recon.ClassReconstructible PinX
theorem pinW_reconstructible : Recon.ClassReconstructible PinW
theorem pinX_of_pinW (n) (G) : PinW n G → PinX n G
theorem pinW_of_pin (n) (G) : Pin n G → PinW n G
theorem split_pinX (P) :
    Recon.ClassReconstructible (fun n G => P n G ∧ ¬ PinX n G) → Recon.ClassReconstructible P
theorem split_pinW (P) : … PinW …
theorem x_of_rest_pinX :
    Recon.ClassReconstructible (fun n G => (<X class text>) ∧ ¬ PinX n G) → Recon.Statements.S_…__r__x
theorem x_of_rest_pinW : … PinW …
theorem pinned_of_p2 (hn) (ht) (hg) (hspan) (qs) (qm) (tw) (cards) (u) (hu)
    (qa : RigidAt t G (atO t u)) (p2 : …) (f : Recon.card K u ≃g Recon.card G u) :
    (f ⟨t u, hu⟩).val = t u
def StarNormalPinned : Prop       -- OPEN, statement only (p3 dropped)
def StarNormalPinnedObs : Prop    -- OPEN, statement only (… ∧ ¬ NoObstruction G t u)
def StarNormalPinnedX : Prop      -- StarNormalPinned + NoObstruction G t u
def StarNormalPinnedW : Prop      -- StarNormalPinned + OrbitCount G t u
theorem star_const_of_cut (ht) (hcut) (hsupp) (mx) (my) (hr) :
    (Q (atO t u) (atO t x) ↔ Q (atO t u) (atO t y))
theorem starNormalPinnedX : StarNormalPinnedX
theorem starNormalPinnedW : StarNormalPinnedW
theorem starNormalPinnedX_of_starNormalPinned : StarNormalPinned → StarNormalPinnedX
theorem starNormalPinned_iff_obs : StarNormalPinned ↔ StarNormalPinnedObs
```

The new conjunct, exactly as inlined in `PinX` (it replaces the p3 conjunct of `…__p`; `X`, `U`,
`u`, `τ` as in that statement):

```lean
(∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) →
  ∀ J : ↥(U : Set (Fin n)) → Prop, (∀ x y : ↥(U : Set (Fin n)), τ x.val = y.val → (J x ↔ J y)) →
  (∀ x : ↥(U : Set (Fin n)), J x → ¬ (G.Adj u x.val ↔ G.Adj (τ u) x.val)) →
  (∀ x : ↥(U : Set (Fin n)), G.Adj (τ u) (κ.symm x).val ↔ ¬ (G.Adj (τ u) x.val ↔ J x)) →
  ∀ x : ↥(U : Set (Fin n)), ¬ J x)
```

and in `PinW`:

```lean
(∀ κ : X ≃g X, Odd (orderOf κ) → (∀ x y : ↥(U : Set _), τ (κ x).val = y.val → (κ y).val = τ x.val) →
  ∀ (x : ↥(U : Set (Fin n))) (m : ℕ), {k : ℕ | k < orderOf κ ∧
    ¬ (G.Adj u ((κ ^ k) x).val ↔ G.Adj (τ u) ((κ ^ k) x).val)}.ncard ≠ 2 * (m + 1))
```

`Set.ncard` is used so the text does not depend on a decidability instance. The count runs
over one period `k < orderOf κ`; it equals `|orbit ∩ L|` times the odd number
`orderOf κ / |orbit|`, so "positive even" means the same for both (hand remark, not compiled,
not needed).

## NOT compiled

- `StarNormalPinned`, `StarNormalPinnedObs`: open defs. No proof, no refutation.
- Sharpness of p3x (hand remark): if `NoObstruction` fails with witness `(κ, J)`, the star twist
  `K_J` (toggle `u`, `t u` on `J`) has the pinned card isomorphism `κ⁻¹ ∪ {t u ↦ t u}` from
  `K_J − u` to `G − u`. So on obstructed triples the card at `u` cannot decide alone; the other
  cards or H1 must be used. The construction of `K_J` and of that card map was not built.
- Hand remark on the obstructed case: on a `κ`-orbit meeting `J` one has `L = J` there and
  `a ∘ T = a ∘ κ⁻¹` (`a` = indicator of `A`), i.e. `A` is invariant there under the second
  involution `Tκ` (conjugate to `T` by `κ^((N+1)/2)`). So `G = X +_T A` and `K ≅ X +_{Tκ} A`
  are two pair extensions of the same `(X, A)` along conjugate involutions. Not compiled.
- p3 ⇔ "κ preserves L" (only ⇒ is used, via the checked `degreeSplit`).
- A consumer chain `StarNormalPinned → ClassReconstructible (real H1 ∧ p1 ∧ p2)`: not built
  (it needs the round-50 sheet-swap normalisation relativised to p2).
- Non-emptiness of `PinW ∖ Pin`, `PinX ∖ PinW`, `X ∩ PinX`: unknown.
- `PinX` as a reduction child: `x_of_rest_pinX` is the implication only; no bundle was written,
  no `check-reduction --dry` was run, and the child "X ∧ ¬PinX" must inline `PinX` verbatim.

## Transfer check (tournaments, 3-uniform hypergraphs, infinite graphs)

- The new steps (`agree_invariant`, `orbit_even`, `no_jump_of_orbit_count`,
  `star_const_of_cut`) are F2 bookkeeping along one period of `κ` and along `MOne`-walks. They
  would hold verbatim for tournaments or hypergraphs whenever a pinned normal form
  `κ A = A Δ J` is available, so they carry no reconstruction content and cannot decide
  anything alone. All reconstruction content stays in the checked inputs: `alignedTwist`
  (real H1 + the symmetric adjacency matrix + Kelly-type row counts), descent (b) / `pairIso`,
  `pinOfCard` (p2), and the pinned normal form (finite group, involution rigidity).
- Infinite graphs: `orbit_even` needs `κ^N = 1` (the telescoping sum closes only on a finite
  period) and `no_jump_of_orbit_count` needs `0 < orderOf κ`; the checked `oddRotation` needs a
  finite group. Nothing here survives for `κ` of infinite order.
- Tournaments (Stockmeyer) and hypergraphs (Kocay): the twist `K.Adj x y ↔ G.Adj x (t y)`,
  `apexMatch` and H1 use a symmetric binary adjacency throughout the checked inputs. The new
  step does not touch that. No claim is made that the hypotheses hold or fail there.

## Next obligation

`StarNormalPinnedObs` (text in the draft, `def StarNormalPinnedObs`): the pinned star case with
an explicit obstruction `(κ, J)`. Equivalent target after `pinned_of_p2`: reconstructibility of
real-H1 graphs with p1, p2 and `¬ NoObstruction`. The card at `u` is exhausted there (hand
remark above), so the first formal step is a statement that uses a SECOND card, e.g. the card
at a vertex `y ∈ J`, against the two-involution form `G = X +_T A`, `K ≅ X +_{Tκ} A`. No such
Lean statement exists yet. Independent of that, a reducer can submit `PinX` (or `PinW`) as a
child of X using `pinX_reconstructible` and `x_of_rest_pinX`, after inlining.
