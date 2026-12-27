# Round 70 handoff, line MOVED (the card at a moved vertex)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifacts in Scratch and paper remarks marked **derived**. `<R>` = this step directory;
leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-27.

Setting: integral H1 for `τ`, `K` identically card-aligned with `G` (so `τ ∈ Aut K`,
`pm_rows`), `u` moved, `u' = τ u` the *widow* of the card at `u`, `P = {u, u'}`.

## 0. Verdict

- **Goal 1 (`moved_square`) compiles, but not in the shape asked.** The relation
  `φ_{τu} = τ φ_u τ` is free: `moved_square_free` (take `φ_{τu} := τ φ_u τ`). The non-trivial
  relation is *agreement off the pair*: a card map at `u` that fixes the widow and commutes with
  `τ` off `P` (`Intertwined`). `moved_square`: `Intertwined`, or one of three typed residuals
  (U) unpinned, (PO) pinned odd, (PE) pinned even. All three are statements about `G`, `τ` alone.
- **Goal 2: yes.** `moved_intertwine_iso`: an intertwining card map is an isomorphism `G → K`;
  both hypotheses of `pair_extend` follow from the card map at `u` and `τ ∈ Aut K`. This is
  Lemma E of `notes/literature/card_maps_beyond_counts.md` §3.1 (paper, round 16), now compiled.
  In the pinned odd case the map `e` commuting with `τ` is only a pair-card isomorphism; it
  extends iff an odd-order `δ ∈ Aut(G − P)` inverted by `τ` preserves `N(u')` (`moved_extend`).
  That does not follow from the card at `u` (`reattach_pair_cards`: the two cards at the pair
  accept every `ρ`).
- **Goal 3: no contradiction with a leaf clause; exact typed residual.** `moved_residual_all`
  (one `K`, every moved `u`): `¬WidowNamed ∨ ¬NoOddTwist ∨ ¬NoPairInv`. Polarity (§5): every
  leaf clause at a moved vertex is a negated rigidity statement, so the leaf *asserts* symmetry
  phenomena of exactly these kinds; none can be contradicted by producing one more.
- **New with H1 content:** `widow_ties` (closed-walk numbers and walk numbers of the widow in
  `K − u` and `G − u` agree at the identity, free tier, any aligned `K`) and the G-only pin
  `widow_pin`. Round 57 recorded this tie numerically on two graphs, "no proof claimed".
- **New form of the blocker:** `K` eliminated. `po_normal_form`, `iso_or_pairInv_of_targets`:
  ML at a moved vertex follows from two G-only re-attachment statements (`OddTwistTarget`,
  `MirrorTarget`; two graphs sharing the card at `u`, the setting of Kocay's partial
  automorphisms) unless every moved pair-card has an extra involution. Both targets are instances
  of the conjecture (`*_of_rc`); they are not smaller than ML in strength.

## 1. What was tried before (novelty check, done before starting)

- **Round 41 τ-equivariance wall** (`r41/handoff.md`): ML needs one orbitwise card map; "for
  moved `x` the involution τ does not act on `V ∖ {x}`"; sub-case "fixed-point-free τ:
  `f(τx) = τx` is forced [for an orbitwise map] ... nothing in the class produces a card-level
  statement". `cut_of_orbitwise_card` compiled. No dihedral analysis at moved `x`.
- **`card_maps_beyond_counts.md` §3.1, §5** (round 16, paper): Lemma E; levers L1 (recognise the
  widow, then extend), L2/L3 (Kocay common supergraph, orbit chains), L4. None compiled.
- **Deep notebook `marking_survives` C2.6** (paper): widow pinned if its *card degree* is unique;
  then `τ' = gτg⁻¹ ∈ Aut(G − P)`. C2.2: under H1 every card map at a pair with an M-neighbour
  "tears a pair". `arf_card_sums` (c): `K − P ≅ G − u − w`, `w = φ(u')`.
- **Rounds 48–52** (compiled, all under quotient rigidity p1 at `orb(u)`): descent, checked
  `found_pinned_normal_form` (pinned card map ⇒ `S`, odd `κ` inverted by `τ`, `κA = AΔJ`),
  `pinned_of_p2`, `PinX`, `PinObsY`, `ResidualPair`. Round 51 hand remark: `G = X +_T A`,
  `K ≅ X +_{Tκ} A` (not compiled).
- **Round 57** `widow_fixed` (orbitwise at the hole pair ⇒ pinned); numeric remark on the widow.
- **Round 69**: dihedral trick at fixed `x` only; `pair_extend`, `pair_seed_blind`.
- **Not found anywhere:** the dihedral dichotomy at a moved vertex without p1; a proof of the
  widow walk tie; a walk-profile pin; the unpinned case as a typed statement; a `K`-free target.

## 2. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r70_moved.lean` (3624 lines, sha256 `887e6571…29a136e6`) =
  `r69_arena.lean` verbatim (lines 1–2579, `cmp` identical) + the round 70 part after the marker
  `ROUND 70 ADDITIONS` (namespace `Recon.Scratch.R70M`). Archives here: `r70_moved.lean.txt`,
  `part_r70_additions.lean.txt` (additions alone), `build.sh` (reassemble + compile).
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module (as r68/r69).
- Command: `cd lean && lake env lean Recon/Scratch/<R>/r70_moved.lean` → exit 0, 0 errors,
  18 warnings (16 inherited, 2 `push_neg` deprecations). Log: `compile.log`.
- Axioms: `r70_moved_axioms.lean.txt` = draft + 46 `#print axioms` lines (`axioms_tail.txt`);
  every report lists `propext, Classical.choice, Quot.sound` or a subset (`axioms.log`).
- Whole proofs compile. Statement-only items: the three candidate `def`s `MovedTransportTarget`,
  `OddTwistTarget`, `MirrorTarget` (truth unknown). No placeholder. Not gate-shaped (docstrings,
  one double-quoted phrase in a comment, `def`s).
- Process note: trusted files were read with the Read tool (walk_diag head, two statement
  modules, `Basic.lean` lines 1–75) and `desk.py status`; dependency signatures came from a
  temporary `#check` probe file in Scratch (deleted). Bash touched `Checked/` only for `ls`/`wc`.

## 3. Compiled names (namespace `R70M`)

Structure, no H1 beyond `τ ∈ Aut K`:
- `isoOff_conj`, **`moved_square_free`**.
- **`moved_mirror`**: for any card map `Φ` at `u`, `v := Φ⁻¹(τu) ≠ u`, `τ' := Φ⁻¹τΦ` is an
  involution swapping `u, v`, an automorphism of the 2-card `G − {u, v}`, and
  `K.Adj u (Φ z) ↔ G.Adj v (τ' z)`: `K` is `G − u` with `u` re-attached as the `τ'`-mirror of `v`.
  `mirror_types` (H1: `Φ` carries unsigned `τ'`-types to unsigned `τ`-types), `mirror_iso`.
- `IsoOff2` with `isoOff2_{ne,mul,inv,one,pow}`, `isoOff2_of_pinned`; `offPair τ u`
  (`τ * swap u (τ u)`) with `offPair_{u,u',of_ne,sq,isoOff2}`.
- **`moved_pinned_dichotomy`** (pinned `Φ`, no rigidity): (odd) `e = Φ δ⁻¹`, `IsoOff2 G K u (τu) e`,
  `e` commutes with `τ` everywhere, `δ ∈ Aut(G − P)` of odd order with `τ δ τ = δ⁻¹` off `P`,
  `K.Adj (τu) (e z) ↔ G.Adj (τu) (δ⁻¹ z)`, `K.Adj u (e z) ↔ G.Adj u (δ z)`; or (even) an
  involution `ζ ≠ 1` of `G − P` commuting with `τ`, equal to `τ` off `P` only if `τ` is trivial
  off `P`.
- **`moved_extend`**, `Intertwined`, **`moved_intertwine_iso`**.

H1 content (checked `closed_tie`, `pm_rows`, `sym_part`):
- `del_pow_col`, `step_split`, **`first_hit`** (walks from `a ≠ u`: avoid `u`, or first visit),
  `hit_unique`, `hit_tie`, `widow_core`, `widow_core_sum` (matrix level: the 2×2 block of every
  power on `{u, a}` and the row sums determine the closed-walk and walk numbers of `a` in the
  deletion).
- **`widow_ties`**:
  ```lean
  theorem widow_ties (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      [DecidableRel K.Adj] (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
      (g : ∀ x, Recon.card G x ≃g Recon.card K x) (u : Fin n) (hu : τ u ≠ u) (k : ℕ) :
      ((del (K.adjMatrix ℤ) u) ^ k) (τ u) (τ u) = ((del (G.adjMatrix ℤ) u) ^ k) (τ u) (τ u) ∧
      ∑ b, ((del (K.adjMatrix ℤ) u) ^ k) (τ u) b = ∑ b, ((del (G.adjMatrix ℤ) u) ^ k) (τ u) b
  ```
- `WidowTwin G τ u v` (v has the closed-walk and walk numbers of `τu` in `G − u`),
  `isoOff_sub`, **`widow_twin`** (for every card map `Φ`, `Φ⁻¹(τu)` is a walk twin),
  `WidowNamed G τ u`, **`widow_pin`** (walk-named widow ⇒ every card map at `u` is pinned).
  Contains the card-degree pin of C2.6(a) (`k = 1` walk number) and needs no p1, no pair-card.

Dichotomy and residual:
- `eq_of_trivial_off`; **`moved_square`** (`Intertwined ∨ U ∨ PO ∨ PE`); **`moved_residual`**
  (`K ≇ G`):
  - (U) `∃ v τ' Φ`, `v ∉ {u, τu}`, `WidowTwin G τ u v`, `τ'` involution with `τ' u = v`,
    automorphism of `G − {u, v}`; `Φ u = u`, `Φ v = τu`, `Φ τ' = τ Φ`, `Φ` carries unsigned
    `τ'`-types to `τ`-types; and `u` is not attached as the `τ'`-mirror of `v`.
  - (PO) `∃ e δ` fixing `u, τu`: `e` commutes with `τ`, preserves unsigned types off `P`;
    `IsoOff2 G G u (τu) δ`, `Odd (orderOf δ)`, `τ δ τ = δ⁻¹` off `P`; the unsigned type of
    `(G.Adj (τu) (δ⁻¹z), G.Adj u (δ z))` equals that of `(τu, e z)`; `∃ z ∉ P`,
    `¬ (G.Adj (τu) (δ⁻¹ z) ↔ G.Adj (τu) z)`.
  - (PE) `∃ ζ`, `IsoOff2 G G u (τu) ζ`, `ζ² = 1`, `ζ ≠ 1`, commutes with `τ` off `P`, `ζ ≠ τ`
    somewhere off `P`.
- `NoOddTwist`, `NoPairInv`, **`moved_named_iso`**, `MovedPinClass`,
  `movedPin_reconstructible : Recon.ClassReconstructible MovedPinClass` (a side class, the
  consumer of the trichotomy; **not proposed**, no member checked against the leaf),
  **`moved_residual_all`**.

Kocay form:
- `reattach G u N` (re-attach `u` to the set `N`), `reattach_off`, `reattach_at`,
  `reattach_iso`, `hypomorphic_of_iso`.
- **`po_normal_form`**: in the odd branch `K ≅ reattach G u (fun z => G.Adj u ((δ*δ) z))`.
  Equivalently (derived): `G = X +_τ A`, `K ≅ X +_σ A` with `X = G − P`, `A = N(u') ∖ P`,
  `σ = ρ⁻¹τ`, `ρ = δ²`; the compiled form of the round 51 hand remark, without p1.
- **`reattach_pair_cards`**: for every `ρ ∈ Aut(G − P)` the re-attachment has the cards of `G`
  at `u` (literally) and at `τu` (through `ρ⁻¹`). No oddness, no H1.
- `MovedTransportTarget` (def), `iso_of_movedTransportTarget`; `OddTwistTarget`, `MirrorTarget`
  (defs), **`iso_or_pairInv_of_targets`**, `oddTwistTarget_of_rc`, `mirrorTarget_of_rc`.

## 4. What the three goals returned

1. **`moved_square`.** The square `(G−u, G−τu, K−u, K−τu)` gives no automorphism for free: the
   composite `φ_u⁻¹ τ φ_{τu} τ` is trivial for the conjugate choice. The information is in one
   card map `Φ` and the involution `τ' = Φ⁻¹τΦ`, which lives on `G − {u, Φ⁻¹(τu)}`. Pinned
   (`Φ⁻¹(τu) = τu`): two involutions on the same pair-card, dihedral dichotomy as in round 69.
   Unpinned: a second "mirror centre" `v`; by `widow_twin` it is a walk twin of the widow.
2. **`moved_extend`.** Intertwined ⇒ `G ≅ K` (Lemma E). Pinned odd: exactly the `δ`-condition.
   Degrees and `pm_rows` give the type match in (PO) and no more.
3. **All moved `u`.** `moved_residual_all`. The alternatives at different `u` are coupled only
   through `K`: all re-attachments `reattach G u …` are isomorphic to one another (to `K`) and
   not to `G` (derived; one line from `po_normal_form`/`reattach_iso`, not compiled). The cards
   at `u` and `τu` carry the same information (`moved_square_free`).

## 5. Polarity against the leaf (read with `desk.py status`)

| Leaf conjunct at a moved `u` | Shape | Relation to the residual |
|---|---|---|
| `¬(H1 ∧ ∃u, rigidAt ∧ p2 ∧ p3)` (`__p`) | negated rigidity | where p1 ∧ p2 hold the leaf asserts an odd `κ` inverted by `τ` breaking degree parity; such a `κ` moves `N(τu)` (derived: `deg_G = deg_X + 1_A + 1_τA`), so it is a witness of `¬NoOddTwist G τ u` |
| `¬(… rigidAt ∧ p2 ∧ p3x)` (`pin_x`) | negated rigidity | asserts `κA = AΔJ`, `J ≠ ∅`: `¬NoOddTwist` again |
| `¬(… rigidAt ∧ chain)` (`__h`), `¬(… rigidAt ∧ p2 ∧ YCond)` | negated rigidity | no relation; both need p1 |
| p2 itself (`(G−u)−b ≅ (G−u)−τu → b = τu`) | appears only under `¬` | (U) gives `G−u−v ≅ K−P`; this refutes p2 only with `K−P ≅ G−P`, i.e. with p1 |
| positive conjuncts (connected, diameters ≤ 2, ∃ H1 τ, MG not acyclic) | positive | none mentions card symmetry |

So the family of symmetries is consistent with every clause; the leaf already asserts the (PO)
phenomenon wherever p1 ∧ p2 hold. No bridge exists in this direction (same verdict as round 41
part A: the clauses are free for a counterexample).

## 6. Exact blocker and next obligation

For a non-cut aligned twist, at every moved `u` one of (U), (PO), (PE). In G-only form
(statement only, both elaborate in the draft):

```lean
def OddTwistTarget : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n),
  H1 G τ → ∀ u : Fin n, τ u ≠ u → ∀ ρ : Equiv.Perm (Fin n), IsoOff2 G G u (τ u) ρ →
  Odd (orderOf ρ) → (∀ z, z ≠ u → z ≠ τ u → τ (ρ (τ z)) = ρ⁻¹ z) →
  Recon.Hypomorphic G (reattach G u (fun z => G.Adj u (ρ z))) →
  Nonempty (G ≃g reattach G u (fun z => G.Adj u (ρ z)))
```

`MirrorTarget` is the same with `(v, τ')` (walk twin, mirror involution of `G − {u, v}`) and
`N z := (z = v ∧ G.Adj u (τ u)) ∨ (z ≠ v ∧ G.Adj v (τ' z))`. Consumer (compiled):
`iso_or_pairInv_of_targets : OddTwistTarget → MirrorTarget → … → Nonempty (G ≃g K) ∨ (PE at u)`.

- These are ML restricted to its two moved-card shapes; `*_of_rc` shows they cannot be refuted
  below a counterexample. Their value is the form: no `K`, no `Q`, one explicit partial symmetry
  (`ρ` of odd order in a dihedral group `⟨τ, ρ⟩ ≤ Aut(G − P)`, or a second mirror `τ'`), and by
  `reattach_pair_cards` the hypothesis bites only at cards off the pair. This is the input shape
  of Kocay 1984 (Lemma 1.5, Theorems 2.3/3.1: edge orbits of the partial automorphism; levers
  L2/L3 of `card_maps_beyond_counts.md`), which no round has applied to a typed instance.
- First smaller obligation I would try (candidate, not tested): in `OddTwistTarget` with `ρ` of
  prime order and one card map at a vertex `z ∉ P` given as a permutation `f` (`IsoOff` between
  `G` and the re-attachment at `z ↦ z'`), show that `⟨ρ, f⟩` has an edge orbit containing both
  `u z₁` and `u (ρ z₁)` for some `z₁ ∈ N(u)`. This is an analogy with Kocay's Theorem 2.3, whose
  own hypotheses (near-regular graphs, neighbourhood recognised by degree) do not hold here;
  applicability is UNVERIFIED. No Lean statement yet.
- (PE) and (U) are G-only side conditions when split off; splitting on them would be one more
  unconsumed side class (same warning as round 69 case (B)).

## 7. Flaw checks done

- No hypothesis asserts a conclusion: the residual theorems take H1, alignment, `τ u ≠ u`
  (and `K ≇ G`); `widow_ties` takes H1 and alignment only.
- `Intertwined` is not vacuous and not automatic: `moved_square_free` shows the weaker relation
  is automatic, `moved_intertwine_iso` shows the stronger one forces `G ≅ K`.
- `WidowTwin` uses the deleted matrix with `u` kept as a zero row/column (as `FixedWalkRecog`);
  `WidowNamed` quantifies over `v ≠ u` only, so the dummy index is harmless.
- (PE) excludes `ζ = τ` off the pair by `eq_of_trivial_off` (then `K = G`).
- `OddTwistTarget` at `ρ = 1` is the trivial instance (`reattach` returns `G`); both targets
  follow from the conjecture.
- No calibration was run: no graph satisfying the leaf's "not pure degree class" conjunct is
  known, and searches were excluded. Whether `MovedPinClass` meets the leaf, and whether
  `WidowNamed` holds or fails on leaf graphs, is **unknown**.
- Tournaments, hypergraphs, infinite trees: the structural part (`moved_mirror`, the dihedral
  dichotomy, `reattach_*`) is transport of structure and would hold wherever a common involutive
  automorphism exists, so it decides nothing alone. A tournament has no involutive automorphism
  moving a vertex. The H1 content (`widow_ties`) rests on the checked Hagos tie and symmetric
  adjacency; the dihedral step needs a finite group (odd/even order).
