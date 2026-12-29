# Round 81 handoff, line DICHOTOMY (two re-attachments linked by an isomorphism; opening O2)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message; no tracked
file edited.** Tags: **[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round;
**[script]** = script on explicit graphs; **derived** = my paper argument, unreviewed.
`<R>` = `notes/sketches/…__no_rigid_connected__r`. 2026-12-29.

Setting: `G` on `Fin n`. A *re-attachment* of `G` at `t` is a graph `Kt` that agrees with `G` off `t`
(`OffEq G Kt t`). For `t ≠ s`, re-attachments `Kt`, `Ks` and an isomorphism `θ : Kt → Ks` write
`x = θ t`, `y = θ⁻¹ s`.

## 0. Verdict

- **No contradiction and no shrinkage of a leaf.** The case analysis of task 1 compiles in full
  generality (`link_cases`, `pair_structure`), and no case gives `G ≅ K`. All three cases survive.
- **The surviving structure is typed (`PairResidual`) and fails the restatement check twice, both
  compiled:**
  1. `pairResidual_of_cardAuts`: it holds in every graph whose cards all have an automorphism
     moving the trace of the deleted vertex, with no hypomorph at all (A = C19⁵ − v is such a graph).
  2. `pairResidual_of_no_det`: it follows from "no pair of degree-associated cards determines `G`",
     which round 74 derived from the leaf conjunct C11 (`no_det_of_c11`, [local] r74). So every
     member of a leaf carrying C11 already has it.
- **O2 was worked before, under other names.** At a pair it is round 74's `TwoCardDet` /
  `phantom_two_card` (PC+, C11); case (B) is the mechanism of the checked class
  `unique_copy_gluing` (C4); at an orbit pair `(t, τt)` with the involutions it is round 70's
  `moved_square`; for the maps it is round 77's `comp_two`; for walks round 78's `two_card_pair`.
  New here: the symmetric general form, both exotic clauses at once, and three H1 rigidity
  statements (`h1_reattach_unique`, `h1_link_pin`, `h1_mirror`) that hold for any hypomorph without
  alignment.
- **Rung 2 as a class.** `LinkedNonTame G` (every vertex has a whole-map re-attachment `≇ G`, all
  pairwise isomorphic) is compiled between the rungs:
  `¬Reconstructible G ⟹ LinkedNonTame G ⟹ ¬WholeMoveTame G`. Its complement is a reconstructible
  class containing `WholeMoveTame` and every graph with a determining pair of non-isomorphic cards
  (`not_linked_of_twoCardDet`). Not proposed: nothing on a leaf supplies it (§5).
- **Task 2 (H1 involutions).** `h1_mirror` [local]: the involution of `K` pulled back to `Kt` either
  fixes `t` (then it is a card automorphism keeping the new neighbourhood) or swaps `t` with some
  `y`, is an automorphism of the 2-card `G − {t, y}`, and the new neighbourhood of `t` is the mirror
  of `N(y)`. Two such involutions act on the same 2-card only for `s = τt` pinned (round 70, cases
  PO / PE) or in a crossed configuration (§3). H1 bounds nothing about the order of the product.

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/r81_dichotomy/Dichotomy.lean` (8596 lines, sha256 `5fb296d1800f3080…`)
  = `lean/Recon/Scratch/<R>/r78_move.lean` verbatim (7888 lines, sha256 `a2682b528cda8989…`) + the
  round 81 part after the marker `ROUND 81 ADDITIONS` (line 7891; namespace `Recon.Scratch.R81D`,
  about 700 lines) + 33 `#print axioms` lines.
- Archive of the additions: `dichotomy/r81_add.lean.txt` (its first line is the private import
  `import R81Base.Move`; rebuild the draft with `(cat r78_move.lean; echo; tail -n +2 r81_add.lean.txt)`).
- Command: `cd lean && borg schedule run --label r81d -- lake env lean
  Recon/Scratch/r81_dichotomy/Dichotomy.lean` → exit 0, **0 errors**, 24 warnings (all at lines
  ≤ 4041, inherited), 0 `sorryAx`; 33 lines, each `[propext, Classical.choice, Quot.sound]` or
  `[propext, Quot.sound]`. Log: `dichotomy/compile.log`. Two false `example`s appended to a
  scratchpad copy were reported as errors.
- **Whole proofs compile.** Statement-only: the `def`s `IsIso`, `OffEq`, `LinkedNonTame`,
  `PairResidual`, `LinkResidual`, `TwoCardDet` (copy of r74's text), `Rung2Exact` (truth unknown).
  No placeholder. Not gate-shaped (`def`s, docstrings, `#print`).
- Imports: those of the base (`Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module,
  checked `walk_rigid_apex`). Declarations used by the new part: checked `H1` (through the base);
  scratch `reattach_off`, `wmGraph`, `WholeMove`, `WholeMoveTame`, `apex_of_wholeMove`,
  `whole_move_all`, `DeckMaps`, `CardMap`, `cardMap_of_card`, `cardIso_of_cardMap`,
  `cardmap_dg_total`, `dg`, `dg_sum`, `IsoOff`, `IsoOff2`, `h1_card_similar`, `h1_aut_fibre`,
  `hypo_h1`, `perm_apply_inv`, `inv_self`.
- Process: private `.olean` of the base under a scratchpad module root (`lean --root=…`, no
  symlinks; 4 s per compile of the additions, 20–35 s for the full file). The trusted
  `Basic.lean` and the `unique_copy_gluing` statement were read with shell `sed` (read-only; not
  blocked). No command was blocked.

## 2. Compiled statements (namespace `R81D`)

```lean
def IsIso (X Y : SimpleGraph (Fin n)) (θ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b, Y.Adj (θ a) (θ b) ↔ X.Adj a b
def OffEq (G K : SimpleGraph (Fin n)) (t : Fin n) : Prop :=
  ∀ a b, a ≠ t → b ≠ t → (K.Adj a b ↔ G.Adj a b)

-- A. no H1, no walks
theorem link_two_card (G Kt Ks) (t s) (hKt : OffEq G Kt t) (hKs : OffEq G Ks s) (θ)
    (h : IsIso Kt Ks θ) (a b) (ha : a ≠ t) (ha' : a ≠ θ⁻¹ s) (hb : b ≠ t) (hb' : b ≠ θ⁻¹ s) :
    G.Adj (θ a) (θ b) ↔ G.Adj a b
theorem link_trace_t … (hx : θ t ≠ s) (z) (hz' : z ≠ θ⁻¹ s) : G.Adj (θ t) (θ z) ↔ Kt.Adj t z
theorem link_trace_s … (hy : θ⁻¹ s ≠ t) (z) (hz : z ≠ t) : Ks.Adj s (θ z) ↔ G.Adj (θ⁻¹ s) z
theorem link_exotic (G Kt Ks) (t s) (hKt) (hKs) (θ) (h : IsIso Kt Ks θ) (hx : θ t ≠ s)
    (hdeg : (Kt.neighborSet t).ncard = (G.neighborSet t).ncard) (hne : Kt ≠ G) :
    ∃ z, z ≠ t ∧ z ≠ θ⁻¹ s ∧ ¬ (G.Adj (θ t) (θ z) ↔ G.Adj t z)
theorem pair_structure (G Kt Ks) (t s) (hKt) (hKs)
    (hdt : (Kt.neighborSet t).ncard = (G.neighborSet t).ncard)
    (hds : (Ks.neighborSet s).ncard = (G.neighborSet s).ncard) (hnt : Kt ≠ G) (hns : Ks ≠ G)
    (θ) (h : IsIso Kt Ks θ) :
    (θ t = s ∧ ∀ a b, a ≠ t → b ≠ t → (G.Adj (θ a) (θ b) ↔ G.Adj a b)) ∨                 -- (A)
    (t ≠ s ∧ IsoOff2 G G t s θ ∧ (∃ z, z ≠ t ∧ z ≠ s ∧ ¬ (G.Adj t (θ z) ↔ G.Adj t z)) ∧
        ∃ z, z ≠ t ∧ z ≠ s ∧ ¬ (G.Adj s (θ z) ↔ G.Adj s z)) ∨                            -- (B)
    (θ t ≠ s ∧ θ⁻¹ s ≠ t ∧ ¬ (θ t = t ∧ θ s = s) ∧                                        -- (C)
        (∀ a b, a ≠ t → a ≠ θ⁻¹ s → b ≠ t → b ≠ θ⁻¹ s → (G.Adj (θ a) (θ b) ↔ G.Adj a b)) ∧
        (∃ z, z ≠ t ∧ z ≠ θ⁻¹ s ∧ ¬ (G.Adj (θ t) (θ z) ↔ G.Adj t z)) ∧
        ∃ z, z ≠ t ∧ z ≠ θ⁻¹ s ∧ ¬ (G.Adj s (θ z) ↔ G.Adj (θ⁻¹ s) z))
-- B. restatement check
theorem tame_link (G) (t s) (γt γs) (ht : IsoOff G G t γt) (hs : IsoOff G G s γs) :
    OffEq G (G.comap γt) t ∧ OffEq G (G.comap γs) s ∧ IsIso (G.comap γt) G γt ∧
      IsIso (G.comap γt) (G.comap γs) (γs⁻¹ * γt) ∧ (γs⁻¹ * γt) t = γs⁻¹ t ∧
      (γs⁻¹ * γt)⁻¹ s = γt⁻¹ s
-- C. integral H1
theorem h1_link_caseA (G) (τ) (h1 : H1 G τ) (Kt Ks) (t s) (hKt) (hKs) (θ) (h : IsIso Kt Ks θ)
    (hx : θ t = s) : t = s ∨ t = τ s
theorem h1_reattach_unique (G K Kt Kt') (τK) (h1K : H1 K τK) (t) (hKt : OffEq G Kt t)
    (hKt' : OffEq G Kt' t) (φ φ') (hφ : IsIso Kt K φ) (hφ' : IsIso Kt' K φ') :
    ∃ γ : Equiv.Perm (Fin n), IsoOff G G t γ ∧ ∀ z, Kt'.Adj t z ↔ Kt.Adj t (γ z)
theorem h1_hypo_reattach_unique (hn : 3 ≤ n) (G K) (τ) (h1 : H1 G τ)
    (hyp : Recon.Hypomorphic G K) (t) (Kt Kt') (hKt) (hKt') (e : Kt ≃g K) (e' : Kt' ≃g K) :
    ∃ γ : Equiv.Perm (Fin n), IsoOff G G t γ ∧ ∀ z, Kt'.Adj t z ↔ Kt.Adj t (γ z)
theorem h1_mirror (G K Kt) (τK) (h1K : H1 K τK) (t) (hKt : OffEq G Kt t) (φ) (hφ : IsIso Kt K φ) :
    ∃ α : Equiv.Perm (Fin n), (∀ x, α (α x) = x) ∧ IsIso Kt Kt α ∧ α t = φ⁻¹ (τK (φ t)) ∧
      (α t = t → IsoOff G G t α ∧ ∀ z, Kt.Adj t (α z) ↔ Kt.Adj t z) ∧
      (α t ≠ t →
        (∀ a b, a ≠ t → a ≠ α t → b ≠ t → b ≠ α t → (G.Adj (α a) (α b) ↔ G.Adj a b)) ∧
        ∀ z, z ≠ α t → (Kt.Adj t z ↔ G.Adj (α t) (α z)))
theorem h1_link_pin (K Kt Ks) (τK) (h1K : H1 K τK) (φt φs θ) (hφt : IsIso Kt K φt)
    (hφs : IsIso Ks K φs) (h : IsIso Kt Ks θ) (x) :
    θ x = φs⁻¹ (φt x) ∨ θ x = φs⁻¹ (τK (φt x))
-- D. rung 2
def LinkedNonTame (G : SimpleGraph (Fin n)) : Prop :=
  ∃ π : Fin n → Equiv.Perm (Fin n), (∀ t, WholeMove G t (π t)) ∧
    (∀ t, ¬ Nonempty (G ≃g wmGraph G t (π t))) ∧
    ∀ t s, Nonempty (wmGraph G t (π t) ≃g wmGraph G s (π s))
theorem linkedNonTame_of_not_reconstructible (hn : 3 ≤ n) (G) (h : ¬ Recon.Reconstructible G) :
    LinkedNonTame G
theorem not_tame_of_linked (G) (h : LinkedNonTame G) : ¬ WholeMoveTame G
theorem linkFree_reconstructible (hn : 3 ≤ n) (G) (h : ¬ LinkedNonTame G) : Recon.Reconstructible G
theorem linked_structure (G) (t s) (πt πs) (hwt : WholeMove G t πt) (hws : WholeMove G s πs)
    (hnt : wmGraph G t πt ≠ G) (hns : wmGraph G s πs ≠ G) (θ)
    (h : IsIso (wmGraph G t πt) (wmGraph G s πs) θ) : <the three cases of pair_structure>
theorem h1_linked_structure … (h1 : H1 G τ) (hts : t ≠ s) (hts' : t ≠ τ s) … : <(B) ∨ (C)>
-- E, F. residual and ties
def PairResidual (G) : Prop := ∀ t s, t ≠ s → ∃ θ, <(A) ∨ (B) ∨ (C) of pair_structure>
theorem pairResidual_of_linked (G) (h : LinkedNonTame G) : PairResidual G
theorem pairResidual_of_cardAuts (G)
    (h : ∀ t, ∃ γ : Equiv.Perm (Fin n), IsoOff G G t γ ∧ G.comap γ ≠ G) : PairResidual G
theorem pairResidual_of_no_det (G) (h : ∀ u v, u ≠ v → ¬ TwoCardDet G u v) : PairResidual G
theorem not_linked_of_twoCardDet (G) (u v)
    (hsim : ¬ Nonempty (G.induce ({u}ᶜ : Set (Fin n)) ≃g G.induce ({v}ᶜ : Set (Fin n))))
    (h : TwoCardDet G u v) : ¬ LinkedNonTame G
theorem h1_not_linked_of_twoCardDet (G) (τ) (h1 : H1 G τ) (u v) (huv : u ≠ v) (huv' : u ≠ τ v)
    (h : TwoCardDet G u v) : ¬ LinkedNonTame G
def LinkResidual (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ¬ LinkedNonTame G
theorem classReconstructible_of_linkResidual (C) (h : LinkResidual C) : Recon.ClassReconstructible C
theorem linkResidual_tame : LinkResidual (fun _ G => WholeMoveTame G)
def Rung2Exact : Prop := ∀ n, 3 ≤ n → ∀ G τ, H1 G τ → LinkedNonTame G → ¬ Recon.Reconstructible G
```
Others: `isIso_nonempty`, `isIso_of_iso`, `isIso_inv`, `offEq_reattach`, `offEq_wmGraph`,
`offEq_eq`, `link_caseA`, `link_cases`, `pred_eq_of_off`, `tame_deg`, `comap_deg`,
`tame_link_exotic`, `reattach_unique_of_aut`, `reattach_aut_mirror`, `reattach_aut_fixed`,
`linkedNonTame_of_deck`, `wm_deg`.

## 3. Task 1: what `θ : Kt → Ks` does (all [local] unless tagged)

`θ` always restricts to an isomorphism of 2-cards of `G`, `G − {t, y} → G − {x, s}`
(`link_two_card`). It carries the **new** trace of `t` to the **old** trace of `x`, and the **old**
trace of `y` to the **new** trace of `s` (`link_trace_t/s`). Cases:

| Case | Condition | What `θ` is | Gives `G ≅ K`? |
|---|---|---|---|
| (A) | `θ t = s` | a card isomorphism `G − t → G − s` carrying new trace to new trace. Under H1: `s = τt` (`h1_link_caseA`). The swap `θ s = t` is a sub-case and adds only that `θ` is also an automorphism of `G − {t, s}`. | no. Always available at `(t, τt)`: take `Ks = τ(Kt)`, `θ = τ` (derived) |
| (B) | `θ` fixes `t`, `s` | an automorphism `ρ` of `G − {t, s}` with `N'(t) = ρ⁻¹N(t)`, `N'(s) = ρN(s)`; it keeps neither `N(t)` nor `N(s)` | no. This is the split form (r71/r72): `K ≅ G` iff `ρ ∈ Stab·Stab`; consumer is the checked `unique_copy_gluing` (negated on the leaves as C4) |
| (C) | otherwise | an isomorphism of two **different** pointed 2-cards carrying neither `N(t)` to `N(x)` nor `N(y)` to `N(s)` | no. This is a second copy of a 2-card with exotic traces: r74 `phantom_two_card`, r77 `comp_exotic` |

- "Exotic" is forced by one graph-specific step: `Kt ≠ G` with the same degree at `t` differs from
  `G` at two vertices at least, so off the hole `y` as well (`pred_eq_of_off`, `link_exotic`).
- **No case closes.** `G ≅ K` is equivalent to `Kt` being one of the tame re-attachments, and the
  link sees only `Kt`. Compiled form of this: `tame_link`, `pairResidual_of_cardAuts`.
- "All `t` together": the family is exactly the composite system of round 77 (`θ_st = π_s⁻¹π_t` in
  the aligned frame; derived). The degree-defect rows `δ_t` satisfy, summed over `t` at walk length
  1, `Σ_a deg(a)·(c(a) − deg(a)) = −Σ_t |N(t) ∖ N'(t)| < 0` with `c(a) = #{t : a ∈ N'(t)}`
  (derived from the orthogonality clause of r78 `wr_test_of_wholeMove` at walk length 1): the new
  attachments lean to lower degrees. It holds for tame families too.

## 4. Task 2: H1 (compiled statements; the interpretation is derived)

Let `K` be a hypomorph of the integral-H1 graph `G`; `K` is integral-H1 (`hypo_h1`, base).

- **Uniqueness.** The re-attachments of `G` at `t` isomorphic to `K` form **one orbit of
  `Aut(G − t)`** (`h1_hypo_reattach_unique`). Same for the copies of `G` itself.
- **Pinned link.** Every isomorphism `Kt → Ks` is `φs⁻¹ E φt` with `E` orbitwise for `τK`
  (`h1_link_pin`). So `x = θ t` is determined up to the involution of `Ks`, and the case of the pair
  `(t, s)` is an invariant of `(G, K)` up to card automorphisms.
- **Mirror form at every vertex** (`h1_mirror`; needs only an involutive automorphism of `K`, no
  alignment). With `α_t = φt⁻¹ τK φt`: either `α_t t = t` and `α_t ∈ Aut(G − t)` keeps `N'(t)`, or
  `y_t = α_t t ≠ t`, `α_t ∈ Aut(G − {t, y_t})` and `N'(t) = α_t N(y_t)` off the pair. Round 70's
  `moved_square` is this at an aligned `K` with the split into unpinned (U: `y_t ≠ τt`) and pinned
  (PO / PE: `y_t = τt`). Derived: `α_t t = t` iff `τ t = t`.
- **Do two involutions meet on one 2-card?** (derived) `α_t` lives on `G − {t, y_t}`, `α_s` on
  `G − {s, y_s}`. Both act on `G − {s, t}` iff `y_t = s` and `y_s = t`. Then either `s = τt`
  (pinned; with `Ks = τ(Kt)` the group is dihedral `⟨τ, α_t⟩`, `ρ = τα_t` is the split automorphism
  of case (B), and r70 has the odd / even split), or `s ≠ τt` with `π_t s = τt`, `π_s t = τs`
  (crossed; not excluded, not seen in the tame families of §6).
- **Where H1's walk separation meets `ρ`** (derived). If `ρ^k` keeps `N(t)` it keeps `N(τt)`,
  extends to an automorphism of `G` (`twoCard_aut_ext`, r75), is orbitwise (`aut_orbit`), so
  `ρ^{2k} = 1`. So `⟨ρ²⟩` acts freely on the orbit of the trace `N(t)`; for odd order `m` the `m`
  graphs `G_{a,b} = (X; ρ^{a}A, τρ^{b}A)` (`A` the trace of `N(t)`, `ρ^j G_{a,b} = G_{a+j,b−j}`,
  the swap gives `G_{b,a}`) fall into classes indexed by `a + b ∈ ℤ/m`, `G` in class 0 and `K` in
  class −1. Nothing bounds `m` and nothing identifies two classes. This is r71's odd branch.

## 5. Task 3: the residual and the restatement check

| Statement | Relation |
|---|---|
| `PairResidual G` | implied by rung 2 [local]; **also** holds with no hypomorph when cards are symmetric [local], and is implied by `∀ u ≠ v, ¬TwoCardDet G u v` [local], hence by C11 through r74 `no_det_of_c11`. No content on a leaf |
| `¬PairResidual G` | a reconstructible class, but inside "some pair is `TwoCardDet`" ⊆ PC+ (checked; `pcat_of_det`, r74). Already consumed by C11 |
| `LinkedNonTame G` (rung 2) | `¬Reconstructible ⟹ LinkedNonTame ⟹ ¬WholeMoveTame` [local]. Converse of the first arrow unknown (`Rung2Exact`, typed, open) |
| `LinkResidual C` | sufficient for `ClassReconstructible C` [local]; weaker to prove than r78's `C ⟹ WholeMoveTame` and than r74's "a `TwoCardDet` pair with non-isomorphic cards" [local]. **Not a reduction**: it may be false while `C` is reconstructible |
| uniqueness, pin, mirror (H1) | consequences of the hypothesis; they make the link canonical, they constrain nothing in `G` |

- Restatement check as the brief words it: restrict a global isomorphism `G ≅ K` to the cards.
  Then every `Kt` is tame, the link is `γs⁻¹γt` for card automorphisms, and all conclusions of §3
  hold (`tame_link`, `tame_link_exotic`). The trigger is automatic; the pair structure is a
  restatement of "the cards have symmetries or second copies".
- Why rung 2 does not obviously give rung 3 under H1 (derived): `Kt ≅ K` for all `t` gives
  `K − φt(t) ≅ G − t`, and `φt(t) = φ_{τt}(τt)` is possible (case (A)). A second vertex of `Kt` with
  card `≅ G − t` must be `y = π_t⁻¹(τt)` by profiles, and `Kt − y ≅ G − t` is a card isomorphism
  that the walk system does not supply (the two cards are only cospectral with equal walk counts).

## 6. Task 4: tests and traps

Scripts in `dichotomy/` (explicit graphs only; exact integers; no search over graphs).

| Graph | `link_cases.py` (through whole-map re-attachments) | `pair_residual.py` (direct, 2-card isomorphisms only) |
|---|---|---|
| A = C19⁵ − v (n = 18) | every vertex has 1 or 3 non-identical re-attachments, all `≅ A`. One per vertex: 306 ordered pairs, all linked; 612 isomorphisms: **(A) 18, exactly at the τ-pairs; (B) 0; (C) 594**. 0 violations of (L1) and of both exotic clauses. Involution of `Kt` sends `t` to the residue `2t`, never `τt` (unpinned); mirror form holds | `PairResidual` holds at all 306 pairs: clause (A) at 18, (B) at 50, (C) at 306 |
| CE12 `KqIUVHqMSxHq` | only vertices 0, 1 have a non-identical re-attachment (both tame); 10 vertices have none. Pair (0, 1): 2 isomorphisms of case (A), 2 of case (C) | `PairResidual` **fails at 48 of 132** ordered pairs |
| P4 | all 4 vertices, tame; (A) 4, (B) 0, (C) 20 | holds |

- A satisfies everything the structure theorem asserts, with `K = A`. So no consequence of §3 can
  contradict anything on the positive conjuncts. A is off rung 2 only because its re-attachments
  are tame (r78), which the link does not see.
- CE12 is off rung 2 twice: by r78 (free vertices) and by `¬PairResidual` (walk-free). The second
  says only that CE12 has a `TwoCardDet` pair, i.e. is in PC+ (known, r76).
- The two evaluators are separately written and agree on A where they overlap. `link_cases.py A`
  takes 104 s (the 18 × C(17, 9) trace enumeration); the others under 6 s.
- Logs: `link_A.log`, `link_CE12.log`, `link_P4.log`, `pair_A.log`, `pair_CE12.log`, `pair_P4.log`.

Traps:
- **Tournaments / digraphs.** `link_two_card`, the trace lemmas, `link_cases`, `tame_link`,
  `reattach_unique_of_aut`, the mirror lemmas are signature-generic. The graph-specific step is
  `link_exotic` through `pred_eq_of_off`: it needs the degree of the re-attached vertex, and a card
  of a tournament does not give the score. In Stockmeyer's pairs the composite at `(k, k̄)` is the
  identity off the pair (r77 trap list, r14 `t1` §6): case (B) with `ρ = 1`, both traces kept, only
  the arc between the holes reversed. So (B) "keeps neither trace" fails there, as it must.
  `wm_deg`, `whole_move_all` and all H1 lemmas use symmetric matrices (base).
- **3-uniform hypergraphs.** (derived) A re-attachment at `t` is a link graph. `θ` controls the
  pairs off the hole `y`; the pairs through `y` are a whole vertex set, and one cardinality gives
  one equation. `pred_eq_of_off` has no analogue, so `θ` can keep both traces off the holes while
  `Kt ≠ G`: the difference sits in the triples through both holes.
- **Infinite graphs.** `pred_eq_of_off` is a finite count (`Set.ncard_lt_ncard`); `wm_deg` and the
  H1 lemmas are on `Fin n`.
- **n = 2.** `linkedNonTame_of_not_reconstructible` carries `3 ≤ n` (through `whole_move_all`) and
  needs it: K₂ is not reconstructible at n = 2, and a degree-preserving re-attachment on two
  vertices is the graph itself, so `LinkedNonTame K₂` fails (derived).
- **Vacuity / circularity.** `LinkedNonTame` is not known to be satisfiable (no graph on rung 1 is
  known); `PairResidual` is satisfiable (A, P4). No hypothesis asserts a conclusion.
  `LinkResidual`, `Rung2Exact` are Props, not theorems.

## 7. Earlier work this overlaps (grep of `notes/rounds`, `<R>/r70–r78`, statement files)

- r14 `t1.md`: composites as corank-2 partial automorphisms, cocycle; "no group".
- checked `unique_copy_gluing` (C4): case (B) with a unique 2-card copy and factorising `Aut`.
- r70 `moved_square`: the involution picture at `(u, τu)`; cases U / PO / PE.
- r74 `TwoCardDet`, `phantom_two_card`, `exotic_of_c11`, `phantom_of_c11`: one exotic 2-card
  isomorphism at every pair of a leaf member, with one trace condition.
- r77 `comp_two`, `comp_exotic`, `iso_iff_comp_one`; r78 `two_card_pair` (walk shadow).
- Not found before: both exotic clauses for arbitrary (non-aligned) isomorphisms; uniqueness of the
  re-attachment up to `Aut(G − t)`; the pin of `θ`; the mirror form at an arbitrary vertex for an
  arbitrary hypomorph; `LinkedNonTame` as a class; the implications to and from `TwoCardDet`.

## 8. Exact blocker and next obligation

- For each leaf body `C`, **open, truth unknown**: `LinkResidual C`, i.e.
  `∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ¬ LinkedNonTame G`. Consumer
  `classReconstructible_of_linkResidual` [local]. It is the weakest sufficient statement on record
  for this route (below r73/r78 `WholeMoveTame` and r74 "a `TwoCardDet` pair"), and it has the same
  wall: nothing on a leaf restricts 2-card isomorphisms.
- Typed calibration question, not attempted: `Rung2Exact` (does rung 2 with H1 give a hypomorph?).
  The missing step is one card isomorphism, §5 last item.
- No smaller missing lemma was found. The link `θ_st` carries no information about `G` beyond
  "2-cards have exotic copies or exotic automorphisms", which the leaf already asserts (C4, C11).
- Not recommended: proposing `¬LinkedNonTame` or `¬PairResidual` as side classes (first is not
  consumed, second is inside PC+); more case analysis of `θ_st`.

## 9. Files

- `lean/Recon/Scratch/r81_dichotomy/Dichotomy.lean`
- `notes/sketches/conj_kelly_ulam/r81/dichotomy.md` (this file)
- `notes/sketches/conj_kelly_ulam/r81/dichotomy/`: `r81_add.lean.txt`, `compile.log`,
  `link_cases.py`, `pair_residual.py`, six logs.
- Reproduce: `python3 link_cases.py A | P4 | g6 <graph6> [--all]`;
  `python3 pair_residual.py A | P4 | g6 <graph6>` (run inside `dichotomy/`).

## Correction after review (main session, `../r82/review.md`, F4)

The examples above use re-attachments isomorphic to G and so do not support "no case gives G ≅ K".
Witnesses that do: G = `EC?G`, t = 0, s = 5, with K_t ≅ K_s ≇ G and equal degree at the hole, one for
each of the cases (A), (B), (C) [script]. They carry the degree tie only: no walk ties, no H1, one pair.
