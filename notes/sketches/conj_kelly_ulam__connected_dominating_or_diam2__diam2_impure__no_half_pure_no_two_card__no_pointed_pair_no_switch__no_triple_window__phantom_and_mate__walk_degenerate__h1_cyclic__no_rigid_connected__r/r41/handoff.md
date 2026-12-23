# Round 41 handoff: `CutBlocker` with a unique involution (R = `…__h1_cyclic__no_rigid_connected__r`)

Status: **nothing checked, nothing submitted, no gate command run, no desk write.** Everything
below is a local compiler artifact (Scratch) or is marked as a hand argument. No proof of `S_R`,
no proof of its negated twin, no `gate.py precheck` (there is no candidate proof file).

## Verdict

**This reproduces the rounds 16–27 wall.** The round-40 facts do not touch the missing step of
lemma ML, and the class clauses of R (cyclic matching graph, ¬SIB, ¬g, ¬q, ¬p, and all twelve
negated leaf conjuncts) cannot constrain the twist: they are compiled to be *free*.

Two new compiled equivalences make that exact:

1. `statement_iff_d2h1 : S_R ↔ Recon.ClassReconstructible D2H1`, where
   `D2H1 n G := G.Connected ∧ Gᶜ.Connected ∧ (∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2) ∧ ∃ τ, H1 G τ`.
   So R is exactly "every graph with an integral-H1 involution and both diameters ≤ 2 is
   reconstructible". Pointwise form: `rbody_of_not_reconstructible : D2H1 n G →
   ¬ Reconstructible G → RBody n G` (every hypothetical counterexample satisfies every clause).
2. `statement_iff_cardOrbitwise_plain : S_R ↔ CardOrbitwiseOn D2H1`: R holds iff for every
   identically card-aligned matching twist `K = G^Q` **one** card map `K − x → G − x` preserves
   every τ-orbit. This is ML at full support, stated about a card map, which is where it failed.

## 1. Why ML failed in rounds 16–27 (the exact missing step)

Setting (round 16, t4 §§3–5, §9; all paper there): integral H1 for τ, `K = G^Q` identically
card-aligned, `Q ⊆ M` (checked `found_matching_twist_normal_form`, part 1).

- Known and now checked: `K ≅ G ⟺ Q is a cut` (Prop ISO; checked
  `found_matching_twist_iso_cut` + normal form part 2). Compiled here as `cut_iff_iso`.
- Lemma T (paper in round 16; **compiled here at full support** as `cut_of_orbitwise_card`):
  if one card map `f : K − x → G − x` preserves τ-orbits, then `Q` is a cut. No H1, no
  rigidity, any `x`.
- **ML = the missing step:** produce such an `f`. Lean Prop: `CardOrbitwiseOn C` (section 4).
- Why it failed: every tool the fleet has for forcing a map to be orbitwise needs H1 (walk
  vectors and degrees name the orbits) for the graph the map lives on. A card map lives on
  `G − x`, and no card inherits H1: for moved `x` the involution τ does not act on `V ∖ {x}`;
  for fixed `x` it acts, but H1 of the card would give the checked class `walk_rigid_apex`
  (t4 §5 Lemma SC, paper), which the leaf negates. Walk data are blind to `[Q]` (dead end of
  round 16), and Kelly counts stop at `n − 1` vertices while the separating tests need more
  (round 27, "separators lie beyond the Kelly budget").

## 2. Do the round-40 facts address that step? No.

| Round-40 fact | Speaks about | Why it does not reach a card map |
|---|---|---|
| `h1_unique` (τ unique) | involutions `τ'` with H1 for the whole graph | on a fixed card, `f τ f⁻¹` is an involutive automorphism of `G − x`; uniqueness would be needed for `G − x`, which has no H1 |
| `aut_orbitwise` | maps preserving **all** adjacencies of `G` | it is Prop ISO at `Q = ∅` (round 16); a card map preserves adjacency only off `x` |
| `h1_of_twist` (K has H1, same τ) | the whole graph `K` | it is the ingredient `w_k^K = w_k^G` of Prop ISO (round 16, t4 §3.2); `K − x` has no H1 either |
| `rig_of_fpf` | τ-commuting automorphisms of `G` | in the fixed-point-free case `RIG` is an instance of `aut_orbitwise`; no card information |

The task's question, answered formally: *"if K ≅ G, the isomorphism conjugates τ to τ, hence is
orbitwise; does that force Q to be a cut?"* Yes, and that is exactly the checked
`found_matching_twist_iso_cut` (`cut_iff_iso`, direction ←). But `K ≅ G` is the conclusion of
`S_R`, not a hypothesis. All three facts sit on the side `K ≅ G → Q cut`; ML is the side
`card-aligned → K ≅ G`.

*"Does h1_cyclic plus ¬g, ¬q, ¬p constrain Q further?"* No: `rbody_of_not_reconstructible`
derives each of those clauses (and ¬SIB, cyclicity, the twelve leaf negations) from
non-reconstructibility through its checked sibling class. A non-cut card-aligned twist forces
all of them; none can be used against it. Consequence: searching for a contradiction among the
clauses (round 40 unclear point 1, emptiness of the class) is no easier than `S_R`, and `S_R`
has no class structure beyond H1 and the two diameter bounds.

## 3. What compiles

Command: `cd lean && lake env lean Recon/Scratch/<R>/<file>.lean`. All exit 0; output and
sha256 in `compile.log`. Axioms of the nine new theorems: `propext, Classical.choice,
Quot.sound`. No `sorry`. Not gate-shaped (docstrings, `#print`, `def`s). Namespace
`Recon.Scratch.R41`. Each file = `r40_blocker.lean` verbatim (namespace renamed; its header
comment still says round 40) + extra imports + the new part; `r41_new_part.lean.txt` is the new
part alone, `gen.py.txt` the assembler.

| File | Lines | New content |
|---|---|---|
| `r41_free.lean` | 670 | part A: `D2H1`, `rbody_of_not_reconstructible`, `statement_iff_d2h1` |
| `r41_cardmap.lean` | 985 | A + C `cut_of_orbitwise_card` + B `cut_iff_iso` + D `cardRestrict`, `CardOrbitwiseOn`, `recon_of_cardOrbitwiseOn`, `cardOrbitwiseOn_of_recon`, `statement_iff_cardOrbitwise`, `statement_iff_cardOrbitwise_plain` + E `neg_statement_iff` |
| `r41_all_axioms.lean` | 995 | the same plus 9 `#print axioms` lines |

Imports beyond Mathlib and `S_R` (all 19 steps have ledger status checked, verified with
`desk.py list --status checked`): `found_matching_twist_normal_form`,
`found_matching_twist_iso_cut`, and the 17 sibling classes of the D-chain
(`pure_degree_class`, `unique_copy_gluing`, `level_half_pure`, `two_card_narrow`,
`pointed_pair_asymmetric`, `pointed_pair_symmetric`, `unique_switch`, `pointed_triple_window`,
`slice_determined`, `aligned_switch_kelly4`, `walk_degree_corank_one`, `walk_rigid_apex`,
`h1_forest`, `h1_rigid_connected`, `__g`, `__q`, `__p`). `matching_orbit` and
`real_of_integral` are helpers inside the checked `__q` and `__p` files.

Key signature (statement compiled with its proof):

```lean
theorem cut_of_orbitwise_card (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hinv : ∀ x, τ (τ x) = x) (haut : ∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) :
    let rep := …; let M := …; let twist := …; let cut := …   -- as in the normal form
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
      ∀ x : Fin n, ∀ f : Recon.card (twist Q) x ≃g Recon.card G x,
        (∀ v, (f v).1 = v.1 ∨ (f v).1 = τ v.1) → ∃ S : Finset (Fin n), Q = cut S
```

## 4. The exact remaining blocker (candidate Prop, NOT a theorem; equivalent to `S_R`, both directions compiled)

```lean
def CardOrbitwiseOn (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ∀ τ : Fin n ≃ Fin n, H1 G τ →
    let rep := fun x : Fin n => min x (τ x)
    let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
    let twist := fun Q : Finset (Sym2 (Fin n)) =>
      let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
      (G \ D) ⊔ (D \ G)
    ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
      (∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist Q) v)) →
      ∃ x : Fin n, ∃ f : Recon.card (twist Q) x ≃g Recon.card G x,
        ∀ v, (f v).1 = v.1 ∨ (f v).1 = τ v.1
```

Blocker: `CardOrbitwiseOn D2H1` (equivalently `CardOrbitwiseOn RBody`, `CutBlocker`, `S_R`).
It is not a reduction and must not be submitted as one. Its only value over `CutBlocker`: the
target is a property of one card map, and the consumer `recon_of_cardOrbitwiseOn` compiles for
any class `C` whose members have an H1 involution.

## 5. Sub-cases tried (no proof; what each one needs)

- **Fixed-point-free τ.** Every `x` is moved, `f(τ x) = τ x` is forced, and `f` must be
  orbitwise on the other pairs. `RIG` holds but is an instance of `aut_orbitwise` (hand remark); ¬p only says
  the pinned-pair shortcut is absent. Nothing in the class produces a card-level statement.
- **|F| ≥ 2 (or 1), fixed `x`.** The checked carrier dichotomy gives a τ-commuting card map `h`
  or an exotic involution. `h` is orbitwise iff it preserves `N(x)` (then it is already an
  isomorphism `K → G`; H1 adds nothing). ¬q and ¬g are exactly the negations of the two known
  ways to force that.
- A proved sub-case would have no ledger consumer: R is at the 200-character id cap and
  closes only by a direct proof of all of `S_R`.

## 6. Negated twin

`neg_statement_iff : ¬ S_R ↔ ∃ n, 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n), D2H1 n G ∧ ¬ Reconstructible G`.
An explicit non-cut card-aligned twist is therefore a counterexample to the reconstruction
conjecture itself (n ≥ 14 by McKay's verification; literature, UNVERIFIED in this repo). No
candidate is known; the known twist families (CFI necklaces, Hadamard signatures on K4,4,
round 16) are walk-blind, and none is known to be card-aligned. No hand construction was found and none
is expected to be feasible. No reason was found to believe `CutBlocker` false.

## Unclear points (recorded, not resolved)

1. Whether integral-H1 graphs are an easier class for reconstruction than general graphs:
   unknown. H1 controls global isomorphisms completely and card maps not at all.
2. Whether `D2H1` graphs with a cyclic matching graph exist: not examined (the forest case is
   the checked `h1_forest`; no example with a cycle was built).
3. "No card inherits H1 inside the class" is the round-16 paper Lemma SC plus ¬walk_rigid_apex;
   not compiled.
4. The same pointwise argument should give `S_no_h1 ↔ ClassReconstructible (metric ∧ ¬∃ τ, H1)`
   and the E-twin analogue (dominating edge instead of diameter 2); neither was compiled.

## Next obligation

`CardOrbitwiseOn D2H1` above. No smaller lemma is known to suffice, and by part A no clause of
R's class is available as leverage. A further round on R needs a tool that constrains card maps
(not global maps) under H1; rounds 16–27 list the ones that do not (walk data, FPK without
rigidity, Kelly counts below n, two-hole ejection, Arf sums, theta tests).
