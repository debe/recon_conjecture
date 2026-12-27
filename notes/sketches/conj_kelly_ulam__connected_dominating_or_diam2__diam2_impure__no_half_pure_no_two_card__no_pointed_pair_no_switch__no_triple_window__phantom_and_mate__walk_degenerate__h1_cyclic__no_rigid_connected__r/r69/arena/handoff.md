# Round 69 handoff, line ARENA2 (paid pins in the arena; the residual at fixed vertices)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifacts in Scratch and paper remarks marked **derived**. `<R>` = this step directory;
leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-27.

## 0. Verdict

- **Goal 1 compiles** (whole proofs, standard axioms). `fixed_pin_tie`: at a τ-fixed x, rooted
  homomorphism counts into the cards K − x and G − x agree pointwise for every pattern on k
  vertices with `k + 2 * s₀ ≤ n`. Consumer `fixedPatRecog_reconstructible`. It is the paid tier:
  one more side class, and "< n" returns for the recognisers. No reduction is proposed.
- **Goal 2: no contradiction.** The residual is sharpened to a compiled dichotomy at each fixed x
  (`residual_dichotomy`), and for exactly two fixed vertices to a statement about G alone
  (`two_fixed_residual`). Both land on known walls: (A) is the `__q`/ML wall inside the card,
  (i) is the failure of moved-part rigidity, which the leaf already asserts.
- **Several fixed vertices together add no seed** (agrees with the r68 review, point 4): a seed
  must be preserved by the card map, and individualising a fixed vertex is preserved only when
  CR has already isolated it. What the review's argument does not cover is combining the card
  *maps* rather than the seeds; that is `pair_relation`. It yields a G-only symmetry of the moved
  part, not a contradiction.
- **Fixed-point-free case:** the arena principle survives at a pair {u, τu} only in the free tier
  and only given a pair-card isomorphism the deck does not supply; no τ-preserved seed can
  recognise N(u) (`pair_seed_blind`). Exact needs in §4.

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r69_arena.lean` (2579 lines, sha256 `21ddd86d…256bd209`); archive
  `r69_arena.lean.txt` here. Parts 3–4 alone: `part3_goal1.lean.txt`, `part4_goal2.lean.txt`.
- Layout: Part I, namespace `R67S`: verbatim line ranges of `r68_krylov.lean` (`rh`, the one-point
  union bridge, `pm_cheap_core`, `pm_cheap`, trees, `pm_cheap_two`, constraint systems,
  `csP_wedge`, `pins_tie`); ranges in `assemble_base.py`. Part II, namespace `R68F`: verbatim
  `r68_fixed.lean`. Part III, namespace `R69A`, after the marker `ROUND 69 ADDITIONS` (line 1782).
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module (as r68).
- Command: `cd lean && lake env lean Recon/Scratch/<R>/r69_arena.lean` → exit 0, 0 errors (16
  inherited linter/deprecation warnings). `build.sh` reassembles and compiles.
- Axioms: `r69_arena_axioms.lean.txt` = the draft + 32 `#print axioms` lines; every report lists
  `propext, Classical.choice, Quot.sound` or a subset. Log: `compile.log`. No placeholder; no
  forbidden token in the additions.
- Process note: early in the run I grepped `Basic.lean` and one Checked file (read-only) before
  switching to the Read tool; one later read-only script touching a Checked path was blocked by
  `protect.py` and not retried.

## 2. Goal 1: compiled names (namespace `R69A`)

- `rhAvoid F ρ X x z : ℕ`: homomorphisms F → X with ρ ↦ z and no vertex sent to x.
- `pa`, `rhAvoid_eq_pa`, `pa_split`: pinned-and-avoiding counts; one inclusion–exclusion step.
- `pinned_tie`: maps sending a prescribed list of pattern vertices to the fixed x are tied when
  `k + s₀ ≤ m` and all patterns on ≤ m vertices are tied. The pinned vertices are identified
  first, so the cost is one spanning pattern whatever the number of pins (`pins_tie`, one orbit
  pin; the orbit of x is {x}).
- `pa_tie`, `rhAvoid_tie_core`: induction on the avoiding list.
- **`fixed_pin_tie`** (any identically aligned K) and `fixed_pin_tie_twist` (K = `TW G τ Q`):
  ```lean
  theorem fixed_pin_tie (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
      (K : SimpleGraph (Fin n)) (hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
      (x : Fin n) (hx : τ x = x)
      (s₀ t : ℕ) (hspan : SpanBound G τ s₀) (htree : TreeSpan G τ t) (hst : s₀ + t ≤ n)
      {k : ℕ} (F : SimpleGraph (Fin k)) (ρ : Fin k) (hk : k + 2 * s₀ ≤ n) (z : Fin n) :
      rhAvoid F ρ K x z = rhAvoid F ρ G x z
  ```
  The constant the step-back left open is `k + 2 * s₀ ≤ n` (not `k + 1 + 2 * s₀`).
- `rhAvoid_map`, `rhAvoid_card` (naturality along `extE ψ`), `rhAvoid_aut` (τ-invariance).
- `patSeed G x c`, `arenaSeed G x c` (walk seed ∧ pattern seed of range c), `arenaSeed_equiv`,
  `FixedPatRecog G τ x c`, `fixedPatRecog_iso` (feeds `fixed_seed_iso`), `FixedPatClass`
  (H1, `SpanBound s₀`, `TreeSpan t`, `s₀ + t ≤ n`, recognition with range `n - 2 * s₀`),
  **`fixedPatRecog_reconstructible : Recon.ClassReconstructible FixedPatClass`**.
- `class_decomp`, **`crs_mono`** (a finer seed gives a finer refinement; the item r68 left
  unformalised), `fixedPatRecog_of_cr` (free recognition ⇒ paid recognition at every range). So
  `FixedPatClass` contains `FixedCRClass` wherever the cost condition holds.
- **Not established:** a graph in `FixedPatClass` outside `FixedCRClass`. No calibration was run:
  F9 and F12 are not leaf-relevant (r68 review), and no leaf-relevant witness is available.

## 3. Goal 2: compiled names and what they say

`IsoOff X Y x f`: the permutation f fixes x and is an isomorphism X − x → Y − x (`isoOff_mul`,
`isoOff_inv`, `isoOff_pow`, `isoOff_extE`, `isoOff_extend`). Group lemmas `dihedral_conj`,
`dihedral_odd`, `dihedral_even`. `types_tie`: K and G have the same unsigned type bits.

- **`card_map_dichotomy`.** H1, K aligned, τ x = x, φ the card map, τ′ = φ⁻¹τφ ∈ Aut(G − x). If
  ττ′ has odd order, φ composed with a power of ττ′ is an isomorphism G − x → K − x that
  **commutes with τ**. If the order is even, G − x has an involutive automorphism ζ ≠ 1 commuting
  with τ, with ζ = τ only if τ = 1.
- `comm_quot`: a τ-commuting isomorphism G − x → K − x preserves both unsigned type bits off x,
  i.e. it has exactly the shape of a witness of the negated `__q` clause at x.
- **`residual_dichotomy`** (K ≇ G, every fixed x):
  - (A) ∃ e: `IsoOff G K x e`, e commutes with τ, preserves unsigned types off x, moves N(x),
    is not orbitwise. So the hypomorph is *the transport of G − x along a `¬__q` witness*:
    K − x = e(G − x), N_K(x) = N_G(x). **Or**
  - (B) ∃ ζ ∈ Aut(G − x), ζ² = 1, ζ ∉ {1, τ}, ζ commutes with τ. This is G-only.
  - Reading: if G − x has no τ-commuting involution besides τ (weaker than Aut(G − x) = ⟨τ⟩),
    the residual is exactly the `__q` wall with the card map as the witness. This is the compiled
    form of point 3 of the r68 review.
- **`pair_relation`**: x ≠ x′ fixed, e and e′ τ-commuting maps at x and x′, e′ x = x. Then
  γ = e′⁻¹e commutes with τ, maps moved to moved, is an automorphism of the moved part of G, and
  for moved v: `G.Adj x (γ v) ↔ G.Adj x (e v)`.
- **`two_fixed_residual`**: Fix τ = {x, x′}, K ≇ G. Then (i) ∃ γ fixing the fixed vertices,
  commuting with τ, preserving adjacency among moved vertices, moving N(x) at a moved vertex and
  not orbitwise; or (ii) B at x or at x′. Every alternative is a statement about G alone. (i) is
  the negation of the moved-part rigidity hypothesis of two leaf clauses (same binder shape).

**Derived (paper, not reviewed).**
- (A) at two fixed vertices under moved-part rigidity and an injective p ↦ N(p) ∩ M gives K ≅ G
  for any number of fixed vertices (class-size count on the induced permutation of M-neighbourhood
  classes). This re-derives territory already closed by the leaf's negated clauses; no new class.
- Fixed cards alone cannot contradict: with Γ = τ-commuting automorphisms of G[M] modulo orbitwise
  ones, the data are one coset T_Q of Γ and, per fixed x, an element of T_Q stabilising the
  neighbourhoods of the other fixed vertices but not N(x). That is satisfiable for abstract groups
  as soon as Γ ≠ 1, which the leaf asserts. Any closing argument must use a moved card.
- In case (A), every tie that follows from the τ-antisymmetry of A_K − A_G (closed walks through
  x, walk sums into N(x)) is an identity once K = e(G − x) + N(x); only deck-derived (paid) ties
  constrain e, and those are Goal 1.

## 4. Fixed-point-free case: the substitute arena at {u, τu}

Compiled: `del2_inv`, `del2_rows` (deleting the pair keeps τ-invariance and row antisymmetry);
**`pair_plain_preserve`** (any isomorphism of the pair-deleted matrices preserves plain CR of
G − {u, τu} pointwise); **`pair_extend`** (a permutation fixing u, τu, isomorphic off the pair, with
`K.Adj u (φ z) ↔ G.Adj u z` and the same at τu, is an isomorphism G → K);
**`pair_seed_blind`** (if u ~ z and u ≁ τz, no refinement of a τ-preserved seed on a τ-invariant
matrix has N(u) as a union of classes).

What the alignment would need, in order:
1. **A pair-card isomorphism at the same pair**, φ : G − {u, τu} ≅ K − {u, τu}. The deck gives only
   φ_u : G − u ≅ K − u; this follows iff φ_u can be chosen with φ_u(τu) = τu.
2. **Walk seed in the pair-card** (derived): the signed matrix loses row and column ū, so the
   closed-walk tie needs the signed two-point ties pinned at ū (the r66 partially pinned ties).
   Only the plain seed is free.
3. **Sign alignment**: the two hypotheses of `pair_extend` on the matching partners of u. They
   are τ-equivariant, not τ-invariant; by `pair_seed_blind` the arena mechanism can never supply
   them. The unsigned type of z relative to ū is the most a seed can recognise; the remaining
   sign on the Q-star of ū is the ML wall (Lemma E, r41).

So there is no substitute arena: step 3 fails for a structural reason, independent of steps 1–2.

## 5. Exact blocker and next obligation

- **Blocker (fixed-point case).** Case (A) of `residual_dichotomy`: for G in the leaf, τ x = x and
  a non-orbitwise e commuting with τ, fixing x, preserving unsigned types off x, show that the
  graph K with `K.Adj (e a) (e b) ↔ G.Adj a b` off x and `K.Adj x z ↔ G.Adj x z` is not
  identically card-aligned with G unless K ≅ G. It elaborates as a `def` in the draft (a
  candidate Prop, statement only, truth unknown; it is the `__q`/ML wall with the twist given
  by e):
  ```lean
  def TransportTarget : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (G K : SimpleGraph (Fin n))
    (τ : Fin n ≃ Fin n), H1 G τ → ∀ x : Fin n, τ x = x → ∀ e : Equiv.Perm (Fin n),
    IsoOff G K x e → (∀ v, e (τ v) = τ (e v)) → (∀ z, K.Adj x z ↔ G.Adj x z) →
    (∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) → Nonempty (G ≃g K)
  ```
  The conditional consumer `iso_or_cardInv_of_transportTarget` compiles: given the target, an
  aligned K is isomorphic to G or case (B) holds at x. Only moved cards can decide the target.
- **Case (B)** is a G-only side condition; splitting on it would be one more unconsumed side class.
- **Not worth funding:** further seeds at fixed vertices (free or paid), individualisation, and a
  pair arena.

## 6. Flaw checks done

- No hypothesis asserts a conclusion: `fixed_pin_tie` takes H1, alignment and the two cost
  bounds; the residual theorems take only H1, alignment and K ≇ G.
- Vacuity: `fixedPatRecog_of_cr` shows the paid class contains the free one under the cost
  bound. The cost bound itself (`s₀ + t ≤ n` for some pair) was not computed on any graph.
- `residual_dichotomy` (B) excludes ζ = τ by showing τ = 1 forces K = G (`types_tie`).
- Tournaments, hypergraphs, infinite trees: everything rests on the checked Hagos tie, symmetric
  adjacency and `kelly_hom_count`; none of the three settings has them.
