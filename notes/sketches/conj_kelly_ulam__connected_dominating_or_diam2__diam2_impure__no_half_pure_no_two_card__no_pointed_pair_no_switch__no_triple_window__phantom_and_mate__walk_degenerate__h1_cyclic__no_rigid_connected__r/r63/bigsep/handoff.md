# r63 BIGSEP handoff: large-pattern separation under rooted orbit-rigidity

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
enumeration. "Sketch" = paper argument. No gate, desk write, git or borg message. `<R>` = this step
id; the leaf is `<R>__x__rest__r__r__r__r` (D line). 2026-12-26.

## Verdict

1. **Large-pattern separation compiles, under one G-only side condition (`big_sep`,
   `cut_of_ties`).** Patterns built from `G` itself are used: the rooted induced subgraph `G[U]`,
   `U` meeting every τ-pair. Side condition = **rooted orbit-rigidity of `G[U]` in `G`**
   (relative to a list `J` of pinned vertices): every rooted induced self-embedding of `G[U]` into
   `G` that keeps the τ-orbits of `J` keeps the τ-orbit of every non-fixed vertex. Size condition
   `|U| + (|J| + 1)·s₀ ≤ m` (ties up to `m`), i.e. `|U| + (|J| + 2)·s₀ ≤ n` after `pm_cheap_two`.
   With `J = U` = one representative per pair the side condition is empty (the fully pinned
   regime, cost `p + (p + 2)·s₀ ≤ n`, the `cheap_cut` regime up to a constant); with `J = []` it is
   plain rooted rigidity at cost `|U| + 2·s₀ ≤ n`.
2. **Composition compiles:** `bigsep_reconstructible : Recon.ClassReconstructible BigSepClass`,
   every hypothesis G-only (H1, `SpanBound s₀`, `TreeSpan t`, `s₀ + t ≤ n`, the rigid datum).
   `s₀` is existential in the class and a larger `s₀` only hurts, so the over-quantification flaw of
   `CheapCutTarget` (r62 review §5) does not occur.
3. **Unconditional by-product (compiles): `hypo_profile`, `hypo_rooted_copy`.** A card-aligned
   hypomorph `K` of an H1 graph has the same **rooted induced profile** as `G` at every vertex for
   all sizes `k ≤ n − s₀`, and with `j` orbit pins for `k + (j + 1)·s₀ ≤ n`. In particular every
   rooted induced subgraph of `G` on ≤ `n − s₀` vertices occurs in `K` at the same root. This is
   the Lovász inversion (hom ties ⇒ induced ties), compiled as `exact_tie` / `pins_exact_tie`.
4. **Side condition vs the leaf: NOT derivable from the leaf's clauses** (section 4). It holds by
   script on every known D2 ∧ H1 graph with cyclic MG that was tried (W7, W8, C4, T8, and the
   round-62 calibration graph `cct_L25`, n = 50), all with `J = []` at the least cost `s'`.
   None of them is a leaf member; no leaf member is known.
5. Item 2 of the task (a blind witness) was not built: (1) did not fail. A G-only blind witness
   at `n − s'` would be a pair `G`, `G^Q` with equal rooted `s'`-deleted decks at every vertex
   and, by `cut_of_ties`, without any rooted orbit-rigid `(U, J)` in range.

**Exact blocker** (G-only, typed as the last conjunct of `BigSepClass`): for the leaf's `G`, `τ`,
least `s₀`: `∃ k (ι : Fin k → Fin n) ρ J, k + (J.length + 2) * s₀ ≤ n ∧ (∀ a, a < τ a → ∃ u, ι u =
a ∨ ι u = τ a) ∧ ∀ φ, φ ρ = ι ρ → (∀ u v, φ u = φ v ↔ ι u = ι v) → (∀ u v, G.Adj (φ u) (φ v) ↔
G.Adj (ι u) (ι v)) → (∀ w ∈ J, φ w = ι w ∨ φ w = τ (ι w)) → ∀ u, τ (ι u) ≠ ι u → φ u = ι u ∨
φ u = τ (ι u)`. Consumer (compiles): `reconstructible_of_le_bigsep`.

## 1. Files, commands

| What | Path |
|---|---|
| Lean (`r62_cheap.lean` verbatim without its `#print` block, namespace `Recon.Scratch.R63B`; seven helper lemmas copied from `r62_sep.lean`; additions after `ROUND 63 ADDITIONS`, line 3409) | `lean/Recon/Scratch/<R>/r63_bigsep.lean`, archive `r63_bigsep.lean.txt` here |
| compiler output, sha256 | `compile.log` |
| rooted orbit-rigidity, exact enumeration | `rigid_check.py`, `rigid_small.log` (W7, W8, T8, C4), `rigid_cal.log` (cct_L25; T8 with 40 seeds) |
| WF status of the calibration graph | `wf_status.py`, `wf_cal.log` |

`cd lean && lake env lean Recon/Scratch/<R>/r63_bigsep.lean` (7–12 s, exit 0). Imports: `Mathlib`,
checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag` (as the r62 files). Whole
proofs compile; `BigSepClass` is a definition, not a theorem.

## 2. Compiled statements (round-63 part)

- **`upset_inversion`** `{α Φ} [PartialOrder α] [Fintype α] [Fintype Φ] (tK tG : Φ → α) (W : Φ →
  Prop) (h : ∀ a, Nat.card {φ // a ≤ tK φ ∧ W φ} = Nat.card {φ // a ≤ tG φ ∧ W φ}) (a) :
  Nat.card {φ // tK φ = a ∧ W φ} = Nat.card {φ // tG φ = a ∧ W φ}` (Möbius inversion by
  well-founded induction; no alternating sums).
- `Resp E A X φ` (abbrev): `φ` equal along `E`, `X`-adjacent along `A`;
  `cs E A ρ X x := Nat.card {φ : V → Fin n // φ ρ = x ∧ Resp E A X φ}`; `csP` (the same with an
  extra predicate); `Pins τ pins φ := ∀ q ∈ pins, φ q.1 = q.2 ∨ φ q.1 = τ q.2`.
- `rh_eq_cs`: `rh P σ X y = cs (fun _ _ => False) P.Adj σ X y`.
- **`cs_as_rh`** `{V} [Finite V] (E A) (ρ) : (∀ X x, cs E A ρ X x = 0) ∨ ∃ k' F σ, k' ≤ Nat.card V
  ∧ ∀ X x, (cs E A ρ X x : ℤ) = rh F σ X x` (quotient pattern on `Quot E`); `cs_tie`.
- `wE`, `wA` (system with a pattern glued at `u`), **`csP_wedge`**: `csP (wE E u σ) (wA A P.Adj)
  (Sum.inl ρ) X x (fun Φ => R fun a => Φ (Sum.inl a)) = ∑ y, csP E A ρ X x (fun φ => R φ ∧ φ u = y)
  * rh P σ X y`.
- `ty X φ := (fun u v => φ u = φ v, fun u v => X.Adj (φ u) (φ v))`;
  **`exact_tie`** `(K G) (x) (m) (hk : k ≤ m) (htie : ∀ k' F σ, k' ≤ m → rh F σ K x = rh F σ G x)
  (ρ) (a) : Nat.card {φ : Fin k → Fin n // ty K φ = a ∧ φ ρ = x} = Nat.card {φ // ty G φ = a ∧
  φ ρ = x}` (G-only, no τ).
- **`pins_tie`** (induction on the number of pins over all finite vertex types; uses `SpanBound`
  once per pin), **`pins_exact_tie`** `(K G τ s₀ m) (hspan : SpanBound G τ s₀) (htie : ∀ k' F σ,
  k' ≤ m → ∀ y, rh F σ K y = rh F σ G y) (x ρ pins) (hk : k + pins.length * s₀ ≤ m) (a) :
  Nat.card {φ // ty K φ = a ∧ (φ ρ = x ∧ Pins τ pins φ)} = Nat.card {φ // ty G φ = a ∧ (φ ρ = x ∧
  Pins τ pins φ)}`.
- **`cut_of_ties`** `(G τ hτ haut Q hQM) (s₀ m) (hspan : SpanBound G τ s₀) (htie : ∀ k' F σ, k' ≤
  m → ∀ y, rh F σ (TW G τ Q) y = rh F σ G y) {k} (ι : Fin k → Fin n) (ρ) (J : List (Fin k))
  (hk : k + (J.length + 1) * s₀ ≤ m) (hcov : ∀ a, a < τ a → ∃ u, ι u = a ∨ ι u = τ a) (hrig : ∀ φ,
  φ ρ = ι ρ → (∀ u v, φ u = φ v ↔ ι u = ι v) → (∀ u v, G.Adj (φ u) (φ v) ↔ G.Adj (ι u) (ι v)) →
  (∀ w ∈ J, φ w = ι w ∨ φ w = τ (ι w)) → ∀ u, τ (ι u) ≠ ι u → φ u = ι u ∨ φ u = τ (ι u)) :
  ∃ S, Q = CUTS G τ S`. No H1, no deck.
- **`big_sep`**: same hypotheses and `¬ ∃ S, Q = CUTS G τ S` give `∃ k' F σ y, k' ≤ m ∧
  rh F σ (TW G τ Q) y ≠ rh F σ G y`.
- `BigSepClass` (def), **`bigsep_reconstructible`**, `reconstructible_of_le_bigsep`.
- **`hypo_profile`**, **`hypo_rooted_copy`** `(hn h1 K hcards s₀ t hspan htree hst) (ι ρ J)
  (hk : k + (J.length + 1) * s₀ ≤ n) : ∃ φ, φ ρ = ι ρ ∧ (∀ u v, φ u = φ v ↔ ι u = ι v) ∧ (∀ u v,
  K.Adj (φ u) (φ v) ↔ G.Adj (ι u) (ι v)) ∧ ∀ w ∈ J, φ w = ι w ∨ φ w = τ (ι w)`.

Proof of `cut_of_ties` in words. (A) The type of `ι` is realised in `G` by `ι`, so by the pinned
profile tie some `φ₀` into `G^Q` has that type, the root and the pins `J`. (B) For a non-fixed
`u`: the number of realisations in `G` that also keep the orbit of `u` is the full number
(rigidity), the two numbers are tied (one more pin), so in `G^Q` every realisation keeps the orbit
of `u`. (C) An orbit-preserving induced copy of `G[U]` in `G^Q`, `U` meeting every pair, is the
restriction of a switch, so `Q` is a cut (`block_sw`, checked `cut_of_labels`).

## 3. Scripts (rigidity by exact backtracking; `s'`, `t` are the r62 script values)

`rigid_check.py <g6> <s0>`: `U` = all representatives plus random further vertices, `|U| = n −
2·s0`; for every root all rooted induced embeddings `G[U] → G` are enumerated. It checks the
stronger condition (fixed vertices kept too). It also counts the rooted induced copies of `G[U]`
in `G^Q`.

| graph | n, p, fixed | s', t | k = n − 2s' | rigid `(U, x)`, `J = []` | copies of `(G[U], x)` in `G^Q`, non-cut Q | WD / WF |
|---|---|---|---|---|---|---|
| W7 | 20, 8, 4 | 4, 6 | 12 | yes (12, 12 and 5 of 12 roots on three `U`) | 0 for all 16 single edges (`E(MG)` is a cut there) | ¬WD, WF class (r61) |
| W8 | 21, 8, 5 | 4, 6 | 13 | yes (all roots, 3 of 3 `U`) | 0 (one edge; `E(MG)` is a cut and has 1 copy, orbit preserving) | ¬WD, WF class (r62) |
| C4 | 17, 4, 9 | 4, 5 | 9 | yes (4, 9 and 9 of 9 roots on three `U`) | 0 | WD |
| T8 | 20, 8, 4 | 5, 6 | 10 | yes (`U = {0,2,…,14,17,18}`, x = 18; not among the first 3 `U`) | 0 | WD |
| cct_L25 | 50, 25, 0 | ≤ 6, 6 | 38 | yes (38 of 38 roots, 2 of 2 `U`) | 0 for one edge and for the tied `Q = E(MG)` | ¬WD; for `Q = E(MG)` 50 of 50 cards are not fractionally isomorphic, so the WF hypothesis fails for this `Q` (`wf_cal.log`) |

So all five are in `BigSepClass` at script level, and `BigSepClass ⊄ WD`. Membership of `SpanBound`
/ `TreeSpan` is a script fact, not compiled. None is a leaf member.

## 4. Does the side condition follow from the leaf's clauses? No argument found

- The leaf's rigidity-type clauses (ancestors `no_rigid_connected`, `__r`, `__r__x`, pinned pairs,
  marked pair-card rigidity) are NEGATED rigidity statements about permutations that commute with
  τ and preserve the UNSIGNED block types of a card (one or two vertices deleted), each joined with
  further conditions. They say that certain decorated quotients of cards have symmetries.
- The side condition here is about SIGNED rooted self-embeddings (actual adjacency, no
  commutation with τ) of an induced subgraph missing `≥ 2·s'` vertices. A quotient symmetry of a
  card need not lift to such an embedding, and an embedding need not commute with τ. Neither
  direction is implied on paper. Under H1 the full graph is rigid in this sense (`Aut G` keeps
  every τ-orbit, since walk and degree vectors separate the orbits; sketch), so the condition asks
  that this survives the deletion of `(|J| + 2)·s'` vertices up to `|J|` pins.
- The negation is G-only and nothing consumes it. `BigSepClass` is therefore NOT proposed
  (side-class rule of the r62 brief).

## 5. Sketches (NOT compiled)

- `cut_of_ties` is the two ends of one scale: all of `U` pinned is `cheap_cut` (cost about
  `p·s₀`), nothing pinned is rigidity. The least `|U| + |J|·s₀` over rigid data is a "rooted
  determining cost" of `G`; the class is `cost + 2·s' ≤ n`.
- Local form (not compiled): if `U` does not meet every pair, step (C) still gives that `Q` is a
  coboundary on the matching graph induced on the pairs met by `U`. This would exclude one long
  `Q`-odd cycle `Z` from a rigid `U ⊇ Z` of size `≤ n − (|J| + 2)·s'`, which is the range the leaf
  needs (`|Z| > (n − 1)/s'`). It needs `Loc`/`Val` of `r62_sep.lean` as conclusion.
- Why no cheaper route: without rigidity the profile ties give, for each `u`, equality of the
  numbers of copies keeping the orbit of `u`, in `G^Q` and in `G`; different copies may serve
  different `u`. Joint information on `j` vertices costs `j·s₀`.
- Trees are not used for separation (review item: they see nothing); `TreeSpan` only feeds
  `pm_cheap_two`.

## 6. Next obligation

Decide the blocker of the Verdict for the leaf. Two concrete routes:
- for: prove, from H1 and the leaf's metric clauses, a bound on the rooted determining cost
  (`∃ U J` rigid with `|U| + (|J| + 2)·s' ≤ n`); first step: the local form of section 5 with
  `Loc` as conclusion, so that a single long `Q`-odd cycle suffices;
- against: a D2 ∧ H1 graph with cyclic MG, a WD-tied non-cut `Q`, and for EVERY `U` meeting all
  pairs with `|U| ≤ n − 2·s'` and every root a rooted induced self-embedding leaving a pair orbit
  (check with `rigid_check.py`). The five graphs above are far from this.
