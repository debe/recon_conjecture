# Round 71 handoff, line ODD (the pinned odd branch, `OddTwistTarget`)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifacts in Scratch, and paper remarks marked **derived**. `<R>` = this step directory;
leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-27.

Setting: integral H1 for `τ`, `u` moved, `u' = τ u`, `P = {u, u'}`, `X = G − P`,
`A = N(u') ∖ P`, `B = N(u) ∖ P = τA`. `ρ` an automorphism of `X` (`IsoOff2 G G u (τ u) ρ`),
`K = reattach G u (fun z => G.Adj u (ρ z))`, so `N_K(u) = ρ⁻¹B`. `Γ = Aut(X)`,
`S_A = Stab_Γ(A) = Aut(G − u)_{u'}`, `S_B = Stab_Γ(B) = τ S_A τ`.

## 0. Verdict

- **`OddTwistTarget` is not compiled; truth still unknown.** It is reduced (compiled, both
  directions) to a statement whose conclusion is group-theoretic:
  `oddTwistTarget_iff_split : OddTwistTarget ↔ OddSplitTarget`, where the conclusion
  `Nonempty (G ≃g K)` is replaced by `Split G u (τ u) ρ`, i.e. `ρ ∈ S_B · S_A`.
- **Step 1 (compiled, exact).** `odd_iso_iff`: under H1, for **every** `ρ ∈ Γ` (no oddness, no
  inversion, no deck), `G ≅ K ⟺ ρ ∈ S_B · S_A`. The dihedral group gives exactly one non-trivial
  case: `odd_iso_of_half` (`N(u) = σ N(u')` off the pair, `σ = ρ^{(m+1)/2}`; the isomorphism is
  `τσ` on `X`, fixing `u, u'`). Derived: inside `⟨ρ, τ⟩` the condition holds iff `ρA = A` or
  `B = σA`.
- **New tool with H1 content (compiled):** `h1_card_similar`: an integral-H1 graph has no
  pseudo-similar vertices outside the `τ`-pairs (`G − x ≅ G − u ⟹ x ∈ {u, τu}`). It rests on
  `pseudo_walks` (any graph: card-similar vertices have equal closed-walk and walk numbers; the
  trace argument, compiled from scratch) and `h1_walk_pair` (H1: the walk profile names a vertex
  up to `τ`). Consequences: `reattach_iso_pair` (every isomorphism `G → K` preserves `P`),
  `h1_reattach_iff` and `h1_cardmap_iff` (single-card extension criterion at every vertex, any
  `K`).
- **Step 2 (compiled).** What the deck forces at the pair: `hypo_pair` (every hypomorphism fixes
  or swaps `u, u'`; the hypothesis is a matching of the cards off the pair) and
  `reattach_walk_twin` (`N_K(u)` is a walk twin of `N_G(u)` inside the shared card `G − u`:
  same walks to itself, same walks from everywhere, every length). Degree data add nothing beyond
  this: per-vertex degrees are not aligned (only multisets), and the pair-level content is the
  walk-twin statement.
- **Step 3, residual (typed):** `OddSplitTarget`. Shape: Kocay / Godsil–Kocay pseudo-similarity
  of the two *sets* `B`, `ρ⁻¹B` in the card `G − u` (mapped to one another by the partial
  automorphism `ρ` of `G − u`, walk twins, not in one `Aut(G − u)_{u'}`-orbit). It is **not**
  CFI-type and **not** Stockmeyer-type (§5).

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r71_odd.lean` (4437 lines, sha256 `16077f1c…159e11c7`) =
  `r70_moved.lean` verbatim (lines 1–3624, `cmp` identical, r70 file untouched) + the round 71
  part after the marker `ROUND 71 ADDITIONS` (namespace `Recon.Scratch.R71O`, 813 lines).
- Archives here: `r71_odd.lean.txt`, `part_r71_additions.lean.txt` (additions alone),
  `build.sh` (reassemble, compile, axiom report), `compile.log`, `axioms.log`,
  `axioms_tail.txt`, `r71_odd_axioms.lean.txt`.
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module (as r68–r70).
  Checked declarations used by the new part: `H1`, `del`, `del_apply`, `submatrix_pow_equiv`,
  `sym_part`, `closed_tie`, `cardTransport`; through r70: `pm_rows` (`aligned_facts`).
- Command: `cd lean && lake env lean Recon/Scratch/<R>/r71_odd.lean` → exit 0, **0 errors**,
  24 warnings (18 inherited, 6 deprecation notices `if_neg`/`if_false` in the new part).
- Axioms: 37 new declarations, each `propext, Classical.choice, Quot.sound` or a subset; no
  `sorryAx` (`axioms.log`).
- Whole proofs compile. Statement-only: the candidate `def`s `Split` (a definition) and
  `OddSplitTarget` (truth unknown). No placeholder. Not gate-shaped (docstrings, `def`s).
- Process notes: `H1` and dependency signatures were read through a temporary `#print`/`#check`
  probe in Scratch (deleted) and the Read tool (`Basic.lean` 1–80, statement
  `S_found_matching_twist_normal_form`, walk_diag 1–80). A first run of my build script wrote a
  stray `lean/compile.log`; removed. No tracked file edited.

## 2. Compiled names (namespace `R71O`)

Step 1, no H1:
```lean
def Split (G : SimpleGraph (Fin n)) (u w : Fin n) (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∃ β : Equiv.Perm (Fin n), IsoOff2 G G u w β ∧
    (∀ z, z ≠ u → z ≠ w → (G.Adj w (β z) ↔ G.Adj w z)) ∧
    (∀ z, z ≠ u → z ≠ w → (G.Adj u (ρ (β z)) ↔ G.Adj u z))
theorem odd_iso_of_cond (G) (u w) (ρ) (hρ : IsoOff2 G G u w ρ) (h : Split G u w ρ) :
    Nonempty (G ≃g reattach G u (fun z => G.Adj u (ρ z)))
theorem split_of_pairIso  -- converse for an isomorphism fixing u and w
```
Matrix layer (symmetric integer matrices, `D = del A u`):
- `del_pow_row`, `hitM_uu`, `pow_symm`, `del_symm`, `col_hit`, `hit_dot`, `rv`, `qv`, `Tq`,
  `T_formula`, `ret_rec`.
- `trace_formula`: `tr A^k − tr D^k` in return numbers `r` and excursion numbers `q`.
  `Tq_diff`, `ret_agree`, **`ret_unique`** (trace differences determine `r` and `q`; the step
  divides by `1 + N > 0`, no division in ℤ needed).
- `walk_formula`, `total_formula`, **`walk_unique`** (totals determine the walk numbers and the
  hit numbers at `u`; the step cancels a factor 2: this is where symmetry of `A` is used).
- **`share_del_ties`**: `M, M'` symmetric, zero at `(u,u)`, `del M u = del M' u`, equal traces
  and equal totals of all powers ⟹ equal `(M^k) u u`, equal `∑ b, (M^k) u b`, equal
  `(M D^s M) u u`, equal `∑ a, (D^j M) a u`.

H1 layer:
```lean
theorem pseudo_walks (G) [DecidableRel G.Adj] (Φ : Equiv.Perm (Fin n)) (x u : Fin n)
    (hx : Φ x = u) (hΦ : ∀ a b, a ≠ x → b ≠ x → (G.Adj (Φ a) (Φ b) ↔ G.Adj a b)) :
    (∀ k, (G.adjMatrix ℤ ^ k) x x = (G.adjMatrix ℤ ^ k) u u) ∧
    (∀ k, ∑ b, (G.adjMatrix ℤ ^ k) x b = ∑ b, (G.adjMatrix ℤ ^ k) u b)
theorem h1_walk_pair (G) (τ) (h1 : H1 G τ) (x y : Fin n)
    (hw : ∀ k, wv G k x = wv G k y) : y = x ∨ y = τ x
theorem h1_card_similar (G) (τ) (h1 : H1 G τ) (Φ : Equiv.Perm (Fin n)) (x u : Fin n)
    (hx : Φ x = u) (hΦ : ∀ a b, a ≠ x → b ≠ x → (G.Adj (Φ a) (Φ b) ↔ G.Adj a b)) :
    x = u ∨ x = τ u
theorem reattach_iso_pair (G) (τ) (h1 : H1 G τ) (u) (hu : τ u ≠ u) (ρ)
    (hρ : IsoOff2 G G u (τ u) ρ) (f : G ≃g reattach G u (fun z => G.Adj u (ρ z))) :
    (f u = u ∧ f (τ u) = τ u) ∨ (f u = τ u ∧ f (τ u) = u)
theorem odd_iso_iff (G) (τ) (h1 : H1 G τ) (u) (hu : τ u ≠ u) (ρ)
    (hρ : IsoOff2 G G u (τ u) ρ) :
    Nonempty (G ≃g reattach G u (fun z => G.Adj u (ρ z))) ↔ Split G u (τ u) ρ
def OddSplitTarget : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n),
  H1 G τ → ∀ u : Fin n, τ u ≠ u → ∀ ρ : Equiv.Perm (Fin n), IsoOff2 G G u (τ u) ρ →
  Odd (orderOf ρ) → (∀ z, z ≠ u → z ≠ τ u → τ (ρ (τ z)) = ρ⁻¹ z) →
  Recon.Hypomorphic G (reattach G u (fun z => G.Adj u (ρ z))) → Split G u (τ u) ρ
theorem oddTwistTarget_iff_split : OddTwistTarget ↔ OddSplitTarget
```
- `wv_eq_pow` (the H1 walk vectors are row sums of adjacency powers).
- `reattach_iso_at` (any re-attachment set `N`: an isomorphism sends `u` or `τu` to `u`),
  **`h1_reattach_iff`** (`G ≅ reattach G u N ⟺ ∃ α`, `IsoOff G G u α`, `N (α z) ↔ G.Adj u z`),
  **`h1_cardmap_iff`** (`G` H1, `K` any graph, `Φ` any card map at `u`: `G ≅ K ⟺ ∃ α ∈
  Aut(G − u)`, `K.Adj u (Φ (α z)) ↔ G.Adj u z`). The same reduction applies verbatim to the
  conclusion of `MirrorTarget` (case (U)); not instantiated.

Dihedral part: `inv_pow_off` (powers of a `τ`-inverted `ρ` are `τ`-inverted off the pair),
**`split_of_half`** (`σ` inverted by `τ`, `G.Adj u (σ z) ↔ G.Adj (τ u) z` off the pair ⟹
`Split G u (τ u) (σ * σ)`, with `β = offPair τ u * σ`), **`odd_iso_of_half`**
(`orderOf ρ = 2t + 1`, `σ = ρ^(t+1)`).

Step 2:
```lean
theorem hypo_pair (G) (τ) (h1 : H1 G τ) (u) (hu : τ u ≠ u) (ρ) (hρ : IsoOff2 G G u (τ u) ρ)
    (σ₀ : Equiv.Perm (Fin n))
    (hσ : ∀ x, Nonempty (Recon.card G x ≃g
      Recon.card (reattach G u (fun z => G.Adj u (ρ z))) (σ₀ x))) :
    (σ₀ u = u ∧ σ₀ (τ u) = τ u) ∨ (σ₀ u = τ u ∧ σ₀ (τ u) = u)
theorem reattach_walk_twin (hn : 3 ≤ n) (G K) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (τ) (h1 : H1 G τ) (u : Fin n)
    (hK : ∀ a b, a ≠ u → b ≠ u → (K.Adj a b ↔ G.Adj a b)) (hyp : Recon.Hypomorphic G K) :
    (∀ k, (K.adjMatrix ℤ ^ k) u u = (G.adjMatrix ℤ ^ k) u u) ∧
    (∀ k, ∑ b, (K.adjMatrix ℤ ^ k) u b = ∑ b, (G.adjMatrix ℤ ^ k) u b) ∧
    (∀ s, (K.adjMatrix ℤ * (del (G.adjMatrix ℤ) u) ^ s * K.adjMatrix ℤ) u u
      = (G.adjMatrix ℤ * (del (G.adjMatrix ℤ) u) ^ s * G.adjMatrix ℤ) u u) ∧
    (∀ j, ∑ a, ((del (G.adjMatrix ℤ) u) ^ j * K.adjMatrix ℤ) a u
      = ∑ a, ((del (G.adjMatrix ℤ) u) ^ j * G.adjMatrix ℤ) a u)
```
- `card_similar_of_hypo`, `hypo_traces` (hypomorphic graphs, one of them H1: equal traces and
  totals of adjacency powers, through checked `closed_tie` and `pm_rows`).

## 3. What each step returned

1. **Candidate isomorphisms.** A map `G → K` preserving `P` is an `α ∈ Γ` with (fix) `αA = A`,
   `ραB = B`, or (swap) the same after composing with `τ`. So: pair-preserving isomorphism ⟺
   `ρ ∈ S_B · S_A` (`odd_iso_of_cond`, `split_of_pairIso`). For `α ∈ ⟨ρ, τ⟩`: `σ^a` works only
   if `ρA = A`; `σ^a τ` composed suitably works iff `B = σA` (`split_of_half`). The dihedral
   group alone decides nothing else.
2. **Why pair-preserving is no loss.** If `f : G ≅ K` then `G − f⁻¹u ≅ K − u = G − u` and
   `G − f⁻¹u' ≅ K − u' ≅ G − u'` (through `ρ`, `reattach_pair_cards`); `h1_card_similar` puts
   both preimages in `P`. Hence `odd_iso_iff`.
3. **Deck.** `Hypomorphic` gives only a bijection `σ₀`, not identical alignment. The checked
   normal form applies to `K.comap σ₀`, not to `K`; it yields traces and totals
   (`hypo_traces`), hence by `share_del_ties` the four ties of `reattach_walk_twin`. In the
   target's setting these read (derived from the compiled form, `N_K(u) = ρ⁻¹N_G(u)`): for every
   length, the walks of `G − u` from `ρ⁻¹N(u)` to itself, and from anywhere to `ρ⁻¹N(u)`, are as
   many as for `N(u)`. Equivalent pair-card form (**derived**, Schur complement at `u'`, not
   compiled): `⟨1_A, A_X^k 1_{τA}⟩ = ⟨1_A, A_X^k 1_{τρA}⟩` for all `k`. Under `Split` all of this
   is automatic, so it cannot separate.
4. **Residual.** `OddSplitTarget`. Double-coset form (**derived**): with `τ₀ = τ|_X ∈ Γ`,
   `G = X +_{τ₀} A`, `K = X +_{τ₀ρ} A`, and `Split ⟺ τ₀ρ ∈ S_A τ₀ S_A`; here `τ₀ρ = σ⁻¹τ₀σ`,
   so `Split` holds if some conjugator `cσ`, `c ∈ C_Γ(τ₀)`, lies in `S_A`. If the card `G − u`
   has no automorphism fixing `u'` except the identity (`S_A = 1`), `Split ⟺ ρB = B ⟺ K = G`:
   then the target says that a rigid card with a pair-card of odd dihedral symmetry never
   yields a hypomorph other than `G` itself.

## 4. Flaw checks

- No hypothesis asserts a conclusion. `odd_iso_iff`, `h1_reattach_iff`, `h1_cardmap_iff`,
  `h1_card_similar` take H1 only; `reattach_walk_twin` takes H1 and `Hypomorphic`.
- `Split` is not vacuous and not automatic: `ρ = 1` satisfies it (`β = 1`); by `odd_iso_iff`
  it fails exactly when `K ≇ G`.
- `OddSplitTarget` is equivalent to `OddTwistTarget` (compiled), hence still an instance of the
  conjecture (`oddTwistTarget_of_rc`); it is not smaller in strength, only in form.
- `h1_card_similar` at `x = τu` is consistent (`Φ = τ`).
- `pseudo_walks` is a general-graph fact (classical: Godsil–McKay 1981 type, literature
  attribution UNVERIFIED); novelty in the repo: round 46 treated pseudo-similar *pairs* without
  H1, round 70 the widow tie; a grep of `notes/` and of the r70 base found no one-card trace
  argument and no statement like `h1_card_similar` (not an exhaustive search).
- No small-n search was run; nothing here was tested on leaf graphs.

## 5. Sanity: tournaments, hypergraphs; type of the residual

- **Tournaments.** `walk_unique` extracts the walk numbers at `u` from
  `(1 + hits)·(1 + hits)`; for a non-symmetric matrix the totals give only (in-hits)·(out-walks),
  so the step fails (whether pseudo-similar vertices of a tournament can actually differ in
  out-walk numbers was not checked: UNVERIFIED). `pow_symm`, `del_symm`, `hit_dot` use symmetry
  too. H1 needs an involutive automorphism; a tournament has none.
- **Hypergraphs / infinite graphs.** No adjacency matrix with these trace identities; traces and
  totals are finite sums.
- **Not CFI-type:** the ℤ₂-twist class is trivial, `τ₀ρ = σ⁻¹τ₀σ` (H¹(ℤ₂, ℤ_m) = 0 for odd `m`);
  `K ≅ X +_{τ₀} (σA)` has the same involution `τ` as `G` (derived). **Not Stockmeyer-type:** no
  2-power tower, `ρ` is odd. It is the Kocay 1984 shape: one shared card, a partial automorphism
  `ρ` of it (automorphism of `G − u − u'`) carrying one neighbourhood to the other, obstruction =
  `ρ` not in a product of two stabilisers.

## 6. Exact blocker and next obligation

Blocker (fully quantified, elaborates in the draft): `OddSplitTarget` above. In words: H1,
`ρ ∈ Aut(G − P)` odd and inverted by `τ`, cards off the pair matched by a bijection
(`hypo_pair`), `ρ⁻¹N(u)` a walk twin of `N(u)` in `G − u` (`reattach_walk_twin`); show
`ρ ∈ S_B · S_A`.

Next formal obligations, in order of cost (none attempted):
1. `H1 (reattach G u (fun z => G.Adj u (ρ z))) (τ * ρ)` under the hypotheses of the target
   (**derived** route: transport H1 along `comap`; H1 for an identically aligned twin from equal
   walk vectors; `τ * ρ` is an automorphism of `K` conjugate to `τ`, uniqueness by
   `h1_walk_pair`). Consumer: the three criteria of §2 with `G` and `K` exchanged, i.e. the
   symmetric form `τ₀ ∈ S'·τ₀ρ·S'` of the residual.
2. One card map `f` at a vertex `z ∉ P` that fixes `u` and `u'` and extends over `z` to an
   automorphism of `X` gives `Split` (**derived**: sizes force `fA = A`, `fB = ρ⁻¹B`). The
   missing input is Kocay's Lemma 1.5 mechanism: a card invariant that recognises `N_X(z)` and
   pins `u, u'` in the card `G − z`. No candidate invariant is known under H1; degree does not
   do it.
3. Not recommended: splitting on `S_A = 1` or on "`N(u)` walk-named in `G − u`" (side classes
   whose negation nothing consumes).
