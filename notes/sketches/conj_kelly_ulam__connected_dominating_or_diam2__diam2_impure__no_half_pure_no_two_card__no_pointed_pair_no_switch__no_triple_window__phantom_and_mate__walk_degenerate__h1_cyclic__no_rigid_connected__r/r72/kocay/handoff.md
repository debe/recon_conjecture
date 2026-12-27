# Round 72 handoff, line KOCAY (Kocay's Lemma 1.5 mechanism for the two moved-card targets)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifacts in Scratch, and paper remarks marked **derived**. `<R>` = this step directory;
leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-27.

Setting (as r71): integral H1 for `τ`, `u` moved, `u' = τu`, `P = {u, u'}`, `X = G − P`,
`Y = G − u`. `K` is `G` with `u` re-attached: through `ρ ∈ Aut(X)` (odd branch,
`N_K(u) = ρ⁻¹N(u)`), or as the `τ'`-mirror of a widow twin `v` (mirror branch). `σ₀` is the
bijection of `Hypomorphic G K`.

## 0. Verdict

- **Neither target is compiled; truth still unknown.** Both are now in split form and in an
  exact Kocay form (compiled equivalences, both directions):
  `mirrorTarget_iff_split : MirrorTarget ↔ MirrorSplitTarget`,
  `oddSplitTarget_iff_kocay : OddSplitTarget ↔ OddKocayTarget`.
- **Correction of the round brief (compiled).** The hypomorphism does *not* give a card map
  `G − z ≅ K − z` at every `z ∉ P`. It gives `G − z ≅ K − σ₀z`, and
  `hypo_card_iff_profile`: `G − x ≅ K − y` iff `y` has in `K` the walk numbers of `x` in `G`
  (so `σ₀` is the walk-profile matching, unique up to `τ`). Same-vertex cards match exactly at
  the *still* vertices (`still_iff_hits`). `hypo_pair` pins `σ₀` on `P`; it says nothing about
  where a card map off the pair sends `u, u'`.
- **Round 71 obligation 1 is compiled**: `hypo_h1` (a hypomorph of an integral-H1 graph is
  integral-H1 with involution `σ₀ τ σ₀⁻¹`), through `h1_of_aligned` and `h1_comap`.
- **Round 71 obligation 2 is compiled as an exact criterion**: `split_iff_kocayPin` (`ρ` splits
  iff one card map off the pair fixes or swaps `u, u'` and carries `N_X(z)` onto `N_X(z')`;
  membership of `z` in `N(u)`, `N(u')` is forced by counting).
- **Kocay's Lemma 1.5 in exact form** (`kocay_iff`, no H1): a card map is an isomorphism iff it
  keeps ambient degrees. So "a card invariant recognising `N(z)`" exists for a card map iff
  that map is degree-preserving; nothing finer than degree is needed and nothing coarser works.
- **Partial pin with H1-type content** (`still_pin`): at a still vertex, `f⁻¹u` is a walk twin
  of `u` inside the card `G − z`. This is the answer to step 1 of the brief: `u` is recognised
  in the card by its walk profile *of the card*, not of `G`; no such statement for `N(z)`.
- **`oddSplit_of_still`, `mirrorSplit_of_still`** (X = still ∧ named ∧ ext at one `z ≠ u`), and
  the unconditional-in-`G` forms `oddSplit_of_degFaithful`, `mirrorSplit_of_degFaithful`.
- **Obstruction (compiled + derived, §4).** Degree-level recognition of `N(z)` is excluded on
  the leaf (`degSep_level_half_pure`). Beyond degree, the walk profile of a card is preserved at
  the identity exactly at signed-walk ties (`card_walk_tie_iff`): the round 65–66 wall.

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r72_kocay.lean` (5458 lines, sha256 `d1caa91d…94cea6b6`) =
  `r71_odd.lean` verbatim (lines 1–4437, `cmp` identical, r71 file untouched) + the round 72
  part after the marker `ROUND 72 ADDITIONS` (namespace `Recon.Scratch.R72K`, 1021 lines).
- Archives here: `r72_kocay.lean.txt`, `part_r72_additions.lean.txt`, `build.sh`,
  `compile.log`, `axioms.log`, `axioms_tail.txt`, `names.txt`.
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module (as r68–r71).
  Checked declarations used by the new part: `H1`, `del`, `del_apply`, `submatrix_pow_equiv`,
  `sym_part`, `closed_tie`, `cardTransport`, `wv`; through r70/r71: `aligned_facts` (`pm_rows`),
  `first_hit`, `hit_unique`, `widow_core_sum`, `share_del_ties`, `pseudo_walks`,
  `h1_walk_pair`, `h1_card_similar`, `h1_reattach_iff`, `odd_iso_iff`, `reattach_walk_twin`.
- Command: `cd lean && borg schedule run --label r72 -- lake env lean
  Recon/Scratch/<R>/r72_kocay.lean` → exit 0, **0 errors**, 24 warnings (all inherited from
  `r71_odd.lean`; the new part has none).
- Axioms: 47 new declarations, each `propext, Classical.choice, Quot.sound` or a subset; no
  `sorryAx` (`axioms.log`).
- Whole proofs compile. Statement-only: the candidate `def`s `CardMap`, `dg`, `KocayDeg`,
  `DegFaithful`, `KocayPin`, `MSplit`, `DegSep` (definitions) and `OddKocayTarget`,
  `MirrorSplitTarget` (truth unknown). No placeholder. Not gate-shaped.
- Process notes: iteration used a temporary `.olean` of the base in the scratchpad (deleted with
  the session). One compound shell command that mixed a `grep` of a checked file with scratch
  writes was blocked by `protect.py`; I ran the compile alone and did not read the checked file
  in that step. Before the block I had read `H1` and the walk_diag header with shell `grep`/`sed`
  (read-only) instead of the Read tool. The leaf text was read with `desk.py status`. No tracked
  file edited.

## 2. Compiled names (namespace `R72K`)

Kocay 1.5, any two graphs (no H1):
```lean
def CardMap (G K : SimpleGraph (Fin n)) (z z' : Fin n) (f : Equiv.Perm (Fin n)) : Prop :=
  f z = z' ∧ ∀ a b, a ≠ z → b ≠ z → (K.Adj (f a) (f b) ↔ G.Adj a b)
noncomputable def dg (G) (x : Fin n) : ℤ := ((G.neighborSet x).ncard : ℤ)
lemma cardmap_adj_iff_deg (hf : CardMap G K z z' f) (x) (hx : x ≠ z) :
    (K.Adj z' (f x) ↔ G.Adj z x) ↔ dg K (f x) = dg G x
theorem kocay_iff (hf : CardMap G K z z' f) :
    (∀ a b, K.Adj (f a) (f b) ↔ G.Adj a b) ↔ ∀ x, x ≠ z → dg K (f x) = dg G x
theorem iso_iff_kocayDeg (hn : 0 < n) (G K) : Nonempty (G ≃g K) ↔ KocayDeg G K
theorem iso_of_degFaithful (G K) (hyp : Recon.Hypomorphic G K) (z) (hz : DegFaithful G K z) :
    Nonempty (G ≃g K)
```
Helpers: `dg_sum`, `pred_at_hole` (a permutation preserving a predicate off one point preserves
it there), `cardMap_of_card` (a card isomorphism of the hypomorphism as a permutation),
`exists_third`.

Odd branch:
```lean
theorem split_of_cardmap_fix (G) (u w) (hw : w ≠ u) (ρ) (hρ : IsoOff2 G G u w ρ) (z z')
    (hz : z ≠ u) (hz' : z ≠ w) (f) (hf : CardMap G (reattach G u (fun y => G.Adj u (ρ y))) z z' f)
    (hfu : f u = u) (hfw : f w = w)
    (hX : ∀ y, y ≠ z → y ≠ u → y ≠ w → (G.Adj z' (f y) ↔ G.Adj z y)) : Split G u w ρ
theorem split_of_cardmap  -- H1; f fixes OR swaps u, τ u (swap case: f * τ at the card τ z)
theorem cardmap_of_split  -- converse: β is such a card map at every z off the pair
def KocayPin (G) (u w) (ρ) : Prop := ∃ z z' f, z ≠ u ∧ z ≠ w ∧
    CardMap G (reattach G u (fun y => G.Adj u (ρ y))) z z' f ∧
    ((f u = u ∧ f w = w) ∨ (f u = w ∧ f w = u)) ∧
    ∀ y, y ≠ z → y ≠ u → y ≠ w → (G.Adj z' (f y) ↔ G.Adj z y)
theorem split_iff_kocayPin (hn : 3 ≤ n) (G) (τ) (h1 : H1 G τ) (u) (hu : τ u ≠ u) (ρ)
    (hρ : IsoOff2 G G u (τ u) ρ) : Split G u (τ u) ρ ↔ KocayPin G u (τ u) ρ
theorem split_iff_kocayDeg  -- Split ↔ KocayDeg G (reattach …)
theorem oddSplit_of_degFaithful
def OddKocayTarget : Prop   -- OddSplitTarget with conclusion KocayPin G u (τ u) ρ
theorem oddSplitTarget_iff_kocay : OddSplitTarget ↔ OddKocayTarget
```

Mirror branch:
```lean
def MSplit (G) (τ : Fin n ≃ Fin n) (u v : Fin n) (τ' : Equiv.Perm (Fin n)) : Prop :=
  ∃ α : Equiv.Perm (Fin n), IsoOff G G u α ∧ α (τ u) = v ∧
    ∀ z, z ≠ u → z ≠ τ u → (G.Adj v (τ' (α z)) ↔ G.Adj u z)
theorem mirror_iso_iff (G) (τ) (h1 : H1 G τ) (u v) (τ') (hvu : v ≠ u) (h1' : τ' u = v)
    (hinv : ∀ x, τ' (τ' x) = x)
    (haut : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v → (G.Adj (τ' x) (τ' y) ↔ G.Adj x y)) :
    Nonempty (G ≃g reattach G u (fun z => (z = v ∧ G.Adj u (τ u)) ∨ (z ≠ v ∧ G.Adj v (τ' z))))
      ↔ MSplit G τ u v τ'
def MirrorSplitTarget : Prop  -- MirrorTarget with conclusion MSplit G τ u v τ'
theorem mirrorTarget_iff_split : MirrorTarget ↔ MirrorSplitTarget
theorem mirrorSplit_of_degFaithful
```
Helpers: `h1_aut_fibre` (every automorphism of an integral-H1 graph maps `x` into `{x, τx}`),
`mirror_aut` (`τ'` is an automorphism of the mirror re-attachment). `mirror_iso_iff` needs no
walk-twin hypothesis and no deck; `α (τ u) = v` comes from `h1_aut_fibre` applied to
`α⁻¹ τ' α`. Reading (derived): `G ≅ K_M` iff the pair-card `G − {u, τu}` with the two marked
sets `N(τu), N(u)` is isomorphic to the pair-card `G − {u, v}` with `N(v), τ'N(v)`.

H1 of the hypomorph; the profile matching; still vertices:
```lean
theorem h1_of_aligned (hn : 3 ≤ n) (G K) (τ) (h1 : H1 G τ)
    (g : ∀ x, Recon.card G x ≃g Recon.card K x) : H1 K τ
theorem h1_comap (K) (σ : Equiv.Perm (Fin n)) (τ : Fin n ≃ Fin n) (h : H1 (K.comap σ) τ) :
    H1 K (σ * (τ : Equiv.Perm (Fin n)) * σ⁻¹)
theorem hypo_h1 (hn : 3 ≤ n) (G K) (τ) (h1 : H1 G τ) (σ₀ : Equiv.Perm (Fin n))
    (hσ : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K (σ₀ x))) :
    H1 K (σ₀ * (τ : Equiv.Perm (Fin n)) * σ₀⁻¹)
theorem hypo_card_iff_profile (hn : 3 ≤ n) (G K) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (τ) (h1 : H1 G τ) (hyp : Recon.Hypomorphic G K) (x y : Fin n) :
    (∃ f : Equiv.Perm (Fin n), CardMap G K x y f) ↔
      ∀ k, ∑ b, (K.adjMatrix ℤ ^ k) y b = ∑ b, (G.adjMatrix ℤ ^ k) x b
theorem still_iff_hits (hn : 3 ≤ n) (G K) [..] (τ) (h1 : H1 G τ) (u)
    (hK : ∀ a b, a ≠ u → b ≠ u → (K.Adj a b ↔ G.Adj a b)) (hyp : Recon.Hypomorphic G K)
    (z) (hz : z ≠ u) :
    (∃ f : Equiv.Perm (Fin n), CardMap G K z z f) ↔
      ∀ j, ((del (G.adjMatrix ℤ) u) ^ j * K.adjMatrix ℤ) z u
        = ((del (G.adjMatrix ℤ) u) ^ j * G.adjMatrix ℤ) z u
theorem still_pin (G K) [DecidableRel G.Adj] (u)
    (hK : ∀ a b, a ≠ u → b ≠ u → (K.Adj a b ↔ G.Adj a b)) (z) (f) (hf : CardMap G K z z f) :
    (∀ k, ((del (G.adjMatrix ℤ) z) ^ k) (f⁻¹ u) (f⁻¹ u) = ((del (G.adjMatrix ℤ) z) ^ k) u u) ∧
    (∀ k, ∑ b, ((del (G.adjMatrix ℤ) z) ^ k) (f⁻¹ u) b = ∑ b, ((del (G.adjMatrix ℤ) z) ^ k) u b)
```
Helpers: `aligned_rows`, `wv_unique`, `hypo_rows` (`N^K(σ₀x) = N^G(x)`), `row_first_hit`,
`pseudo_walks_mat` (matrix form of `pseudo_walks`). `still_pin` uses no H1 and no deck.

The Kocay step at a still vertex:
```lean
theorem iso_of_pinned_cardmap (G K) (u) (hK : …K = G off u…) (hdeg : dg K u = dg G u)
    (z z') (hz : z ≠ u) (f) (hf : CardMap G K z z' f) (hfu : f u = u)
    (hY : ∀ y, y ≠ z → y ≠ u → (G.Adj z' (f y) ↔ G.Adj z y)) : Nonempty (G ≃g K)
theorem iso_of_still_named (hn : 3 ≤ n) (G K) [..] (τ) (h1 : H1 G τ) (u) (hK) (hyp) (z)
    (hz : z ≠ u)
    (hstill : ∀ j, ((del (G.adjMatrix ℤ) u) ^ j * K.adjMatrix ℤ) z u
      = ((del (G.adjMatrix ℤ) u) ^ j * G.adjMatrix ℤ) z u)
    (hname : ∀ x, x ≠ z → x ≠ u → ¬ ∀ k, ∑ b, ((del (G.adjMatrix ℤ) z) ^ k) x b
      = ∑ b, ((del (G.adjMatrix ℤ) z) ^ k) u b)
    (hext : ∀ α : Equiv.Perm (Fin n), IsoOff2 G G z u α →
      (∀ y, y ≠ z → y ≠ u → (K.Adj u (α y) ↔ G.Adj u y)) →
      ∀ y, y ≠ z → y ≠ u → (G.Adj z (α y) ↔ G.Adj z y)) : Nonempty (G ≃g K)
theorem oddSplit_of_still    -- … : Split G u (τ u) ρ
theorem mirrorSplit_of_still -- … : MSplit G τ u v τ'
```

Polarity and obstruction:
```lean
def DegSep (G) (u : Fin n) : Prop := ∀ x y, G.Adj u x → y ≠ u → ¬ G.Adj u y →
    (G.neighborSet x).ncard ≠ (G.neighborSet y).ncard + 1
theorem degSep_level_half_pure (G) (h : ∃ u, DegSep G u) : <body of the leaf's negated
    level_half_pure conjunct, copied from `desk.py status`>
theorem card_profile_tie_iff (AG AK : Matrix (Fin n) (Fin n) ℤ) (u a) (ha : a ≠ u)
    (huu : ∀ k, (AK ^ k) u u = (AG ^ k) u u)
    (hrow : ∀ k x, ∑ b, (AK ^ k) x b = ∑ b, (AG ^ k) x b) :
    (∀ k, ∑ b, ((del AK u) ^ k) a b = ∑ b, ((del AG u) ^ k) a b) ↔
      (∀ k, (AK ^ k) a u = (AG ^ k) a u)
theorem card_walk_tie_iff (hn : 3 ≤ n) (G K) [..] (τ) (h1 : H1 G τ)
    (g : ∀ x, Recon.card G x ≃g Recon.card K x) (z x) (hx : x ≠ z) :
    (∀ k, ∑ b, ((del (K.adjMatrix ℤ) z) ^ k) x b = ∑ b, ((del (G.adjMatrix ℤ) z) ^ k) x b) ↔
      (∀ k, (K.adjMatrix ℤ ^ k) x z = (G.adjMatrix ℤ ^ k) x z)
```

## 3. What each step of the brief returned

1. **Walk profiles in the card.** (a) Which card of `K` is `G − z`: the one at the vertex with
   the walk profile of `z` (`hypo_card_iff_profile`); it is `K − z` iff `z` is still
   (`still_iff_hits`). Derived (first-hit expansion through `u'`, not compiled): for `z ∈ X`,
   `N^K_z = N^G_z + t·N_u·(b(ρz) − b(z))` with `b(x)` the series of walks of `X` from `x` into
   `N(u)`; so `z` is still iff `b(ρz) = b(z)` (every `ρ`-fixed vertex is still; if `K ≅ G` by
   `β` with `β⁻¹z ∉ {z, τz}`, then `z` is not still, e.g. `ρ ∈ S_A ∖ S_B`, `β = ρ⁻¹`). (b) Pin of `u`: at a still `z`,
   `f` restricted is an isomorphism `G − {z, f⁻¹u} → G − {z, u}`, so `f⁻¹u` is card-similar to
   `u` inside `G − z` and a walk twin there (`still_pin`). If `τz = z` then `τu` is such a twin
   (so `hname` of `iso_of_still_named` needs `τz ≠ z`). (c) `N(z)`: by `kocay_iff` the only
   invariant that works is ambient degree. Derived: for `α ∈ Aut(Y − z)`,
   `N^Y(αx) − N^Y(x) = t·N^Y_z·(R^{Y−z} e)_x` with `e = 1_{α⁻¹N(z)} − 1_{N(z)}`, and
   `R^{Y−z}` is invertible, so "walk profiles of `Y` preserved" ⟺ `e = 0` ⟺ "degrees of `Y`
   preserved": the walk refinement adds nothing to degree for this step.
2. **Counting over `z`** (derived, not compiled). `G` and `K` agree off `u`; subgraphs through
   `u` avoiding `u'` correspond under `ρ`. So Kelly's lemma for the pair says exactly: for every
   `F` on at most `n − 1` vertices, as many `S ⊆ X` with `G[S ∪ P] ≅ F` as with `K[S ∪ P] ≅ F`
   (isomorphism not rooted at `P`). If every card map off the pair fixed `u` and `u'`, the
   hypothesis would be: the graphs `X` with marked sets `(A, B)` and `(A, ρ⁻¹B)` are
   hypomorphic as marked graphs, and `Split` is their isomorphism. No count identity forces
   `ρ⁻¹B ∈ S_A·B`; the residual is `OddKocayTarget`.
3. **Deliverables.** `oddSplit_of_still` / `mirrorSplit_of_still` (X = still ∧ named ∧ ext),
   `oddSplit_of_degFaithful` / `mirrorSplit_of_degFaithful` (X = one degree-faithful card),
   typed residuals `OddKocayTarget`, `MirrorSplitTarget`.

## 4. Polarity against the leaf

- The residual's negation at the pair is `Split` for `ρ`. Its shape is the second conjunct of
  the leaf's negated `unique_copy_gluing` body (`∀ g ∃ h`, `h` keeps `N(v)`, `g h` keeps
  `N(u)`), which the leaf negates only together with uniqueness of the pair-card. The leaf
  therefore asserts: at every pair, the pair-card has a second copy or some automorphism does
  not split. Same polarity as rounds 64 and 70: the leaf asserts non-rigidity, never `Split`.
- Degree-level recognition of `N(z)` (`DegSep`, the classical sufficient condition for Kocay's
  step; UNVERIFIED attribution: Bondy–Hemminger survey; that `DegSep` gives `DegFaithful` for
  every hypomorph is derived from the deck-determined neighbour-degree multisets, not compiled)
  implies the body of the negated
  `level_half_pure` conjunct, each disjunct vacuously (`degSep_level_half_pure`, compiled). So
  on the leaf every vertex has a neighbour and a non-neighbour of degrees `j + 1`, `j`.
- `hext` in degree form ("every automorphism of the 2-card keeps `G`-degrees") is the last
  conjunct of the negated `pointed_pair_*` bodies; the leaf negates the conjunction, not the
  conjunct. Not consumed in either direction.
- `oddSplit_of_still` is therefore a side statement in the sense of the round 62 brief: its
  hypothesis X is not supplied by the leaf and its negation is not consumed. Do not propose it.

## 5. Flaw checks

- No hypothesis asserts a conclusion. `kocay_iff`, `iso_iff_kocayDeg` are graph facts without
  H1; hence `OddKocayTarget` in degree form would be a restatement of the conjecture instance
  (`RC ⟺ every hypomorph has a degree-preserving card map`). The pinned form `KocayPin` is the
  non-trivial one (counting step), but it is equivalent to `Split`, not weaker.
- `mirror_iso_iff` at `K_M = G`: `α = 1` is not admissible (`α(τu) = v ≠ τu`), consistent: then
  `G` has the automorphism `τ'` with `τ'u = v ∉ {u, τu}`, impossible by `h1_aut_fibre`.
- `hypo_card_iff_profile` at `K = G`: reads `G − x ≅ G − y ⟺` equal walk numbers, which is
  `h1_card_similar` plus `h1_walk_pair`. Consistent.
- `still_iff_hits` at `K = G`: both sides hold for every `z`.
- `iso_of_still_named` is not vacuous for `K = G` (`f = 1`) and its three hypotheses are
  independent in shape; no instance with `K ≠ G` was exhibited (none can be, below a
  counterexample, unless `K ≅ G`). No small-n search was run.
- Tournaments: every degree/count step uses symmetry of adjacency only through
  `share_del_ties` (`still_pin`, `hypo_card_iff_profile`) and through H1 itself (an involutive
  automorphism). `kocay_iff` has a tournament analogue with out-degrees (not checked), so it
  cannot by itself separate graphs from tournaments; the graph-only content is in the H1 part.

## 6. Exact blocker and next obligation

Blocker (fully quantified, elaborates in the draft): `OddKocayTarget`, equivalently
`OddSplitTarget`; and `MirrorSplitTarget`. In words, in the odd setting: some card map
`G − z → K − σ₀z` off the pair fixes or swaps `u, u'` and keeps the degrees of `X`.

Two separate missing inputs, with what is compiled towards each:
1. **Pin.** At a still `z`, `f⁻¹u` is a walk twin of `u` in the card (`still_pin`). Missing:
   (a) existence of a still vertex off the pair (derived: `b(ρz) = b(z)`; open in general),
   and the analogous statement at non-still vertices, where `f` gives only
   `G − {z, f⁻¹u} ≅ G − {σ₀z, u}`; (b) the pin of `u'` (derived: `K − z − u' ≅ G − ρz − u'`,
   so the same argument needs `ρz = z`). `iso_of_pinned_cardmap` shows the pin of `u` alone
   suffices together with input 2.
2. **`N(z)` recognition.** For the pinned `α ∈ Aut(G − {z, u})` with `αN_G(u) = N_K(u)`: show
   `d_{G−u}(αx) = d_{G−u}(x)`. Fully quantified next lemma (candidate, truth unknown, not
   typed in the draft beyond `hext`): under the hypotheses of `OddSplitTarget` and a still
   `z ∉ P` with `u` walk-named in `G − z`, the hypothesis `hext` of `iso_of_still_named` holds.
   No H1 lever is known for it: by §3.1(c) walk profiles reduce to degrees here, and by
   `card_walk_tie_iff` a card-profile comparison at the identity is a signed-walk tie.

Not recommended: proposing `DegSep`, `hname` or `hext` as classes (§4).
