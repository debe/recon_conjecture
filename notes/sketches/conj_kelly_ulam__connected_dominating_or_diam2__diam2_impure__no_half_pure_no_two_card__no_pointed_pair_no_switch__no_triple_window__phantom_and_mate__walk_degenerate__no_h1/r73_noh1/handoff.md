# Round 73 handoff, line NOH1 (Kocay and walk tools on the no-H1 leaves)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifact in Scratch, plus paper remarks marked **derived**. `<N>` = this step directory
(D-noH1); leaves = `<N>__no_pair_rigid` (D, frozen, id 188 chars) and its dominating-edge twin
(E, frozen, id 198 chars). `<R>` = `…__h1_cyclic__no_rigid_connected__r`. 2026-12-27.

## 0. Verdict

- **No reduction that shrinks the leaf.** The round 60–72 tools that do not need H1 give exact
  *forms* of the leaf, not a smaller statement. Three compiled reasons:
  1. `faithfulClass_iff`: the route "one degree-faithful card towards every hypomorph" (the
     hypothesis of `R72K.iso_of_degFaithful`) holds on a class iff the class is reconstructible
     **and** every member has a vertex all of whose card isomorphisms are induced by `Aut G`
     (`degFaithful_iff`, `selfFaithful_iff`). The step never sees more of a hypomorph than its
     isomorphism type.
  2. `walk_kocay`: for a card map `f : G − z → K − z'` between hypomorphic graphs and `x ≠ z`,
     `f x` has in `K` the walk numbers of `x` in `G` iff `(Bʲ δ)(x) = 0` for all `j`, with
     `B = del A_G z` and `δ = dg K ∘ f − dg G` the degree defect. So walk profiles (the content of
     `pseudo_walks`) pin a vertex exactly at the zeros of the Krylov span of the defect; `j = 0`
     is Kocay's degree test. Walk data asks for more than degree-faithfulness, never less.
  3. `gram_iff_ties`: the Hagos data located at the deleted vertex (closed-walk and walk series of
     `z`) is equivalent to the linear ties `1ᵀBʲN' = 1ᵀBʲN` and the quadratic ties
     `N'ᵀBʲN' = NᵀBʲN` of the pulled-back neighbourhood. The linear part is what the checked WR
     class uses; the quadratic part is not used by any ancestor clause.
- **A reduction is available in kernel-checkable shape, and I recommend not submitting it.**
  New `G`-only reconstructible classes `GramRigid ⊆ ApexWalkDet ⊆ ApexHagosDet` (all three class
  theorems compile); `leafD_split`, `leafE_split`: reconstruction of `leaf ∧ ¬ApexHagosDet`
  implies the frozen leaf statement. Side-class rule (round 59): the non-trivial child
  `leaf ∧ ¬ApexHagosDet` is **not consumed** (no compiled statement uses `¬ApexHagosDet`), and
  neither side is known non-empty. Status of the split: undecided, like `pin_x`, `y`,
  `walk_diag`, `wf`. The PC+ screen of r59 does not apply (the proof uses the Hagos ties, hence
  all `n` cards).
- **Exact blocker** (§5): unchanged in substance; now typed as `KocayClass C` with
  `S_leaf ↔ KocayClass C` compiled against both frozen statements (`leafD_forms`, `leafE_forms`).

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/<N>/r73_noh1.lean` (6225 lines, sha256 `e382343f…afba4adb`) =
  header (6 imports, 11 lines) + `r72_kocay.lean` without its three import lines (verbatim,
  lines 12–5466) + the round 73 part (namespace `Recon.Scratch.R73N`, marker
  `ROUND 73 ADDITIONS` at line 5468, 759 lines). `<R>/r72_kocay.lean` is untouched.
- Archives here: `r73_noh1.lean.txt` (byte-identical), `part_r73_additions.lean.txt`,
  `header.lean.txt`, `build.sh`, `compile.log`, `axioms.log`, `names.txt`.
- Imports: `Mathlib`; checked `L_kelly_hom_count`, the checked walk_diag module (as r68–r72),
  checked `L_…phantom_and_mate__walk_rigid_apex` (new here: `u`, `u_eq`, `row_id`); the two frozen
  statement modules `S_…walk_degenerate__no_h1__no_pair_rigid` (D and E).
- Checked declarations used by the new part: `del`, `del_apply`, `cc`, `ww`, `tr`, `WW`, `good`,
  `card_tr`, `hagos_induction`, `submatrix_pow_equiv` (walk_degree_corank_one); `cardTransport`,
  `comapIso` (walk_diag); `u`, `u_eq`, `row_id` (walk_rigid_apex). Scratch declarations reused
  from the verbatim part: `R70M.first_hit`, `del_pow_col`, `hit_unique`, `reattach`,
  `reattach_off`, `reattach_at`; `R71O.pseudo_walks`; `R72K.CardMap`, `dg`, `dg_sum`,
  `kocay_iff`, `iso_iff_kocayDeg`, `KocayDeg`, `DegFaithful`, `iso_of_degFaithful`,
  `cardMap_of_card`; `R68F.IsoOff`, `perm_apply_inv`.
- Command: `cd lean && borg schedule run --label r73n -- lake env lean
  Recon/Scratch/<N>/r73_noh1.lean` → exit 0, **0 errors**, 24 warnings (all inherited, the last
  at line 4048; the new part has none). `build.sh` reproduces assembly, compile and axiom report
  (re-run by me: "compile exit 0", 24 warnings, no non-standard axiom line, 0 `sorryAx`).
- Axioms: 33 new declarations, each `[propext, Classical.choice, Quot.sound]` (`axioms.log`). A
  deliberate false `example` appended to the axiom file was reported as the only error, so the
  compile does elaborate the file.
- Whole proofs compile. Statement-only: the `def`s `KocayClass`, `FaithfulClass`,
  `SelfFaithfulClass`, `GramRigid`, `ApexWalkDet`, `ApexHagosDet` (definitions). No placeholder.
  Not gate-shaped (Scratch namespaces, verbatim Scratch base).
- Process notes. Iteration used a private `.olean` of `r72_kocay.lean` in the scratchpad
  (catalogue tip P6; 3 s per compile). The trusted statement text was read with `desk.py status`
  and `Read`. Two shell commands were blocked by `protect.py`: an inline script that opened a
  step record (I used `desk.py status` instead), and the heredoc that was to write this note
  (unparseable for the hook; the note was then written with the Write tool, target path in
  `notes/sketches`). No tracked file edited.

## 2. Compiled names (namespace `R73N`), no H1 anywhere

Hagos ties without H1:
```lean
theorem aligned_ties (hn : 3 ≤ n) (G K) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (g : ∀ x, Recon.card G x ≃g Recon.card K x) :
    (∀ k v, (K.adjMatrix ℤ ^ k) v v = (G.adjMatrix ℤ ^ k) v v) ∧
    (∀ k v, ∑ b, (K.adjMatrix ℤ ^ k) v b = ∑ b, (G.adjMatrix ℤ ^ k) v b)
theorem hypo_ties (hn : 3 ≤ n) (G K) [..] (σ₀ : Equiv.Perm (Fin n))
    (hσ : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K (σ₀ x))) : … at `σ₀ v` …
theorem cardmap_profile (hn : 3 ≤ n) (G K) [..] (hyp : Recon.Hypomorphic G K) (x y : Fin n)
    (f : Equiv.Perm (Fin n)) (hf : CardMap G K x y f) :
    (∀ k, (K.adjMatrix ℤ ^ k) y y = (G.adjMatrix ℤ ^ k) x x) ∧
    (∀ k, ∑ b, (K.adjMatrix ℤ ^ k) y b = ∑ b, (G.adjMatrix ℤ ^ k) x b)
```
`cardmap_profile` is the no-H1 half of `R72K.hypo_card_iff_profile`: *every* card map between
hypomorphic graphs joins walk twins (Hagos along `σ₀`, then `pseudo_walks` inside `K`).

Walk form of Kocay's Lemma 1.5:
```lean
theorem walk_kocay_mat (A A' : Matrix (Fin n) (Fin n) ℤ) (z a : Fin n) (ha : a ≠ z)
    (hdel : del A' z = del A z) (hz : ∀ k, ∑ b, (A' ^ k) z b = ∑ b, (A ^ k) z b) :
    (∀ k, ∑ b, (A' ^ k) a b = ∑ b, (A ^ k) a b) ↔
      ∀ j, ((del A z) ^ j * A') a z = ((del A z) ^ j * A) a z
theorem walk_kocay (hn : 3 ≤ n) (G K) [..] (hyp : Recon.Hypomorphic G K) (z z' : Fin n)
    (f : Equiv.Perm (Fin n)) (hf : CardMap G K z z' f) (x : Fin n) (hx : x ≠ z) :
    (∀ k, ∑ b, (K.adjMatrix ℤ ^ k) (f x) b = ∑ b, (G.adjMatrix ℤ ^ k) x b) ↔
      ∀ j, ∑ y, ((del (G.adjMatrix ℤ) z) ^ j) x y * (dg K (f y) - dg G y) = 0
```
Variants: `walk_kocay_core` (tie at `z` as a hypothesis; no symmetry, no deck),
`walk_kocay_self` (`K = G`: card-similar or pseudo-similar vertices of one graph, any `n`),
`walk_kocay_aligned` (identically aligned twin: left side reads "`f x` is a walk twin of `x` in
`G`"), `fixed_krylov` (aligned: the Krylov span of the defect vanishes at every fixed point of
the card map), `noniso_defect` (a non-isomorphic `K` has a moved degree at every card map).
Helpers: `cardmap_dg_sub`, `cardmap_del`, `row_mul_sum`, `gram_quad_form`, `dg_iso`.

Gram ties at one card:
```lean
theorem quad_tie_mat (A A') (z) (hA : A z z = 0) (hA' : A' z z = 0) (hdel : del A' z = del A z) :
    (∀ k, (A' ^ k) z z = (A ^ k) z z) ↔
      ∀ j, (A' * (del A z) ^ j * A') z z = (A * (del A z) ^ j * A) z z
theorem gram_iff_ties (A A') (z) (hA) (hA') (hdel) :
    ((∀ k, (A' ^ k) z z = (A ^ k) z z) ∧ (∀ k, ∑ b, (A' ^ k) z b = ∑ b, (A ^ k) z b)) ↔
    ((∀ j, ∑ b, (A' * (del A z) ^ j) z b = ∑ b, (A * (del A z) ^ j) z b) ∧
     (∀ j, (A' * (del A z) ^ j * A') z z = (A * (del A z) ^ j * A) z z))
theorem card_gram_ties (hn : 3 ≤ n) (G K) [..] (hyp) (z z') (f) (hf : CardMap G K z z' f) :
    (L) ∧ (Q) for A' = (K.adjMatrix ℤ).submatrix f f, B = del (G.adjMatrix ℤ) z
```
`quad_tie_mat` is the first-return decomposition and its inversion (new); the linear half of
`gram_iff_ties` is the checked `u_eq` / `row_id`.

Exactness and class forms:
```lean
theorem selfFaithful_iff (G) (z) : DegFaithful G G z ↔
    ∀ z' f, CardMap G G z z' f → ∀ a b, G.Adj (f a) (f b) ↔ G.Adj a b
theorem degFaithful_iff (G K) (hyp : Recon.Hypomorphic G K) (z) :
    DegFaithful G K z ↔ Nonempty (G ≃g K) ∧ DegFaithful G G z
def KocayClass (C) : Prop := ∀ n, 3 ≤ n → ∀ G, C n G → ∀ K, Recon.Hypomorphic G K → KocayDeg G K
theorem classRecon_iff_kocay (C) : Recon.ClassReconstructible C ↔ KocayClass C
theorem faithfulClass_iff (C) :
    FaithfulClass C ↔ Recon.ClassReconstructible C ∧ SelfFaithfulClass C
theorem leafD_forms : ∃ C, S_<D leaf> = Recon.ClassReconstructible C ∧
    (S_<D leaf> ↔ KocayClass C) ∧ (FaithfulClass C ↔ S_<D leaf> ∧ SelfFaithfulClass C)
theorem leafE_forms : (the same against S_<E leaf>)
```
The pins use `rfl` against the trusted statement modules, so `C` is the frozen leaf body.

Candidate classes:
```lean
def GramRigid (n) (G) : Prop := ∃ x, ∀ ν : Fin n → ℤ, ν x = 0 → (∀ y, ν y = 0 ∨ ν y = 1) →
    (L for ν) → (Q for ν) → ∃ ψ, IsoOff G G x ψ ∧ ∀ y, y ≠ x → (G.Adj x (ψ y) ↔ ν y = 1)
def ApexWalkDet (n) (G) : Prop := ∃ x, ∀ K, (K = G off x) →
    (∀ k, (K.adjMatrix ℤ ^ k) x x = (G.adjMatrix ℤ ^ k) x x) →
    (∀ k, ∑ b, (K.adjMatrix ℤ ^ k) x b = ∑ b, (G.adjMatrix ℤ ^ k) x b) → Nonempty (G ≃g K)
def ApexHagosDet (n) (G) : Prop := ∃ x, ∀ K, (K = G off x) →
    (∃ π : Equiv.Perm (Fin n), π x = x ∧ ∀ k v,
      (K.adjMatrix ℤ ^ k) (π v) (π v) = (G.adjMatrix ℤ ^ k) v v ∧
      ∑ b, (K.adjMatrix ℤ ^ k) (π v) b = ∑ b, (G.adjMatrix ℤ ^ k) v b) → Nonempty (G ≃g K)
theorem gramRigid_reconstructible : Recon.ClassReconstructible GramRigid
theorem apexWalkDet_reconstructible : Recon.ClassReconstructible ApexWalkDet
theorem apexHagosDet_reconstructible : Recon.ClassReconstructible ApexHagosDet
theorem gramRigid_iff_apex (n) (G) : GramRigid n G ↔ (ApexWalkDet with conclusion "K is G up to
    an automorphism ψ of the card G - x")
theorem gramRigid_sub_apex, apexWalkDet_sub_hagos        -- the two inclusions
theorem apex_split (C) : Recon.ClassReconstructible (fun n G => C n G ∧ ¬ ApexHagosDet n G) →
    Recon.ClassReconstructible C
theorem leafD_split : ∃ C, S_<D leaf> = Recon.ClassReconstructible C ∧
    (Recon.ClassReconstructible (fun n G => C n G ∧ ¬ ApexHagosDet n G) → S_<D leaf>)
theorem leafE_split : (the same against S_<E leaf>)
```
(`K = G off x` abbreviates `∀ a b, a ≠ x → b ≠ x → (K.Adj a b ↔ G.Adj a b)`; decidability in
the three `def`s is classical.) `ApexHagosDet` reads: one card plus the whole Hagos data
determines `G`; it uses all of the Hagos data that one card map transports. No literature
source found for it (UNVERIFIED).

## 3. What the brief asked, answered

1. **Structure of a hypomorph without H1.** The checked normal forms that I read
   (`found_pinned_normal_form`, `found_pair_deletion_descent`, `found_pinned_pair_separation`)
   take a common involutive automorphism, so they give nothing on a graph without a suitable
   involution; what applies without H1 is `hagos_induction`. In card-map form (compiled): every
   hypomorph is, up to isomorphism, a one-vertex re-attachment of `G` at any chosen `x` whose new
   neighbourhood `N'` satisfies (L) and (Q) (`card_gram_ties`), with a walk-profile bijection
   fixing `x` (the proof of `apexHagosDet_reconstructible`). Derived, not compiled: (L) ∧ (Q) for
   all `j` is equivalent to a real orthogonal `Q` commuting with `B`, `Q1 = 1`, `Q 1_N = 1_N'`
   (Johnson–Newman 1980, UNVERIFIED here). In the H1 line the corresponding symmetry is the involution
   `τ`; whether the two are related beyond this analogy was not checked.
2. **Do `kocay_iff` and `pseudo_walks` produce degree-faithful card maps?** No.
   `degFaithful_iff` and `faithfulClass_iff` (§0.1). Per vertex, `walk_kocay` (§0.2): keeping the
   walk profile at `x` is a stronger condition than keeping the degree at `x`, and both are
   properties of the unknown defect `δ`; there is no independent source for either. Derived
   reading: the profile displacement is `Π_K(f x) − Π_G(x) = t·W_z(t)·((I − tB)⁻¹δ)(x)`.
3. **Residual.** §5.
4. **Reduction available / consumed.** §0, second bullet. Derived, not compiled:
   `WR ⊆ ApexHagosDet` (the `π`-ties at `k = 1` give the card-degree balance of the WR clause, the
   ties at `x` give its linear walk tie, so `δ = 0`), hence `¬ApexHagosDet` would subsume the
   leaf's `¬WR` conjunct. A gate version needs this inclusion compiled against the WR clause text,
   and a use for `¬ApexHagosDet`; the second is missing.

## 4. Trap list

- **Tournaments.** `kocay_iff`, `degFaithful_iff`, `faithfulClass_iff`, `walk_kocay_mat` and
  `walk_kocay_core` are bookkeeping and transfer (scores for degrees; `walk_kocay_mat` has no
  symmetry hypothesis). They assert no reconstructibility, so Stockmeyer's pairs do not
  contradict them. `aligned_ties`, `cardmap_profile`, `card_gram_ties` and the three class
  theorems do not transfer as proved: `good` and `pseudo_walks` take a symmetric matrix.
- **k-uniform hypergraphs, k ≥ 3.** Nothing transfers: the degree of a card vertex does not
  determine its link at the deleted vertex, so `kocay_iff` already fails; all walk statements are
  about adjacency matrices.
- **Infinite graphs.** Every step counts over `Fin n` (`pred_at_hole`, degree sums,
  `hagos_induction`).
- **n = 2.** Derived: `K₂ ∈ ApexWalkDet 2` (a vertex added to `K₁` with one closed 2-walk is
  joined to it), and `K₂` is not reconstructible at `n = 2`. The class theorems are stated through
  `ClassReconstructible` (`3 ≤ n`) and use `hn` in `hagos_induction` only (through
  `aligned_ties`); `cardmap_profile` is false at `n = 2` (`K₂`, `2K₁`).

## 5. Exact blocker and the next missing lemma

For each leaf line, with `C` the frozen body (`leafD_forms`, `leafE_forms`):

`KocayClass C`, that is
`∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ∀ K : SimpleGraph (Fin n), Recon.Hypomorphic G K → ∃ (z z' : Fin n) (f : Equiv.Perm (Fin n)), CardMap G K z z' f ∧ ∀ x, x ≠ z → dg K (f x) = dg G x`.

It is equivalent to the leaf statement (compiled), so it is a form, not a reduction. The first
`G`-only statement that would close both leaves with a compiled consumer
(`apexHagosDet_reconstructible`), fully quantified, **open, truth unknown**:

`∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ApexHagosDet n G`.

I have no argument for it and none against it; no leaf member is known to test it on. Its
failure at a member `G` means: at every vertex `x` some one-vertex re-attachment `K ≇ G` at `x`
has a walk-profile bijection fixing `x`. Adding further deck-derived necessary conditions on `K`
(Kelly counts through `x`, the other cards) produces a ladder of larger classes whose top is the
leaf statement itself (the `PRk_top` pattern of r59), so a longer ladder is not progress.

## 6. Suggested ledger notes (not run)

- `dead-end` on both no-H1 leaves, reason `missing_lemma`: "r73: Kocay 1.5 and walk profiles
  without H1 give exact forms only (faithfulClass_iff, walk_kocay, gram_iff_ties, compiled
  locally); candidate split off ApexHagosDet compiles but its remainder is not consumed. See
  notes/sketches/<N>/r73_noh1/handoff.md."
- Do not submit `leafD_split` / `leafE_split` as a reduction unless a consumer of
  `¬ApexHagosDet` or a member on either side appears.
