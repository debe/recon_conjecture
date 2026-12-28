# Round 77 handoff, line DECK (the whole deck at once: composites of card maps)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message; no tracked
file edited.** Tags: **[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this
round; **derived** = my paper argument, unreviewed; **evidence** = script on explicit graphs.
`<R>` = this step directory; leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-28.

Setting: `G`, `K` on `Fin n`, `σ` the vertex matching of `Hypomorphic G K`, `f z` a card map
`G − z → K − σ z` for every `z` (`DeckMaps G K σ f`). `comp f z w = (f w)⁻¹ * f z`,
`src σ f z w = (f z)⁻¹ (σ w)`. Aligned normalisation: `π_z = σ⁻¹ * f z` (fixes `z`).

## 0. Verdict

- **Neither target is compiled; truth still unknown.** No contradiction and no weakening of
  `OddSplitTarget` / `MirrorSplitTarget` was obtained.
- **Task 1 [local].** The composite system with exact domains: `comp_two` (`comp f z w` is an
  isomorphism `G − {z, src z w} → G − {src w z, w}`, `z ↦ src w z`, `src z w ↦ w`),
  `comp_cocycle`, `comp_inv`, `comp_gauge`. K-free form: `Cocycle G g`, `realize`,
  `realize_cardMap`, `cocycle_of_deck`, and
  `reconstructible_iff_cocycle : Reconstructible G ↔ ∀ g, Cocycle G g → GaugeTrivial G g`
  (3 ≤ n). Under H1 the trivialising permutation is orbitwise (`gaugeTrivial_orbit`).
- **Task 2, the three suggested consequences, each settled [local]:**
  1. *Some composite preserves a trace / extends to G*: **equivalent to `G ≅ K`**, no H1
     (`comp_trace_iff`: `comp f z w` carries `N(z)` to `N(src w z)` off the deleted vertices iff
     `f z` is an isomorphism; `comp_aut_iso`; `iso_iff_comp_one`). So in a non-isomorphic pair
     every composite at every pair moves both traces (`comp_exotic`). A restatement, both
     directions compiled.
  2. *Degree defects summed over z*: **nothing forced.** All degree information shared by two
     cards is the edge count of the 2-cards (`comp_hole_edges`), which every 2-card isomorphism
     satisfies. Kocay's criterion in deck form: `f z` is an isomorphism iff `π_z` keeps
     `G`-degrees (`deck_iso_iff_deg`); under H1 iff `f z` is orbitwise along `σ`
     (`deck_iso_iff_orbit`, the round 41 `CardOrbitwiseOn` wall; a restatement).
  3. *A still vertex off the pair*: **exact G-only form compiled, existence not forced.**
     `odd_still_iff`: in the odd branch `z ∉ P` is still iff `z` and `ρ z` have equally many
     walks of `X = G − P` into `N(u)`, every length (round 72 §3.1(a), derived there). So every
     `ρ`-fixed vertex is still (`odd_still_of_fixed`); consumer composition
     `oddSplit_of_walkStill`. Nothing compiled or derived produces such a `z` when `ρ` has no
     fixed point off the pair.
- **New, not in the notes (grep of `notes/` for the identity and for "walk move": no hit; not
  an exhaustive search): the walk form of a move [local], no H1.**
  `walk_move`: if a card map at `t` of an aligned hypomorph sends `w` to `y`, then in `ℤ⟦X⟧`
  `2·R_wt·N_t·(N_y − N_w) = N_t²·(R_yy − R_ww) − (N_y − N_w)²·R_tt`
  (`R_xy` walk series `x → y` of `G`, `N_x` series of all walks from `x`). The unknown series
  `R^K_{yt}` is eliminated from two equations (Schur complement at `t` for closed walks and for
  walks) using the pointwise ties of the checked Hagos induction. Consequences:
  - `walk_move_all`: `K ≇ G` ⟹ **every** vertex `t` carries `w, y ≠ t` with `deg y ≠ deg w` and
    `WalkMove G t w y`; `h1_walk_move_all`: under H1, `y ∉ {w, τ w}`.
  - `walkMove_pair` (two cards): moves `w ↦ y` at `t` and `t ↦ y'` at `w` give one identity in
    the diagonal data `(R_xx, N_x)` of `t, w, y, y'` only (`R_wt = R_tw` eliminates the
    off-diagonal series).
  - `oddSplitTarget_iff_walk`, `mirrorSplitTarget_iff_walk`: both targets may assume
    `EveryVertexMoves G τ` for free (**equivalent** to the targets, compiled; not weaker).
  - `walkMoveFree_reconstructible`: graphs with one vertex free of degree-changing walk moves are
    reconstructible (`WalkMoveFree`, G-only, no H1). A side class: **not proposed** (§4).
- **Evidence (one script, `walkmove.py`, exact integer series to order 4n + 5):** CE12 (the
  round 76 witness outside W3 and T+) is in `WalkMoveFree` (10 of 12 vertices have no
  degree-changing walk move); A = C19⁵ − v is outside (every vertex has 4 to 27). So the
  residual "positive conjuncts ⟹ `WalkMoveFree`" is contradicted by A, and `WalkMoveFree` is
  not contained in W3 ∪ T+.

## 1. Earlier attempts at composing card isomorphisms (grep before starting)

- **Round 14 `t1.md`** (paper): holonomy `Hol = ⟨θ'⁻¹θ⟩`, Lemma 2.1 (composites are corank-2
  partial automorphisms), Prop. 2.3 (cocycle, always a coboundary in `Sym(V)`; the class is a
  pointed set modulo card automorphism groups), Lemma 2.2 (converse gluing), Lemma N. Verdict
  there: every generic statement also holds in Stockmeyer's tournaments; the only graph-specific
  step is the degree of the deleted vertex; "no group", stuck. Ruled out: orbit counting on `Hol`,
  any contradiction from the cocycle alone.
- **Round 30** (local compiles, noH1 leaf): relative maps `r_xy = p_x ∘ p_y⁻¹`, support ≥ 3,
  descent by legal changes of the family is a restatement of the leaf (`legalDescent_iff`),
  Latin families give an isomorphism (`latinCloses`), `extensionAtMin_iff` a restatement.
- **Round 69** `two_fixed_residual`: two cards at τ-fixed vertices give a moved-part symmetry the
  leaf asserts. **Round 70** `moved_square`: `f` against `τ f τ` at a moved pair, trichotomy.
- **`fields_menu.md` §6.1** (𝔽₂ chain gluing of card maps): dead (round 55).
- Not found: Lemma 2.2 / Prop. 2.3 compiled; the trace restatement at arbitrary (unpinned)
  pairs; any elimination of `R^K` from the card equations (`walk_move`).

## 2. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r77_deck.lean` (6704 lines, sha256 `6070578b…e33be19d`) =
  `r72rev_probe.lean` verbatim (lines 1–5643, `cmp` identical; that file is `r72_kocay.lean` +
  the round 72 review bridge) + the round 77 part after the marker `ROUND 77 ADDITIONS`
  (namespace `Recon.Scratch.R77D`, 997 lines, then 59 `#print axioms` lines).
- Archives here: `r77_deck.lean.txt`, `r77_add.lean.txt` (additions alone), `compile.log`
  (exit status, 62 axiom lines), `walkmove.py`, `walkmove.log`.
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module (as r68–r72; status
  of walk_diag confirmed `checked` with `desk.py status`). Checked declarations used by the new
  part: `H1`, `del`, `del_apply`, `submatrix_pow_equiv`, `ser`, `coeff_ser`, `Es`, `alpha`,
  `mul_Es_mul`, `good`, `hagos_induction`, `card_tr`, `cc`, `ww`, `tr`, `WW`. Through the base:
  `CardMap`, `dg`, `dg_sum`, `cardmap_adj_iff_deg`, `kocay_iff`, `cardMap_of_card`,
  `exists_third`, `hypo_h1`, `h1_card_similar`, `first_hit`, `still_iff_hits`,
  `reattach_pair_cards`, `reattach_at`, `reattach_off`, `odd_iso_iff`, `mirror_iso_iff`,
  `oddSplit_of_still`.
- Command: `cd lean && borg schedule run --label r77d -- lake env lean
  Recon/Scratch/<R>/r77_deck.lean` → exit 0, **0 errors**, 24 warnings (all at lines ≤ 4040,
  inherited). 59 new theorems/lemmas, each `propext, Classical.choice, Quot.sound` or a subset;
  no `sorryAx`.
- Whole proofs compile. Statement-only: the `def`s `DeckMaps`, `comp`, `src`, `Cocycle`,
  `realize`, `GaugeTrivial`, `Ns`, `WalkMove`, `WalkMoveFree`, `EveryVertexMoves` (definitions)
  and `OddWalkTarget`, `MirrorWalkTarget` (truth unknown). No placeholder. Not gate-shaped
  (docstrings, `def`s).
- Process: iteration used a private `.olean` of the base under a scratchpad module root (no
  symlinks; 3–5 s per compile). `Basic.lean` was read with the Read tool; `H1` and the names of
  the checked walk_degree_corank_one namespace were read through `#print` / an environment
  listing in a scratchpad probe file (deleted with the session). No command was blocked.

## 3. Compiled names (namespace `R77D`), exact statements of the load-bearing ones

```lean
def DeckMaps (G K) (σ : Equiv.Perm (Fin n)) (f : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ z, CardMap G K z (σ z) (f z)
def comp (f) (z w : Fin n) : Equiv.Perm (Fin n) := (f w)⁻¹ * f z
def src (σ) (f) (z w : Fin n) : Fin n := (f z)⁻¹ (σ w)
theorem comp_two (hd : DeckMaps G K σ f) (z w x y) (hx : x ≠ z) (hx' : x ≠ src σ f z w)
    (hy : y ≠ z) (hy' : y ≠ src σ f z w) : G.Adj (comp f z w x) (comp f z w y) ↔ G.Adj x y
lemma comp_cocycle (f) (z w v) : comp f w v * comp f z w = comp f z v
theorem deck_dg (hn : 3 ≤ n) (hd : DeckMaps G K σ f) (z) : dg K (σ z) = dg G z
theorem comp_trace_iff (hn : 3 ≤ n) (hd) (z w) (hzw : z ≠ w) :
    (∀ x, x ≠ z → x ≠ src σ f z w → (G.Adj (src σ f w z) (comp f z w x) ↔ G.Adj z x)) ↔
      ∀ a b, K.Adj (f z a) (f z b) ↔ G.Adj a b
theorem iso_iff_comp_one (hn : 3 ≤ n) (G K) : Nonempty (G ≃g K) ↔
    ∃ σ f, DeckMaps G K σ f ∧ ∃ z w, z ≠ w ∧ comp f z w = 1
def Cocycle (G) (g : Fin n → Equiv.Perm (Fin n)) : Prop :=
  (∀ z, g z z = z) ∧ ∀ z w x y, x ≠ z → x ≠ (g z)⁻¹ w → y ≠ z → y ≠ (g z)⁻¹ w →
    (G.Adj (comp g z w x) (comp g z w y) ↔ G.Adj x y)
def GaugeTrivial (G) (g) : Prop :=
  ∃ φ : Equiv.Perm (Fin n), ∀ z, CardMap G G (φ⁻¹ z) z ((g z)⁻¹ * φ)
theorem reconstructible_iff_cocycle (hn : 3 ≤ n) (G) :
    Recon.Reconstructible G ↔ ∀ g, Cocycle G g → GaugeTrivial G g
theorem deck_iso_iff_orbit (hn : 3 ≤ n) (τ) (h1 : H1 G τ) (hd) (z) :
    (∀ a b, K.Adj (f z a) (f z b) ↔ G.Adj a b) ↔ ∀ x, x ≠ z → f z x = σ x ∨ f z x = σ (τ x)
theorem odd_still_iff (hn : 3 ≤ n) (G) (τ) (h1 : H1 G τ) (u) (hu : τ u ≠ u) (ρ)
    (hρ : IsoOff2 G G u (τ u) ρ)
    (hyp : Recon.Hypomorphic G (reattach G u (fun y => G.Adj u (ρ y)))) (z) (hz : z ≠ u)
    (hz' : z ≠ τ u) :
    (∃ g, CardMap G (reattach G u (fun y => G.Adj u (ρ y))) z z g) ↔
      ∀ j, ∑ y, ((del (del (G.adjMatrix ℤ) u) (τ u)) ^ j) (ρ z) y * G.adjMatrix ℤ y u
        = ∑ y, ((del (del (G.adjMatrix ℤ) u) (τ u)) ^ j) z y * G.adjMatrix ℤ y u
noncomputable def Ns (A : Matrix (Fin n) (Fin n) ℤ) (x) : PowerSeries ℤ := ∑ b, ser A x b
theorem walk_move (hn : 3 ≤ n) (G K) (g : ∀ x, Recon.card G x ≃g Recon.card K x) (t)
    (π : Equiv.Perm (Fin n)) (hπ : CardMap G K t t π) (w) (hw : w ≠ t) :
    2 * ser (G.adjMatrix ℤ) w t * Ns (G.adjMatrix ℤ) t
        * (Ns (G.adjMatrix ℤ) (π w) - Ns (G.adjMatrix ℤ) w)
      = Ns (G.adjMatrix ℤ) t ^ 2 * (ser (G.adjMatrix ℤ) (π w) (π w) - ser (G.adjMatrix ℤ) w w)
        - (Ns (G.adjMatrix ℤ) (π w) - Ns (G.adjMatrix ℤ) w) ^ 2 * ser (G.adjMatrix ℤ) t t
def WalkMove (G) (t w y : Fin n) : Prop := <the same identity with y for π w>
theorem walk_move_all (hn : 3 ≤ n) (hd : DeckMaps G K σ f) (hni : ¬ Nonempty (G ≃g K)) (t) :
    ∃ w y, w ≠ t ∧ y ≠ t ∧ dg G y ≠ dg G w ∧ WalkMove G t w y
theorem walkMove_pair (G) (t w y y') (h1 : WalkMove G t w y) (h2 : WalkMove G w t y') : <§0>
def WalkMoveFree (G) : Prop := ∃ t, ∀ w y, w ≠ t → y ≠ t → dg G y ≠ dg G w → ¬ WalkMove G t w y
theorem walkMoveFree_reconstructible (hn : 3 ≤ n) (G) (h : WalkMoveFree G) : Recon.Reconstructible G
theorem oddSplitTarget_iff_walk : OddSplitTarget ↔ OddWalkTarget
theorem mirrorSplitTarget_iff_walk : MirrorSplitTarget ↔ MirrorWalkTarget
```
Others: `comp_self`, `comp_inv`, `comp_gauge`, `src_self`, `src_ne`, `comp_hole`, `comp_src`,
`comp_ne_tgt`, `comp_trace_bridge`, `cardmap_dg_total`, `deck_dg_total`, `comp_aut_iso`,
`comp_exotic`, `cardIso_of_cardMap`, `realize_cardMap`, `cocycle_of_deck`, `deck_h1`, `dg_aut`,
`deck_iso_iff_deg`, `deck_orbitwise_iso`, `deck_iso_orbit`, `gaugeTrivial_orbit`,
`cardmap_dg_key`, `comp_hole_edges`, `mul_first_hit`, `del2_pow_inv`, `odd_still_of_fixed`,
`oddSplit_of_walkStill`, `coeff_Ns`, `ser_symm`, `Es_off`, `schur_entry`, `schur_diag`,
`schur_row`, `walk_move_mat`, `aligned_ties`, `deck_aligned`, `deck_walk_move`,
`h1_walk_move_all`, `walkMoveFree_class`, `walkMoveFree_card_aut`,
`everyVertexMoves_of_noniso`, `oddSplit_of_walkMoveFree`.

## 4. Restatements and polarity (for each residual: is it equivalent to the target?)

| Statement | Relation to `G ≅ K` / the targets |
|---|---|
| a composite keeps one trace / is an automorphism / is trivial for some system | **equivalent** [local], no H1 |
| every `Cocycle` is `GaugeTrivial` | **equivalent** to `Reconstructible G` [local] |
| `f z` orbitwise along `σ` (H1) | **equivalent** [local] |
| degree identity across two cards (`comp_hole_edges`) | automatic (2-card edge count); no content |
| a still vertex off the pair (`odd_still_iff`) | **not** equivalent, and neither necessary nor sufficient for `Split` (`ρ ∈ S_A ∖ S_B` splits with non-still vertices, r72 §3.1); needs `hname`, `hext` on top |
| `OddWalkTarget`, `MirrorWalkTarget` | **equivalent** to the targets [local]; the added hypothesis is free |
| `WalkMoveFree` | sufficient for reconstructibility [local]; not necessary (A, evidence) |

- `WalkMoveFree` is a G-only side class in the sense of the round 62 brief. Its negation
  (`∀ t`, a degree-changing walk move) is implied by non-reconstructibility, hence is a free
  hypothesis on a counterexample, but **no compiled consumer uses it**. Do not propose it as a
  step or a split unless such a consumer exists. Its use here is as a necessary condition: a leaf
  member that is not reconstructible has a degree-changing walk move at every vertex, and the
  identity `walkMove_pair` at every mutually moved pair.
- `walkMoveFree_card_aut` [local]: at a free vertex every automorphism of the card extends. So
  card symmetries that move `N(t)` (vertex-transitive graph minus a vertex, twins of different
  adjacency to `t`) always produce walk moves; this is why A is outside.
- Derived, not compiled: the `X²` coefficient of `WalkMove` is the degree rule
  `deg y − deg w = 1 − 2[t ~ w]` or `deg y = deg w`; `WalkMove` refines Kocay's degree defect to
  all orders. On CE12 the degree rule alone leaves 8 to 30 pairs per vertex, the walk identity 0
  at ten vertices (evidence).
- Literature: Godsil–McKay 1981 (spectral conditions for reconstructibility) treat walk-matrix
  conditions; whether `walk_move` or `WalkMoveFree` is contained there is **UNVERIFIED** (not
  read this round).

## 5. Trap list

- **Tournaments / digraphs.** `deck_dg` uses `G.adj_comm` through `cardmap_dg_total`: in a graph
  the card determines the degree of its deleted vertex; in a tournament it does not determine the
  score. This is the only graph-specific step of `comp_trace_iff`: with it an even, non-zero
  number of defects cannot sit at the single vertex `src z w`. Stockmeyer's pairs (r14 `t1` §6)
  have `f_k = f_k̄` off `{k, k̄}`, so `comp f k k̄ = 1` with `K ≇ G`: `iso_iff_comp_one` fails
  there, exactly at `deck_dg`. `walk_move` uses symmetric matrices three times (`schur_diag`
  through `ser_symm`; the checked `good`, `hagos_induction`), and `walkMove_pair` uses
  `R_wt = R_tw`.
- **k-uniform hypergraphs, k ≥ 3.** The trace of a deleted vertex is a (k−1)-uniform link, and
  the one exceptional vertex of a composite meets many link edges, so the parity step of
  `comp_trace_iff` has no analogue; two card maps at `z` and `a` leave all edges through both
  uncontrolled. No adjacency matrix, so Parts C, D do not exist. Nothing is claimed.
- **Infinite graphs.** Everything is on `Fin n`: `deck_dg` divides by `n − 2`, `pred`-type
  counting uses finite sums, `walk_move` uses the checked induction on `Fin n`.
- **n = 2.** `deck_dg`, `comp_trace_iff`, `iso_iff_comp_one`, `reconstructible_iff_cocycle`,
  `walk_move` all assume `3 ≤ n`. At `n = 2` the anchor pair K₂, 2K₁ has `DeckMaps` with identity
  maps and `comp = 1`, and is not isomorphic: the hypothesis is necessary. `realize_cardMap`
  needs no bound, and is vacuous at `n ≤ 2`.
- **Vacuity / circularity.** No hypothesis asserts a conclusion. `DeckMaps` is satisfiable
  (`K = G`, identity maps); `WalkMove G t w w` and `WalkMove G t w (τ w)` hold trivially, which is
  why the conclusions carry `dg G y ≠ dg G w`. `WalkMove` is falsifiable and is satisfied by true
  moves (P4, `t = 0`, `1 ↦ 3`: evidence). `OddWalkTarget` and `MirrorWalkTarget` are Props.
- No small-n search was run. The script evaluated three explicit graphs (P4, CE12, A) to test
  the encoding of `WalkMove`; it is not evidence for or against the conjecture (CE12 and P4 are
  in McKay's range).

## 6. Exact blocker and next obligation

Blocker (fully quantified, elaborates in the draft): `OddWalkTarget` (equivalently
`OddSplitTarget`) and `MirrorWalkTarget` (equivalently `MirrorSplitTarget`).

What the DECK line showed: at the level of the maps themselves the composite system carries
nothing beyond `G ≅ K` (§4, rows 1–3); the cross-card content is in the walk series. Next formal
obligation, one statement, not attempted:

- **Signed form of `walk_move` in the twist normal form.** For `K = TW G τ Q` (checked
  `found_matching_twist_normal_form`) the series `R^K_{yt}` is explicit, so the step (L) inside
  `walk_move_mat`, `R_tt · (N_y − N_w) = (R^K_{yt} − R_wt) · N_t`, becomes a G-only identity
  between the signed (antisymmetric-part) walk series at `(y, t)`, `(w, t)` and the walk series.
  Candidate lemma (derived shape, not typed): under H1 with `K = TW G τ Q` aligned, for every
  `t`, every card map `π` at `t` and every `w ≠ t`:
  `ser A_K (π w) t − ser A_G w t = (Ns A_G (π w) − Ns A_G w) · ser A_G t t / Ns A_G t`, with the
  left side expressed through the signed matrix of round 56. Consumer: at a `w` with
  `π w ∈ {w, τ w}` it is `card_walk_tie_iff` (round 72); at a moved `w` it is new, and with
  `walk_move` it gives both `R^K_{yt}` and `R_wt` from diagonal data. Whether this contradicts
  the leaf's negated WD / WF conjuncts is unknown.
- Not recommended: proposing `WalkMoveFree` (§4); searching for a still vertex without a named
  and extendable card (`hname`, `hext` of `oddSplit_of_walkStill` remain).

## 7. Files

- `lean/Recon/Scratch/<R>/r77_deck.lean`; here `r77_deck.lean.txt`, `r77_add.lean.txt`,
  `compile.log`.
- `walkmove.py`, `walkmove.log`. Commands (repository root):
  `python3 notes/sketches/<R>/r77/deck/walkmove.py P4`, `… A`, `… g6 KqIUVHqMSxHq`.
  One evaluator, my own; not cross-checked by a second implementation.
- `r77/pcpos/` was not touched.

## Correction after review (main session, r77/review.md F1)

The relevant checked class is WR (`walk_rigid_apex`); ¬WR is already a leaf conjunct. CE12, DT,
DTS, TW4 and DS8 lie in WalkMoveFree and in WR, so CE12 shows no gain over the checked library.
WalkMoveFree ⊄ WR by explicit graphs (`KlOgkTbMSwWo`, n = 12, script evidence), none of them known
to satisfy the positive conjuncts. `walk_move` is a corollary of Godsil–McKay 1981, Thm 2.4
(`notes/literature/walk_move_r77.md`).
