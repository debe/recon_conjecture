# Round 78 handoff, line MOVE (the whole card map at once)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message; no tracked
file edited.** Tags: **[local]** = `lake env lean` exit 0, no `sorry`, standard axioms, this round;
**evidence** = script on explicit graphs; **derived** = my paper argument, unreviewed.
`<R>` = this step directory; `<N>` = `…__walk_degenerate__no_h1`. 2026-12-28.

Setting: `G` on `Fin n`, `A = G.adjMatrix ℤ`, `B = del A t` (the card `G − t`), `R_xy = ser A x y`,
`N_x = Ns A x`, `π` a permutation fixing `t`, `δ = dlt G π = deg ∘ π − deg`,
`Sd B δ a = Σ_b R^B_ab δ_b`. No H1 anywhere in this round's part.

## 0. Verdict

- **Goal 1, the whole-map class: it collapses to one card. Compiled both ways [local].**
  `WholeMove G t π` := `π t = t` ∧ (W0) `δ` is a legal trace change at `t` ∧
  (W1) `N_{πa} − N_a = X·N_t·(R^B δ)_a` for all `a ≠ t` ∧ (W2) `WalkMove G t a (π a)` for all `a ≠ t`.
  `wholeMove_iff_apex`: `WholeMove G t π ↔ π t = t ∧ ∃ K, ApexTies G t π K`, where `ApexTies`
  says `K = G` off `t` and `K` has at every `v` the closed-walk and walk numbers of `G` at `π v`.
  The `K` is unique: `wmGraph G t π`, `t` re-attached to `N(t) + δ` (`apex_eq_wmGraph`). So the
  full system for one card map is **exactly** "one card plus the pointwise Godsil–McKay/Hagos
  profile" (round 73's hypothesis), nothing more and nothing less. Consequences:
  - `WholeMoveFree` (no degree-changing `π` at some `t`) `↔ ApexHagosEq` (`K = G` forced);
    `WholeMoveTame` (every such `π` re-attaches to a copy of `G`) `↔` round 73's `ApexHagosDet`
    (`tame_iff_apexHagosDet`). Both are reconstructible classes [local]; **neither is new as a
    class** beyond the `G`-only permutation form.
  - Chain [local]: `WalkMoveFree (r77) ⊆ WholeMoveFree ⊆ WholeMoveTame = ApexHagosDet (r73)` and
    **`WR ⊆ WholeMoveFree`** (`wrc_sub_wholeMoveFree`, against the clause text of the checked
    `walk_rigid_apex`, pinned by `rfl`). The review's question "WR ⊂ WalkMoveFree" stays open; the
    whole-map class contains both. Strictness (evidence, §4): `KlOgkTbMSwWo` is in `WholeMoveFree`
    with no WR vertex; P4 and A = C19⁵ − v are in `WholeMoveTame`, not in `WholeMoveFree`.
- **Symmetric cards (coordinator's point 2): the systems cannot separate them [local].**
  `wholeMove_of_cardAut`: every automorphism of `G − t` satisfies the whole system (take `K = G`);
  `two_card_pair_aut`: so does every pair of card automorphisms in the two-card identity. Any
  `G`-only identity derived from "aligned hypomorph + card maps" holds for `K = G` with arbitrary
  card automorphisms (derived: the derivation never uses `K ≇ G`). Hence `WholeMoveFree` at `t`
  forces every card automorphism at `t` to extend (`wholeMoveFree_card_aut`; P4 fails at every
  vertex). The only repair is to quotient by them: `WholeMoveTame` (`cardAut_tame`), which is
  round 73's class.
- **Lead (a): only the closed-walk tie at `t`** [local]. `walk_move_sum`: the summed identity
  `2 N_t Σ_w R_wt d_w = −R_tt Σ_w d_w²` holds; `quad_of_lin_diag`: (W1) ∧ (W2) ⟹ `R'_tt = R_tt`
  (through `(R^B)² = (X R^B)′`, `sq_zero`); its proof uses (W2) only through the sum (a). So,
  given (W1), (a) is the quadratic Gram tie of round 73 (`gram_iff_ties`), i.e. the closed-walk
  tie at `t`. Its `X²` coefficient is the trivial count `2·(−m) = −2m` (derived). Taking it
  at all `t` gives the closed-walk ties at all `t`, i.e. part of Godsil–McKay 1981 Thm 2.4.
- **Lead (b): Godsil–McKay 1981 Thm 3.2 / Cor 3.3, nothing more** (derived + one numerical check).
  The lead's "one sign per eigenvalue" is wrong: see §3.
- **Lead (c)** [local]. `walk_pair`: `N_t² R^K_{πa,πb} = N_t² R_ab + N_t(R_at d_b + R_bt d_a) +
  d_a d_b R_tt`. At one card it is a *formula for the unknown off-diagonal series of `K`*, not a
  constraint on `π` (by `wholeMove_iff_apex` no further one-card constraint exists).
  `two_card_pair`: equating the formula from the cards at `t` and `s` gives a `G`-only identity for
  every pair. It is the walk shadow of round 77's `comp_two` plus traces; it holds for symmetric
  cards too. What a second card pins beyond one card is the isomorphism
  `wmGraph G s π_s ≅ wmGraph G t π_t` (`whole_move_all` gives `K ≅ wmGraph G t π_t` at every `t`).
- **Goal 2 (leaves): no reduction; polarity is the wrong way.** A non-reconstructible `G` satisfies
  `¬WholeMoveTame ⟹ ¬WholeMoveFree ⟹ ¬WR ∧ ¬WalkMoveFree` (`not_wrc_of_not_free`). Both leaves
  carry `¬WR` verbatim (checked against `desk.py status` text), so the leaf conjunct is *weaker*
  than what the new classes exclude; no leaf conjunct supplies `WholeMove`-freeness or tameness,
  and no compiled statement consumes `¬WholeMoveTame`. `tame_split` compiles; **not proposed**
  (same status as r73 `leafD_split`).
- **Goal 3: no genuine reduction found; no bundle.**

## 1. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r78_move.lean` (7888 lines, sha256 `a2682b528cda8989…`) =
  `r77_deck.lean` verbatim with one import line inserted at line 4 (checked `walk_rigid_apex`;
  `cmp` of the other 6703 lines identical) + the round 78 part after the marker
  `ROUND 78 ADDITIONS` (line 6706; namespace `Recon.Scratch.R78M`, 1128 lines) + 52
  `#print axioms` lines.
- Archives here: `r78_move.lean.txt`, `r78_add.lean.txt` (additions alone), `compile.log`,
  `names.txt`.
- Imports: `Mathlib`, checked `L_kelly_hom_count`, checked walk_diag module, checked
  `L_…phantom_and_mate__walk_rigid_apex` (new; for `nb_split` and the statement pin).
  Checked declarations used by the new part: `ser`, `coeff_ser`, `ser_right`, `del`, `del_apply`,
  `Es`/`alpha` (through the base `schur_*`), `ww`, `ww_succ`, `submatrix_pow_equiv`, `good`,
  `hagos_induction`, `card_tr` (through `aligned_ties`), `nb_split` (walk_rigid_apex),
  `level_bal`, `card_comp` (level_half_pure). Scratch declarations reused: `R77D.Ns`, `coeff_Ns`,
  `ser_symm`, `schur_entry`, `schur_diag`, `schur_row`, `WalkMove`, `WalkMoveFree`, `DeckMaps`,
  `deck_aligned`, `deck_iso_iff_deg`, `cardIso_of_cardMap`, `aligned_ties`, `papply_inv`;
  `R72K.CardMap`, `dg`, `dg_sum`, `kocay_iff`, `cardMap_of_card`; `R70M.del_pow_col`, `reattach`,
  `reattach_off`, `reattach_at`.
- Command: `cd lean && borg schedule run --label r78 -- lake env lean
  Recon/Scratch/<R>/r78_move.lean` → exit 0, **0 errors**, 24 warnings (all inherited, last at
  line 4041). 52 new theorems/lemmas, each `propext, Classical.choice, Quot.sound` or a subset; no
  `sorryAx`. A false `example` appended to a scratchpad copy is reported as an error.
- Whole proofs compile. Statement-only: the `def`s `Sd`, `WM`, `dlt`, `WholeMove`, `ApexTies`,
  `wmGraph`, `WholeMoveFree`, `ApexHagosEq`, `WholeMoveTame`, `ApexHagosDet'` (copy of r73's),
  `WRC` (copy of the WR clause). No placeholder. Not gate-shaped.
- Process: private `.olean` of the base under a scratchpad module root (4 s per compile). Trusted
  files read with the Read tool (`walk_degree_corank_one`, `walk_rigid_apex`, the WR statement);
  leaf texts with `desk.py status`. No command was blocked.

## 2. Compiled statements (namespace `R78M`)

```lean
noncomputable def Sd (B : Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℤ) (a : Fin n) : PowerSeries ℤ :=
  ∑ b, ser B a b * C (δ b)
def WM (A) (t w y : Fin n) : Prop := <the identity of R77D.WalkMove for a matrix>
lemma fh_ser (A) (t a) (ha : a ≠ t) :
    ser A a t = X * ser A t t * ∑ b, ser (del A t) a b * C (A b t)
theorem whole_mat_iff (AG A') (hG : AG.IsSymm) (hA' : A'.IsSymm) (t) (hdel : del A' t = del AG t)
    (π : Equiv.Perm (Fin n)) (hπ : π t = t) :
    ((∀ a, ser A' a a = ser AG (π a) (π a)) ∧ (∀ a, Ns A' a = Ns AG (π a))) ↔
      (ser A' t t = ser AG t t ∧
       (∀ a, a ≠ t → Ns AG (π a) - Ns AG a
          = X * Ns AG t * Sd (del AG t) (fun b => A' b t - AG b t) a) ∧
       (∀ a, a ≠ t → WM AG t a (π a)))
theorem quad_of_lin_diag (AG A') (hG) (hA') (t) (hdel) (hAt : AG t t = 0) (hA't : A' t t = 0)
    (π) (hπ) (h1 : <W1>) (h2 : <W2>) : ser A' t t = ser AG t t
noncomputable def dlt (G) (π) (b : Fin n) : ℤ := dg G (π b) - dg G b
def WholeMove (G) (t) (π) : Prop :=
  π t = t ∧
  (∀ b, b ≠ t → (G.Adj t b → dlt G π b = 0 ∨ dlt G π b = -1) ∧
    (¬ G.Adj t b → dlt G π b = 0 ∨ dlt G π b = 1)) ∧
  (∀ a, a ≠ t → Ns (G.adjMatrix ℤ) (π a) - Ns (G.adjMatrix ℤ) a
      = X * Ns (G.adjMatrix ℤ) t * Sd (del (G.adjMatrix ℤ) t) (dlt G π) a) ∧
  (∀ a, a ≠ t → WalkMove G t a (π a))
def ApexTies (G) (t) (π) (K) : Prop :=
  (∀ a b, a ≠ t → b ≠ t → (K.Adj a b ↔ G.Adj a b)) ∧
  ∀ k v, (K.adjMatrix ℤ ^ k) v v = (G.adjMatrix ℤ ^ k) (π v) (π v) ∧
    ∑ b, (K.adjMatrix ℤ ^ k) v b = ∑ b, (G.adjMatrix ℤ ^ k) (π v) b
def wmGraph (G) (t) (π) : SimpleGraph (Fin n) :=
  reattach G t (fun b => (if G.Adj t b then (1 : ℤ) else 0) + dlt G π b = 1)
theorem wholeMove_iff_apex (G) (t) (π) :
    WholeMove G t π ↔ π t = t ∧ ∃ K : SimpleGraph (Fin n), ApexTies G t π K
lemma apex_eq_wmGraph (G) (t) (π) (K) (hK : ApexTies G t π K) : K = wmGraph G t π
theorem wholeMove_of_card (hn : 3 ≤ n) (G K) (g : ∀ x, Recon.card G x ≃g Recon.card K x) (t) (π)
    (hπ : CardMap G K t t π) : WholeMove G t π
theorem wholeMove_of_cardAut (G) (t) (π) (hπ : CardMap G G t t π) : WholeMove G t π
theorem whole_move_all (hn : 3 ≤ n) (hd : DeckMaps G K σ f) (hni : ¬ Nonempty (G ≃g K)) (t) :
    ∃ π : Equiv.Perm (Fin n), WholeMove G t π ∧ (∃ a, a ≠ t ∧ dg G (π a) ≠ dg G a) ∧
      Nonempty (wmGraph G t π ≃g K)
def WholeMoveFree (G) : Prop := ∃ t, ∀ π, WholeMove G t π → ∀ a, dg G (π a) = dg G a
def ApexHagosEq (G) : Prop := ∃ t, ∀ K π, π t = t → ApexTies G t π K → K = G
def WholeMoveTame (G) : Prop := ∃ t, ∀ π, WholeMove G t π → Nonempty (G ≃g wmGraph G t π)
theorem wholeMoveFree_reconstructible (hn : 3 ≤ n) (G) (h : WholeMoveFree G) : Recon.Reconstructible G
theorem tame_reconstructible (hn : 3 ≤ n) (G) (h : WholeMoveTame G) : Recon.Reconstructible G
theorem walkMoveFree_sub (G) (h : WalkMoveFree G) : WholeMoveFree G
theorem wholeMoveFree_iff_apexEq (G) : WholeMoveFree G ↔ ApexHagosEq G
theorem wholeMoveFree_sub_tame (G) (h : WholeMoveFree G) : WholeMoveTame G
theorem tame_iff_apexHagosDet (G) : WholeMoveTame G ↔ ApexHagosDet' n G
theorem wholeMoveFree_card_aut (G) (t) (ht : ∀ π, WholeMove G t π → ∀ a, dg G (π a) = dg G a)
    (π) (hπ : CardMap G G t t π) : ∀ a b, G.Adj (π a) (π b) ↔ G.Adj a b
theorem cardAut_tame (G) (t) (π) (hπ : CardMap G G t t π) : Nonempty (G ≃g wmGraph G t π)
theorem wrc_pin : Recon.Statements.S_…walk_rigid_apex = Recon.ClassReconstructible WRC := rfl
theorem wr_test_of_wholeMove (G) (x) (π) (hπ : WholeMove G x π) :
    dlt G π x = 0 ∧ (sign on N(x)) ∧ (sign off N(x)) ∧ (card-degree balance, every j) ∧
    (∀ k, ∑ y, dlt G π y * ww (del (G.adjMatrix ℤ) x) k y = 0)
theorem wrc_sub_wholeMoveFree (G) (h : WRC n G) : WholeMoveFree G
theorem not_wrc_of_not_free (G) (h : ¬ WholeMoveFree G) : ¬ WRC n G ∧ ¬ WalkMoveFree G
theorem walk_move_sum (G) (t) (π) (h : WholeMove G t π) :
    2 * N_t * ∑ w ∈ univ.erase t, R_wt * (N_{π w} - N_w)
      = - (R_tt * ∑ w ∈ univ.erase t, (N_{π w} - N_w) ^ 2)
theorem pair_mat (AG A') (hG) (hA') (t) (hdel) (htt : ser A' t t = ser AG t t)
    (hNt : Ns A' t = Ns AG t) (a b) (ha) (hb) (da db) (hda : Ns A' a = Ns AG a + da)
    (hdb : Ns A' b = Ns AG b + db) :
    Ns AG t ^ 2 * ser A' a b = Ns AG t ^ 2 * ser AG a b
      + Ns AG t * (ser AG a t * db + ser AG b t * da) + da * db * ser AG t t
theorem walk_pair (hn) (G K) (g) (t) (π) (hπ : CardMap G K t t π) (a b) (ha : a ≠ t) (hb : b ≠ t) :
    <pair_mat with A' a b := ser (K.adjMatrix ℤ) (π a) (π b), da := N_{πa} - N_a>
theorem two_card_pair (hn) (G K) (g) (t s) (π κ) (hπ : CardMap G K t t π) (hκ : CardMap G K s s κ)
    (a b a₂ b₂) (… ≠ …) (hab : κ a₂ = π a) (hbb : κ b₂ = π b) : N_s² · [t-side] = N_t² · [s-side]
theorem tame_split (C) (h : Recon.ClassReconstructible (fun n G => C n G ∧ ¬ WholeMoveTame G)) :
    Recon.ClassReconstructible C
```
Others: `ser_ne_zero`, `Ns_ne_zero`, `ser_last`, `fh_diff`, `whole_mat_fwd`, `whole_mat_rev`,
`coeff_Sd`, `Sd_add`, `Sd_two`, `sq_zero`, `del_symm`, `ser_del_row`, `Sd_at`, `fr_ser`,
`del_of_off`, `apex_trace`, `col_diff`, `wholeMove_of_apex`, `apex_of_wholeMove`,
`comap_adjMatrix`, `apex_of_card`, `deck_wholeMove`, `wholeMoveFree_class`, `ser_comap`,
`pair_apex`, `lin_sum_zero`, `two_card_pair_aut`.

## 3. Derivations not compiled

- **(b), residue form.** For an eigenvalue `λ` of `A` with eigenprojection `E_λ`, the residues at
  `X = 1/λ` of the ties `R^K_vv = R_vv`, `N^K_v = N_v` are `(E^K_λ)_vv = (E_λ)_vv` and
  `E^K_λ 1 = E_λ 1`: Godsil–McKay 1981 Thm 3.2 [read, `notes/literature/walk_move_r77.md`]. For a
  simple `λ` with unit eigenvectors `v`, `v'`: `|v'_x| = |v_x|` for every `x`, and `v' = v` when
  `v` is not orthogonal to `1` (Cor 3.3). So the freedom is **one sign per vertex** (subject to
  `Σ_x v'_x = 0`), not one sign per eigenvalue. The residue of (W1) at a simple non-main `λ` with
  `v'_t = v_t` is `v'_{πa} = v_a + v_t (N_{πa} − N_a)/N_t` (no free sign); the lead's "±" appears
  only after eliminating `v'` by `|v'_x| = |v_x|`, and is the vertex sign at `πa`.
  With `φ_x = N_t v_x − v_t N_x` at `X = 1/λ`: `(λ − B) φ = −λ v_t 1` on the card, so `φ` is
  `−v_t` times the card's walk series at `1/λ` whenever `λ` is not an eigenvalue of `B`; the
  relation `φ'∘π = φ` is then the invariance of the card's walk series under the card map. No
  information beyond (W1).
  - Multiple eigenvalue: only `diag E_λ` and `E_λ 1` are tied. Main eigenvalue: the main part
    `E_λ 1` is tied exactly; this is what the checked corank classes use.
  - Galois: for a simple `λ`, `v` can be taken in `ℚ(λ)ⁿ` and conjugation carries `(λ, v, v')` to
    `(λ^σ, v^σ, v'^σ)`, so the sign pattern is constant along an irreducible factor of the
    characteristic polynomial. Related: W. Wang 2009 (`B = DAD` for an irreducible characteristic
    polynomial), **UNVERIFIED** (abstract only, per the literature note); He 2007 Conjecture 3 is
    the sign ambiguity as an open question.
  - Under H1 the tied projections off the walk space are those of the signed matrix: the diagonal
    ties are `((B^Q)^k)_ii = (B^k)_ii`, the WD condition, which the H1-cyclic leaf *supplies* for a
    non-cut `Q` (leaf text: `¬ ∃ τ, H1 ∧ ∀ Q, WD → WF → cut`). So (b) is absorbed there; without H1
    it restates the diagonal Hagos ties. Nothing for the walk-degenerate remainder.
- **(a), leading order.** `δ_w ∈ {−1,0,1}`, `Σ_{w~t} δ_w = −m`, `Σ_w δ_w² = 2m`
  (`m` = number of lost neighbours of `t`): the `X²` coefficient of `walk_move_sum` is `−2m = −2m`.
- (W1) in the form `h − X·B h = X δ`, `h = (N∘π − N)/N_t`, is the "linear form" of the literature
  note (derived there); here it is compiled as (W1) of `whole_mat_fwd`.

## 4. Evidence (scripts here; explicit graphs only, no search)

`wholemap.py` (exact integers; by `wholeMove_iff_apex` it lists, per `t`, the traces `ν ≠ N(t)`
whose re-attachment has `G`'s profile at `t` and the same multiset of profiles off `t`):

| Graph | WR vertices | `WholeMoveFree` vertices | `WholeMoveTame` vertices |
|---|---|---|---|
| P4 | none | none | all 4 |
| CE12 `KqIUVHqMSxHq` | 2..11 | 2..11 | all 12 |
| `KlOgkTbMSwWo` (n = 12) | none | all 12 | all 12 |
| A = C19⁵ − v (n = 18; D2, H1, cyclic MG) | none | none | **all 18** |

- At every vertex of every graph: WR ⟹ free (consistent with `wrc_sub_wholeMoveFree`).
- A: 1 to 127 WR-defects per vertex, but only 1 or 3 profile matches, every one isomorphic to A.
  So the tame class reaches a positive-conjunct graph with `¬WR`. A is not a leaf member as far as
  the notes say; I did not screen it against the other negated conjuncts. One evaluator, mine,
  not cross-checked by a second implementation.
- `eig_check.py` (floating point, CE12, `t = 0`, the one matching re-attachment): at the five
  simple non-main eigenvalues with `v_t ≠ 0`, `|v'| = |v|` along profile-equal vertices and the
  residue form of (W1) hold. Logs: `wholemap_small.log`, `wholemap_Kl.log`, `wholemap_A.log`,
  `eig_check.log`.

## 5. Restatements and polarity

| Statement | Relation |
|---|---|
| `WholeMove G t π` | **equivalent** to "`π` is a pointwise profile bijection from the re-attachment `wmGraph G t π` to `G`" [local] |
| `WholeMoveFree` | **equivalent** to `ApexHagosEq` [local]; sufficient for reconstructibility, not necessary (P4) |
| `WholeMoveTame` | **equivalent** to r73 `ApexHagosDet` [local]; sufficient; necessity unknown (it is necessary iff the r73 blocker holds on all graphs) |
| lead (a) summed identity | given (W1), **equivalent** to the closed-walk tie at `t`: ties ⟹ (a) is `walk_move_sum` [local]; (W1) ∧ (a) ⟹ tie is the proof of `quad_of_lin_diag` [local, stated with (W2) as hypothesis, used only through its sum] |
| lead (b) | Godsil–McKay Thm 3.2 / Cor 3.3; restatement of the diagonal ties |
| `walk_pair` at one card | not a constraint (formula for `K`) |
| `two_card_pair` | necessary; implied by `comp_two` + traces; satisfied by symmetric cards |
| `¬WholeMoveFree`, `¬WholeMoveTame` on a leaf | implied by non-reconstructibility; imply the leaf conjunct `¬WR`; **not consumed** |

## 6. Trap list

- **Tournaments / digraphs.** `whole_mat_fwd/rev`, `quad_of_lin_diag`, `pair_mat` take symmetric
  matrices and use it (`schur_diag`, `ser_symm`, `sq_zero`, `fr_ser`). `wholeMove_of_card` uses
  the checked Hagos induction (symmetric). `apex_trace` uses `adj_comm` (degree bookkeeping), and
  the class theorems use Kocay's criterion (`deck_iso_iff_deg`), which fails for scores
  (Stockmeyer). Nothing transfers; nothing is claimed.
- **k-uniform hypergraphs, k ≥ 3.** No adjacency matrix and no degree criterion; nothing claimed.
- **Infinite graphs.** Everything is on `Fin n`: sums over the card (`lin_sum_zero`,
  `walk_move_sum`), the permutation count in `wr_test_of_wholeMove`, the Hagos induction.
  `sq_zero` divides by `k + 1` in `ℤ` (characteristic 0).
- **n = 2.** The equivalences and inclusions carry no bound on `n`. The class theorems carry
  `3 ≤ n` and need it: on `Fin 2` the only permutation fixing `t` is the identity, so `K₂` is in
  `WholeMoveFree`, and `K₂` is not reconstructible at `n = 2` (derived).
- **Vacuity / circularity.** `WholeMove G t 1` always holds (`wholeMove_of_cardAut` with the
  identity), so the classes are not vacuous through an unsatisfiable system; regular graphs are in
  `WholeMoveFree` trivially (`δ = 0`). No hypothesis asserts a conclusion; `tame_split` is the
  generic side-class split and is not proposed.
- No small-n search. Four explicit graphs were evaluated to test the encoding and the inclusions.

## 7. Exact blocker and next obligation

Unchanged in substance from r73, now with a `G`-only permutation form and a compiled WR inclusion.
For each leaf body `C` (D or E; noH1 or H1-cyclic), **open, truth unknown**:

`∀ n, 3 ≤ n → ∀ G : SimpleGraph (Fin n), C n G → ∃ t, ∀ π : Equiv.Perm (Fin n), WholeMove G t π → Nonempty (G ≃g wmGraph G t π)`

(`= ∀ …, C n G → WholeMoveTame G`; consumer `tame_reconstructible`). Evidence for its shape: A.

What this line settles: at one card, permutation-level walk identities contain exactly the
profile data and cannot see past symmetric cards; further progress on a single card must use
non-walk information (pattern counts through `t`, the r60 transport) or the second card through
the isomorphism of re-attachments, not more series identities.

Not recommended: proposing `WholeMoveFree` / `WholeMoveTame` as steps or splits (§5 last row);
longer ladders of profile conditions (r59 `PRk_top` pattern).

## 8. Files

- `lean/Recon/Scratch/<R>/r78_move.lean`; here `r78_move.lean.txt`, `r78_add.lean.txt`,
  `compile.log`, `names.txt`.
- `wholemap.py` (`python3 wholemap.py P4 | A | g6 <graph6>`), `eig_check.py`, four logs.
