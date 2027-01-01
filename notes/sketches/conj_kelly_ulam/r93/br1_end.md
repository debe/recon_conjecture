# r93 BR1 end: Sections 6 to 10 of Rutz's skeleton with one doubled node

Status: sketch plus local compiles. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch, axioms `propext, Classical.choice, Quot.sound`, no placeholder;
[paper] argument of these sittings, not formalized; [unverified] not reread; [hyp] still a hypothesis.

Setting as in `br1.md`: one repeated walk pair {a, b}, quotient on the vertices other than b (n − 1 distinct nodes,
doubled node k = a), M̄ the folded matrix (entries in {−1,0,1} off row/column k, in {−2..2} there, M̄_kk = 0), S̄ its
nonzero rows, m̄ = |S̄|, ē = n − 1 − m̄. All indices are those of the **fold**: p = min{e : fold(M xᵉ) ≠ 0},
s = min{e ≥ 1 : fold(M Uᵉ) ≠ 0}, q = min(p, 2s + 1 + 2[ρ = 0]), J = ⌊(n − q − 2)/2⌋. Third sitting: **n ≥ 20**.
Fourth sitting: `PoleBridgeQ` is derived [local]; the ending has no bridge hypothesis (§6).

## 0. Files and commands

`lean/Recon/Scratch/r93_br1_end/` (gitignored). From `lean/`:
`borg schedule run --label r93-end -- sh Recon/Scratch/r93_br1_end/lc.sh <File> [olean]` (own files) and
`... sh Recon/Scratch/r93_br1_end/lcb.sh <File>` (compiles the read-only `r93_br1/<File>.lean` into the private olean
`r93_br1_end/olib/BR1End/<File>.olean`; used for `P4`, `Fold0`). `r93_br1`, `r93_rutz` are untouched.
Order: `Rows`, `Window`, `W3`, `Ker`, `Split`, `W3Lev`, `Fold62` (all with `olean`), `lcb.sh P4`, `lcb.sh Fold0`,
`QEnd olean`, `Bridge olean`, `Next olean`, `Lev olean`, `lcb.sh PoleK`, `WSys olean`, `Sub olean`, `PQ olean`,
`FoldP olean`, `Final olean`, `Plug`, `Check`. Full rebuild in this order in the fourth sitting: exit 0 for every
file, no error, no `sorry`; every `#print axioms` gives `[propext, choice, Quot.sound]`. Proof compilation
throughout; `PoleBridge`, `PoleBridgeQ` are Props, and `poleBridgeQ : PoleBridgeQ` is now a compiled proof.
Joint build with the sibling folder: `borg schedule run --label r93-end -- sh Recon/Scratch/r93_br1_end/glue.sh`
(copies the files to `glue/` with `BR1End.{PoleK,P4,Fold0}` replaced by the sibling's `PoleLib.{…}`, compiles them
as `BR1Glue.*`, then `Glue.lean`). Exit 0 against the sibling's oleans as they were at the time of the run (§6).

| File (lines) | Content | State |
|---|---|---|
| `Rows` (518) | `WRow`, `wl`, `row_bound_wt`, `extreme_row_wt`, `end_row_wt` (N8, N61, N71 for integer weights) | [local] |
| `Window` (198) | `wl_abs`, `wl_count`, `quot_window`, `quot_window3` ((15) on the quotient) | [local] |
| `W3` (100) | `two_deg_walks`, `w3_close` | [local] |
| `Ker` (247) | `St`, `mom_gen`, `mom_low`, `mom_mid`, `lev`, `level_ker` | [local] |
| `Split` (164) | `stP_lin_pow`, `stP_prod`, `cell_no_split`, `pole_small` | [local] |
| `W3Lev` (360) | `cell_one`, `class_one_level`, `w3_levels` | [local] |
| `Fold62` (301) | `wl_count0`, `ext_test_q`, `ar_*`, `fold_zero_q` | [local] |
| `QEnd` (395) | `lam_q`, `fold_A`, `h18_q`, `quot_end`, `br1_end` | [local] |
| `Bridge` (321) | `Mq`, `Mq_sum`, `Mq_symm/diag/ent/k2/ne/bal/K5/rec/lo`, `row_pos`, `Z_st`, `br1_pair` | [local] |
| `Next` (79) | `PoleQ`, `LevQ`, `PoleForm1`, `PoleBridge` (candidate Prop), `br1_final` | statement + [local] |
| `Lev` (191) | `row_bal`, `spread_row`, `lev_q`, `PoleBridgeQ` (Prop), `poleBridge_of`, `br1_final2` | statement + [local] |
| `WSys` (117) | `WSys` (weak pair, same body as the sibling's `Sys`), `wcp_pow`, `wcp_Y`, `wsys_of_pair` | [local] |
| `Sub` (123) | `cprof_T`, **`opp_rows_zero`** (the doubled node at the pole) | [local] |
| `PQ` (291) | `row_moment_ne`, `img_orth`, **`poleQ_abs`** (`PoleQ` from folded pairing identities) | [local] |
| `FoldP` (288) | `kap`, `flat`, `GoodF`, `fold_pairing`, `pi_fold`, `deg_profile4`, `pic_fold` | [local] |
| `Final` (256) | `poleQ_weak`, **`poleBridgeQ`**, **`br1_final3`**, `br1_final4`, `Mq_fold_eq`, **`br1_final5`** | [local] |
| `Plug` (44), `Glue` (61) | `wsys_of_copy`; `br1_of_poleForm`, **`br1_class`** (joint build only) | [local] |

## 1. Single-row lemmas (N8, N61, N71) [local]

`wl w = ∑ j, (w j).toNat`; `WRow u w ρ p s := Injective u ∧ (∃ j, w j ≠ 0) ∧ (∀ j, w j ≠ 0 → u j ≠ ρ) ∧ 1 ≤ p ∧ 1 ≤ s ∧
(∀ a < p, ∑ j, (w j : ℝ*) * u j ^ a = 0) ∧ (∀ a, 1 ≤ a → a < s → ∑ j, (w j : ℝ*) * ((u j - ρ)⁻¹) ^ a = 0)`.
- `row_bound_wt : s ≤ wl w ∧ p + s ≤ wl w + 2 ∧ (pole exterior to the support → p + s ≤ wl w + 1)`
- `extreme_row_wt h i0 (h0 : w i0 = 0) (hrec : ∑ j, (w j : ℝ*) / (u i0 - u j) = 0) hside hext : p + s ≤ wl w`
- `end_row_wt h (hs : 2 ≤ s) i0 h0 hρ0 hrec (hend : at most one support node on one side of i0) : p + s ≤ wl w + 1`
Any integer weights (expansion to a sign row on `Σ j, Fin |w j|`). A folded row i ≠ k has 2 wl − δ_i support nodes,
δ_i = [|M̄_ik| = 2]; rows a, b are never used as end rows.

## 2. Inequality (15) with one doubled node [local, abstract]

Exact form: 2(p − q) + (2s + 1 − q) + 3ē ≤ δ_e − z_e ≤ 1 for both end rows e of S̄ ∖ {k} (preprint: ≤ 2 − j), from
(A) m̄ + 3ē + 2 ≤ 3q and `end_row_wt`. `quot_window` (hypothesis `hA` = (A)):
`(∀ i, ∃ j, M i j ≠ 0) ∧ p = q ∧ (q = 2 * s ∨ q = 2 * s + 1) ∧ (card ι + 2 = 3 * q ∨ card ι + 3 = 3 * q)`.
`quot_window3` (adds degrees `dg`, `hmono`, `hbal`, `hlo`, `hhi`, `hD`): `p = q ∧ q = 2 * s + 1 ∧ card ι + 2 = 3 * q ∧
(∀ i ≠ k, dg i = 3 * s ∨ dg i = 3 * s + 1) ∧ (both occur off k) ∧ ∃ i ≠ k, dg i = dg k`.
So `br1.md` §8.3 item 3 is confirmed and sharpened (n = 3q − 2 and q = 2s are impossible). **Window W3:** ē = 0,
p = q = 2s + 1, n = 6s + 2, degrees exactly 3s and 3s + 1. (15) alone does not force a contradiction there.

## 3. The window W3 (Sections 8 to 10) [local, abstract; was paper in the second sitting]

Quotient of N = 6s + 1 = 3J + 4 nodes, J = 2s − 1, L̄ = c (X − ρ)^J, so (18) has a constant Λ. No pole functions, no
rationality of R, no degenerate case, s = 2 not special. Compiled pieces:
- `level_ker` (item "kernel"): a row `r` with `∑ j, r j * Q.eval (x j) = 0` for `natDegree Q ≤ 2 * s`, nodes
  `x j = d + ε * Z j` (d = d1 on `P`, d2 off it, `St (Z j) (w j)`), at most s + 1 levels on `P` and s off it:
  `∑ j, r j * (if P j ∧ w j = c then 1 else 0) = 0 ∧ ∑ j, r j * (if ¬ P j ∧ w j = c then 1 else 0) = 0`.
  (ε^α coefficient of (X − d1)^α (X − d2)^(α+k): `mom_gen`.)
- `cell_no_split`: a cell of finite distinct nodes with all level sums `clSum Z Fn Q a = 0`, `stP Q = C c`, c ≠ 0, and
  `stP Fn` a nonzero constant, or `(X − C u)^K` with `card ≤ K` and at most three levels, has one level
  (`cluster_residue` with `resid_const`, `resid_lemma82`). `pole_small`: depth zero, two levels, numerator
  `(X − C R)^J`, `st R = d`: at most J nodes at level d (`resid_shift`, `resid_two`).
- `cell_one`: the rescaling of block B820 for an arbitrary index type and numerator `(X i − R)^J`.
- `w3_levels (hdg : ∀ i, dg i = d1 ∨ dg i = d2) (both classes nonempty) (hX : X i = dg i + ε * Z i) (hZ : St (Z i) (w i))
  (hinj) (hs : 2 ≤ s) (hpoly : rows of M kill polynomials of degree ≤ 2 s in X) (levels: A.card ≤ 3 on d1, B.card ≤ 2 on d2)
  (h18 : ∀ g, (∀ i, ∑ j, M i j * g j = 0) → ∑ i, g i * ((X i − R)^J / ∏ j ∈ univ.erase i, (X i − X j)) = 0) :
  ∀ i i', dg i = dg i' → w i = w i'`. Depth one by the dichotomy "(d − R)/ε finite or not"; no hypothesis on R.
- `w3_close (hO : OnePair G a b) (hn : 5 ≤ n) (hdeg : two degrees) (hns : wc G 2 constant on degree classes) : False`.

## 4. Lemma 6.2 (the pole is not zero) and (A) on the quotient, n ≥ 20

Count [local in `fold_zero_q`]: an extreme e ≠ k of S̄ gives p + s ≤ l̄_e (`extreme_row_wt`) and 2 l̄_e ≤ m̄ − 1 + δ,
δ = [M̄_ek ≠ 0]; test (13) on S̄ gives (J − 1) + (n − 1 − q) + D̄ + 1 ≤ m̄. Hence 2D̄ + 3ē ≤ 4 + δ:
(ē, D̄) ∈ {(0, 1), (0, 2), (1, 1) with δ = 1}.
- **Case (b) of the second sitting is decided** [local]. If k is unchanged, column k of M̄ is zero, δ = 0, and
  2D̄ + 3ē ≥ 5 > 4: excluded by the count itself. If δ = 1 then k is changed, the unchanged node r is a vertex off
  the pair, every other vertex has one degree, and Base's `almost_regular_K5 (hP : Pair G H) r u
  (h : ∀ j, j ≠ r → wc G 1 j = u) : False` applies (no fold, r need not be unchanged): `Mq_K5`. (0, 1) is
  `two_degrees1`. `class_two`, `deg_balance`, the swap model and `pair_removal` are not needed for this case.
- (0, 2): v̄ = 0 on the smaller class C̄ by Vandermonde from the class moments of cost c₀ = 4 (`hclm`), then the test
  on S̄ ∖ C̄ gives |C̄| ≤ 1, against |C̄| ≥ 2 (a one-node class has a zero column by `hbal`). No extreme-row step,
  no `pair_inj`, no `lem42`.
- **Budget recomputed** [local, `ar_bud` by `omega`]: |C̄| + 4 + q ≤ n with 2|C̄| ≤ n − 1 and n ∈ {3q − 1, 3q − 2}.
  n = 3q − 1: holds iff q ≥ 7 (q = 5, 6 fail: n = 14, 17). n = 3q − 2: holds iff q ≥ 8 (q = 6, 7 fail: n = 16, 19).
  So it holds for every n ≥ 20 in both residue classes and both parities of q (n ≡ 0 mod 3 does not occur);
  **20 is the exact bound for c₀ = 4**, no larger bound is needed. Case (a) of the second sitting is gone.
- `fold_zero_q` [local]: all of this, hypotheses = quotient data with pole 0 (rows `WRow u (M i) 0 p s`, (3) off k,
  v̄ with class sums, moments `a + q + 1 ≤ n` and `(u i)⁻¹ ^ j`, `j + 1 ≤ J`, `hclm`, `hD`, `hK5`), conclusion `False`.
- `lam_q`, `fold_A` [local] (after block B612): from the moments of v̄ on S̄ and ρ ≠ 0,
  `S.card + 3 * (card ι − S.card) + 2 ≤ 3 * q`, i.e. (A). `h18_q` [local] (after B718): in the window the numerator
  is `C c * (X − C ρ)^J`, which gives (18) with constant Λ in any affine rescaling `X i = c2 * u i + c1`.

## 5. The chain [local]

`quot_end` (abstract quotient): `fold_zero_q` gives ρ ≠ 0; `fold_A` gives (A) and s ≥ 2 (from n ≥ 20);
`quot_window`, `quot_window3` give W3; `h18_q` gives (18); rows of M kill polynomials of degree ≤ 2s in X because
p = 2s + 1; `w3_levels` gives `(∃ d1 d2, ∀ i, dg i = d1 ∨ dg i = d2) ∧ ∀ i i', dg i = dg i' → w i = w i'`.
`br1_end`: the same on `{i : Fin n // i ≠ b}` with `u = xs G`, `dg = G.degree`, `w = wc G 2`, closed by `w3_close`.
`Bridge.lean` supplies, from `Pair1 G H a b` alone, with `Mq G H a b i j = rowq i j + (if i = a then rowq b j else 0)`,
`rowq x j = dM G H x j + (if j = a then dM G H x b else 0)`: symmetry, zero diagonal (`pair_entry`), entry bounds,
`Mq_ne` (`fold_zero_false`), `Mq_bal` (`deg_balance`), `Mq_lo` (l̄ ≤ l ≤ deg, deg + l ≤ n − 1), `Mq_K5`,
`Mq_rec` (`recip_off`, `recip_merged`), `Z_st` (second term of the expansion of X), two degrees (`two_degrees1`).

**`br1_pair (hP : Pair1 G H a b) (hn : 20 ≤ n) ρ p s q J hq hJ hrow v hv0 hvS hvcl hmomP hmomN hclm hker hlev : False`**
with exactly these hypotheses left ([hyp], all on `Q = {i : Fin n // i ≠ b}`, `M = Mq G H a b`; bundled as `PoleQ`, `LevQ`):
- `hq : q = min p (2 * s + 1 + if ρ = 0 then 2 else 0)`, `hJ : J = (n - q - 2) / 2`
- `hrow : ∀ i, (∃ j, M i j ≠ 0) → WRow (fun j : Q => xs G j) (M i) ρ p s ∧ xs G i ≠ ρ`
- `hv0 : ∃ i, v i ≠ 0`, `hvS : ∀ i, (∀ j, M i j = 0) → v i = 0`, `hvcl : ∀ d, ∑ i with G.degree i = d, v i = 0`
- `hmomP : ∀ e, e + q + 1 ≤ n → ∑ i : Q, v i * xs G i ^ e = 0`
- `hmomN : ∀ j, 1 ≤ j → j ≤ J → ∑ i : Q, xs G i * v i * ((xs G i - ρ)⁻¹) ^ j = 0`
- `hclm : ρ = 0 → (∀ i, ∃ j, M i j ≠ 0) → (two degrees on Q) → ∀ d e, e + 4 + q + 1 ≤ n → ∑ i with G.degree i = d, v i * xs G i ^ e = 0`
- `hker : ∀ g : Q → ℤ, (∀ i, ∑ j, M i j * g j = 0) → ∑ i, (g i : ℝ*) * v i = 0`
- `hlev : p = 2 * s + 1 → n = 6 * s + 2 → (∀ i, ∃ j, M i j ≠ 0) → (degrees 3s, 3s + 1 on Q) → ∀ d, ∃ A : Finset ℤ,
  (∀ j : Q, G.degree j = d → wc G 2 j ∈ A) ∧ A.card ≤ if G.degree a = d then 3 else 2`

`br1_final (hB : PoleBridge) (hP : Pair1 G H a b) (hn : 20 ≤ n) (h2 : mxp G H 2 = 0) ρ f0 f1 f2 c
(hpole : PoleForm1 G H a b ρ f0 f1 f2 c) : False` [local], where `PoleForm1` is the conclusion shape of
`pole51_at_pair` together with its hypothesis (pole form at the changed quotient nodes off the pair; at a, b either
the pole form at each changed one, or `(xs G a − ρ) * (Yv G a − Yv G b) = 0 ∧ ∀ j, dM G H a j + dM G H b j = 0`), and
`PoleBridge : Prop := ∀ n G H a b ρ f0 f1 f2 c, Pair1 G H a b → 20 ≤ n → mxp G H 2 = 0 → PoleForm1 G H a b ρ f0 f1 f2 c →
∃ p s q J v, PoleQ G H a b ρ p s q J v ∧ LevQ G H a b p s`. `lev_q (hP : Pair1 G H a b) ρ p s hrow : LevQ G H a b p s`
[local] removes the level count: `hlev` follows from `hrow`. So the final form is
**`br1_final2 (hB : PoleBridgeQ) (hP : Pair1 G H a b) (hn : 20 ≤ n) (h2 : mxp G H 2 = 0) ρ f0 f1 f2 c
(hpole : PoleForm1 G H a b ρ f0 f1 f2 c) : False`** [local], `PoleBridgeQ` = `PoleBridge` without `LevQ`.
`PoleBridgeQ` was a candidate Prop in the third sitting; it is derived in §6 (`poleBridgeQ`, [local]).

## 6. `PoleBridgeQ` derived; the ending without a bridge hypothesis [local]

**Hard sub-case first (`Sub.lean`).** Second alternative of `PoleForm1` with ξ = xs G a = ρ and Y_a ≠ Y_b. No budget
is spent: the sub-case forces rows a and b of M to vanish.
`opp_rows_zero (hO : OnePair G a b) (hS : WSys G a b (dM G H) (CProf G H)) (hn : 11 ≤ n) (hYc : CProf G H 2 (Yv G))
ρ f0 f1 f2 c (hc : c ≠ 0) (hpole : pole form at the changed quotient nodes off the pair)
(hopp : ∀ j, dM G H a j + dM G H b j = 0) (hxa : xs G a = ρ) (hY : Yv G a ≠ Yv G b) : ∀ j, dM G H a j = 0`.
Proof: T = Y − f0 − f1 x − f2 x²; V = (c − (x − ρ) T)·Y is a common profile of cost 5, it vanishes at every changed
quotient node off the pair (there (x − ρ) T = c) and V_a = c Y_a, V_b = c Y_b (there x = ρ). Pairing V with x^{e−1}
(`prof_pairing`, e + 6 < n) leaves ρ c (Y_a − Y_b)(M xᵉ)_a = 0: unchanged vertices off the pair are invisible
(`mxp_fold_zero`), rows a, b are opposite. ρ = ξ > 0 (`xs_pos`), so (M xᵉ)_a = 0 for e ≤ n − 7, and the sign test
on the n − 2 distinct nodes off the pair (`sign_row_zero`, needs n ≥ 11) gives row a = 0. This is the "cheap common
profile with different values at a and b" asked for in `br1.md` §4, available exactly in this sub-case. The
coordinator's two suggestions ((x − ρ)Yʲ profiles; `anti_symmetric` at low order) were not needed; note that
(x − ρ)U^{j+1} costs three units more than Uʲ, not one, so that route would not have kept the budgets.

**Folding the pairing (`FoldP.lean`).** `kap f = if row a of M is zero then f b else f a`; `flat f` puts `kap f` at a
and b; `GoodF f := (row a zero) ∨ (row b zero) ∨ f a = f b`. `fold_pairing (hab) f g (hf : GoodF f) (hg : GoodF g) :
∑ i : Q, flat g i * ∑ j : Q, Mq i j * flat f j = ∑ i, g i * ∑ j, dM i j * f j`. With U = T / c: `GoodF U` holds in
every case of `PoleForm1` (first alternative: both rows nonzero gives U_a = U_b = (ξ − ρ)⁻¹; second alternative:
Y_a = Y_b, or `opp_rows_zero`), and `flat U = (x − ρ)⁻¹` at every changed quotient node including k.
`pi_fold`: for e + 2m + (e′ + 2m′) + 2 < n, `∑ i j : Q, (x_i^(e+1) Ū_i^m) * Mq i j * (x_j^(e′+1) Ū_j^(m′)) = 0`.
`deg_profile4`: if x U = 1 off one vertex r then Z = U − x_r⁻¹(x U − 1) has x Z = 1 everywhere, M(x Z) = M 1 = 0,
and A(x Z) = deg is a common profile of cost 4 (one root adjoined; no second graph needed). `pic_fold`: the class
pairing identities of cost e + 4 for two degrees (indicator = affine function of deg; deg a = deg b).

**Indices and v̄ (`PQ.lean`).** `poleQ_abs (hO) (hm0 : mxp G H 0 = 0) (hne : ∃ i j, Mq i j ≠ 0) (hbal : Mq_bal shape)
ρ Ub (hUb : changed j → xs j ≠ ρ ∧ Ub j = (xs j − ρ)⁻¹) (hPI) (hPIc) : ∃ p s q J v, PoleQ G H a b ρ p s q J v`.
p, s are `sInf` over the folded row sums; both sets are nonempty by the weight test on a nonzero row
(`row_moment_ne`; the nodes (x − ρ)⁻¹ are distinct on all of Q because 0⁻¹ = 0). v̄ = M̄ f with
f = x^p (p = q), x^(−s) (ρ = 0, profile x·U^(s+1)), (x − ρ)^(−s) (ρ ≠ 0, profile x·U^s = (x − ρ)^(1−s) + ρ(x − ρ)^(−s),
first term killed by the definition of s or by M̄ 1 = 0). Profile cost q − 1 in the three cases, so `hmomP`, `hmomN`,
`hclm` are `hPI`, `hPIc` at the exact budgets of `PoleQ`; `hvcl`, `hker`, order 0 by symmetry (`img_orth`).

**Results (`Final.lean`).**
- `poleBridgeQ : PoleBridgeQ` [local].
- **`br1_final3 (hP : Pair1 G H a b) (hn : 20 ≤ n) (h2 : mxp G H 2 = 0) ρ f0 f1 f2 c
  (hpole : PoleForm1 G H a b ρ f0 f1 f2 c) : False`** [local]. No `PoleBridge` hypothesis.
- `br1_final4`: the same from `c ≠ 0` and the pole form at the changed quotient nodes off the pair only
  (third component by `pole51_at_pair`).
- **Weak pairs.** The sibling's `normalise` returns H′ = H or H′ = P H P (swap of a, b), and (G, P H P) is not an
  aligned pair, so `br1_final3` cannot consume its pole form. The pole part (`Sub`, `PQ`, `FoldP`, `poleQ_weak`)
  is therefore stated for `WSys G a b (dM G H′) (CProf G H′)` plus `CProf G H′ 2 (Yv G)`; the pole-free quotient
  facts (`br1_pair`, `lev_q`) stay with the aligned pair, because `Mq G H′ a b = Mq G H a b` (`Mq_fold_eq`, from the
  three statements of the sibling's `fold_swap` and the zero entry at the pair) and `PoleQ` depends on the second
  graph only through `Mq`.
  `br1_final5 (hP : Pair1 G H a b) (hn : 20 ≤ n) (hS : WSys G a b (dM G H′) (CProf G H′)) (hf : fold of H′ = fold of H)
  (hYc : CProf G H′ 2 (Yv G)) ρ f0 f1 f2 c (hpole : PoleForm1 G H′ a b ρ f0 f1 f2 c) : False` [local].
- **Joint build (`Glue.lean`, `glue.sh`).** `br1_of_poleForm (hP) (hn : 20 ≤ n) H′ p (hH′ : H′ = H ∨ H′ = swapG H a b)
  (hN : NPair G H′ a b p) (hF : PoleForm G H′ a b) : False` and
  **`br1_class (hP : Pair1 G H a b) (hn : 20 ≤ n) hcard hquad hcub : False`**, where `hcard`, `hquad`, `hcub` are
  verbatim the three hypotheses of the sibling's `pole_one_pair` (cardinality bound 2p + 3 ≤ |T0| for p ≥ 4, no
  quadratic relation, no cubic relation for Y on T0). [local], exit 0, axioms `[propext, choice, Quot.sound]`, against
  the sibling's oleans of this sitting (`PoleLib.Pole` built 2027-01-01 21:26:40, joint run 21:30). It is a snapshot:
  rerun `glue.sh` after any change there. `Plug.lean`: a verbatim copy of `Sys` is `WSys` by unfolding.

## 7. Verdict and odds

Sections 6 to 10 with one doubled node end in a contradiction for every n ≥ 20, given the pole form `PoleForm1` and
Y = A x² common (M x² = 0): `br1_final3`, `br1_final5`, local compile, no remaining hypothesis of this folder's
making. Not tested and not needed any more: joint consistency of the hypotheses of `quot_end` (they are now derived
from `Pair1` and the pole form). Checks run in the fourth sitting: full rebuild in order (exit 0 each); `grep` for
`sorry`, `admit`, `axiom`, `native_decide` in the folder: none; `#print axioms` for `opp_rows_zero`, `poleQ_abs`,
`pi_fold`, `pic_fold`, `wsys_of_pair`, `poleQ_weak`, `poleBridgeQ`, `br1_final3/4/5`, `br1_of_poleForm`, `br1_class`:
`[propext, choice, Quot.sound]`; text of the copied `Sys` definition diffed against the sibling's: identical.

What is still a hypothesis, all upstream of this folder: (1) `hcard` for p ≥ 4 (`RowSys2Card`, `r93_br1_card`);
(2) `hquad` (needs `rigidity1`, `br1.md` §5); (3) `hcub`. Nothing about Sections 6 to 10 is left.

First blocker: none inside the ending. The next formal obligation is upstream: the three hypotheses of `br1_class`,
fully quantified in `Glue.lean`.

Odds (estimates, not results): the ending as stated staying valid under review (fidelity of `PoleForm1`, `Pair1`,
`WSys` to the sibling's output): 90%, the joint build is the evidence. The class with one repeated pair for n ≥ 20
now depends only on `hcard`, `hquad`, `hcub`; their odds belong to `br1.md`, `br1_card.md`, `br1_rig.md`.
