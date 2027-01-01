# r93 BR1-card: Lemma 4.2 on the quotient (`RowSys2Card`)

Status: local compiles plus one open case. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch, axioms `propext, Classical.choice, Quot.sound`, no placeholder; [stmt] a Prop that
elaborates; [paper] argument not formalized; [search] exhaustive finite enumeration, never evidence for all p; [open].

Target: `RowSys2Card 4` (`r93_br1/Model.lean`), consumer `br1.md` §8.2 item 2 (N5b on the quotient with k deleted).
**Result after the second sitting: `RowSys2Card 3` [local]; order `2p + 3` excluded for every `p ≥ 4`
(`rowsys2_ne3_p4`) [local]; `RowSys2Card 4` reduced [local] to `RowSys2Ne3p3` [stmt, open]: no system with `p = 3` on
exactly 9 nodes. For that case §3 has a paper argument (three explicit configurations), not formalized.**

## 0. Files and commands

All in `lean/Recon/Scratch/r93_br1_card/` (gitignored). From `lean/`:
`borg schedule run --label r93-card -- sh Recon/Scratch/r93_br1_card/lc.sh <File> olean`, in the order
`ext Model` (compiles `r93_br1/Model.lean` unchanged into `olib/CardLib/Model.olean`), `Units`, `Card`, `Units2`, `Rows2`,
`Enum2`, `Top3`, `Ext2`, `Mut3`, `Bot3`, `Mid3`, `Two3`. Imports: `BR1Lib.Base` (read only, `r93_br1/olib`), `CardLib.*`
(own oleans). Last runs: each file exit 0, no error, no placeholder, axioms as above.

| File | Content [all local] |
|---|---|
| `Units.lean` (585) | `WEnu`, `wenu_exists`, `wenu_seg`, `wenu_psum`, `alt_weak`, `WR`, `flip_w`, `root_w`, `Lp_lin_w`, `unit_count`, `unit_shapeA` |
| `Card.lean` (344) | `UIdx`, `wr_of_row2`, `row_count2`, `row_weight_le`, `row_weight_eq`, `rowsys2_ge`, `row_par2`, `refl_sys2`, `rowsys2_ne2`, **`rowsys2_card3 : RowSys2Card 3`** |
| `Units2.lean` (162) | `unit_count1`, `unit_shapeB`, `RowSys2Ne3` [stmt], `rowsys2_card4_of_ne3 : RowSys2Ne3 → RowSys2Card 4` |
| `Rows2.lean` (118), `Enum2.lean` (122) | `row_psumA/B`, `row_weight_even`, `row_count2B`, `row_enuA`, `row_enuB`, `cmp2` |
| `Top3.lean` (208) | `full_of_top`, `ne3_top`, `ne3_extreme` |
| `Ext2.lean` (139) | `two_ext_w`, **`ext2`** (port of N42c: two proportional exterior rows of weight `2p+2` cannot exist) |
| `Mut3.lean` (131) | `row_enuA_top` (exterior row from above, same `± Tt` form), `mutual3` (two exterior rows with equal absolute values) |
| `Bot3.lean` (436) | `form3`, `psF`, `psD`, `alt_virt`, `dblA`, `dblB`, `row_seq3`, `omit_mutual3`, **`bottom_pos`** |
| `Mid3.lean` (78) | `top_pos`, **`mid_pos`** |
| `Two3.lean` (256) | **`two_pos`**, `two_pos'`, **`rowsys2_ne3_p4`**, `RowSys2Ne3p3` [stmt], `rowsys2_ne3_of_p3`, `rowsys2_card4_of_p3 : RowSys2Ne3p3 → RowSys2Card 4` |
| `enum/*.py` | finite enumerations of §4 [search] |

## 1. Fidelity of `RowSys2` against the quotient (`Recip1.lean`)

Quotient: nodes `V ∖ {a, b} ∪ {k}`, restricted to the nodes with nonzero row of M̄; `M̄_ij = M_ij`, `M̄_ik = M_ia + M_ib`.
- Present and matching: distinct nodes (`xs_ne`), symmetry, zero diagonal **including `M̄_kk = 2 M_ab = 0`** (`pair_entry`:
  a, b are not adjacent in the difference), entries `{-1,0,1}` off the line of k and `{-2..2}` on it, the moments
  (fold of `M xᵉ` for `e < p̄`), `3 ≤ p` (`p_ge_three1`), reciprocal identity in rows `i ≠ k` (`recip_off`; the two terms
  at a, b merge to `M̄_ik / (x_i − x_k)`) and in row k (`recip_merged`; the Lean sum over all j has the term `0 / 0 = 0` at k).
- `RowSys2` needs `k` inside the index type, so it covers "row k of M̄ is nonzero". If that row is zero the restricted
  system is an ordinary `RowSys` and `row_sys_card` gives `2p + 5`. The consumer must split on this.
- Quotient facts that `RowSys2` omits: (a) row k is `c_a + c_b` with two sign rows, each with vanishing moments of orders 0
  and 1 (`pair_mxp_low`), and with opposite moments up to `p̄ − 1`; (b) `deg_balance` (every row, also rows a and b
  separately, sums to zero on each degree class); (c) `|fold| + |difference| ≤ 2` is automatic and carries no constraint
  on M̄ alone (every value in `{-2..2}` is a sum of two signs).
- **No counterexample to the statement as written was found**, and none of (a)–(c) was needed for c = 3. Row k is
  never used below except through `M i k = M k i` and `row_count2`. No repair of the statement is proposed.

## 2. What compiles, in the order of the argument

A row of the quotient is unfolded to unit steps: `UIdx (M i) = Σ j, Fin |M i j|`, node map not injective, equal nodes
carry equal signs (`WR`, weak form of `FR_N42a`). `newton_coeff` never used injectivity; the sign test is recovered on the
set of values (`alt_weak`); `flip`, `root`, `Lp_lin` port verbatim with a monotone enumeration (`WEnu`, ties allowed).
- `unit_count`: `l ≥ p`; `l ≥ p + 1` if all units are on one side of z. `unit_count1`: same with at most one unit on a side.
- `unit_shapeA` / `unit_shapeB`: with `l = p + 1` and no / exactly one unit below z the signs are `± tauA` / `± tauB`.
- `row_count2 h i (hs : support above ∨ support below) : 2 * p + 2 ≤ ∑ j, (M i j).natAbs` (row k included).
- `rowsys2_ge : RowSys2 u M p k → 2 * p + 2 ≤ Fintype.card ι` (an end row other than k has weight ≤ card).
- `row_par2 h i (hik : i ≠ k) (hs : support above) (hw : weight = 2p + 2) (hk2 : |M i k| = 2) :
  Odd #{j | M i j ≠ 0 ∧ u j < u k}` (the doubled node fills one pair of `tauA`).
- `rowsys2_ne2 : RowSys2 u M p k → Fintype.card ι ≠ 2 * p + 2`. At equality the end row(s) other than k are full with
  `±2` at k; parity from both ends gives `card` odd (k interior) or an even count `2p` where an odd one is needed (k at
  an end). This is the argument sketched in `br1.md` §3.3, with parity replacing the "difference (1,1,0,−2,…)" remark.
- `row_enuA`, `row_enuB`: along a strict enumeration ν of the nodes,
  `∑ r < q+1, M i (ν r) = c * Tt_N42d (∑ r < q+1, |M i (ν r)|)` (end row), same with `Tb_N42d` (one support node of
  weight one below). `cmp2`: a nonzero combination `c · row i − d · row i'` has p alternating running sums.
  **With these every case of order 2p + 3 is a statement about the integer sequences `r ↦ |M i (ν r)|`.**
- `ne3_extreme h (hc : card = 2p + 3) : ¬ (∀ j, u j ≤ u k) ∧ ¬ (∀ j, u k ≤ u j)`. If k is the top node it closes no pair
  of `tauA` or `tauB` (`full_of_top`: `T(2p) = T(2p+2) = 0`), the two lowest rows are those of the distinct case, and
  the comparison of N42d applies verbatim (`cmp_nonneg`).

## 3. Order `2p + 3`, doubled node interior (second sitting)

Positions counted from 0 along a strict enumeration ν; `m = 2p + 3`; κ the position of k; by `ne3_extreme`
`1 ≤ κ ≤ 2p + 1`. A row `i ≠ k` at position 0, 1, m−2 or m−1 has weight exactly `2p + 2`, so (`row_seq3`) it is
**full** (`|M i j| = 1` for all `j ≠ i`) or **doubled** (`|M i k| = 2` and exactly one further position `a` omitted).

Argument, all [local] unless marked:
1. `ext2` + `mutual3` + `omit_mutual3`: two exterior rows `≠ k` (each with its support on one side of its own node)
   have a nonzero common entry. Hence `M(ν 0)(ν 1) ≠ 0` and `M(ν 0)(ν (m−1)) ≠ 0`.
2. **Split k into two adjacent positions** (`alt_virt`): every such row then omits exactly one of `2p + 4` positions
   (a full row omits one copy of k, either one), the running weights become `v − [a' ≤ v]`, and alternation on the
   real positions gives alternation on the split positions. So the integer lemma of the distinct case,
   `omit_N42e` (Base), applies unchanged to rows 0 and 1: `a' ≤ 5 ∧ 2p + 1 ≤ b'`.
3. The doubled node must fill a same-sign pair (`dblA`: running weight before k odd for a `tauA` row; `dblB`: in
   `{0,2,3}` or odd `≥ 5` for a `tauB` row).
4. `bottom_pos h hc hν (hκ : ν κ = k) (2 ≤ κ) (κ ≤ 2p+1) : κ = 3 ∨ κ = 4 ∨ (κ = 2p+1 ∧ ∃ a, 2 ≤ a ∧ a ≤ 5 ∧
   row 0 is doubled with omitted position a)`. `top_pos` is its reflection (`refl_sys2`, `enu_refl_N42e`).
5. `mid_pos : κ = 1 ∨ κ = 2p + 1 ∨ (p = 3 ∧ κ = 4)`.
6. `two_pos (hκ : ν (2p+1) = k) : p = 3 ∧ row 0 is doubled with omitted position 5`: the highest row is full
   (`dblA` at weight `2p`), and `Tt(W₀) + Tt(W_top)` is nonzero only at positions `< a ≤ 5` (signs `+ + − − +`) and at
   κ (sign `(−1)^p`), so it has `p` alternations only for `p = 3`, `a = 5`.
7. `rowsys2_ne3_p4 : RowSys2 u M p k → 4 ≤ p → Fintype.card ι ≠ 2 * p + 3`.

**Open, exact:** `def RowSys2Ne3p3 : Prop := ∀ ι [Fintype ι] u M k, RowSys2 u M 3 k → Fintype.card ι ≠ 9` [stmt].
What the compiled lemmas leave at `p = 3`, `m = 9` and how each configuration dies [paper; the three configurations
and the killing combinations were also found by `enum/e8.py`, search]:
- (A) κ = 7 (κ = 1 is its reflection): row 0 doubled with omitted position 5 [local, `two_pos`]; row 8 full (inside
  the proof of `two_pos`), row 1 full (inside `bottom_pos`: `b' = κ`). `M(ν0)(ν1) = M(ν1)(ν0)` and
  `M(ν0)(ν8) = M(ν8)(ν0)` fix the signs (`d = −c`, `e = c`); the running sums of row 0 + row 1 + row 8 are
  `c · (2,2,1,0,1,−1,0,0,0)`: two alternations, three needed. No pair of these rows suffices [search].
- (B) κ = 4: row 0 and row 8 full; row 1 doubled with omitted position `b ∈ {6,7}`, row 7 doubled with omitted
  position `b̄ ∈ {2,1}`, and `b = 7 ⟺ b̄ = 1` by symmetry. Signs are fixed through row 0 (`M(ν0)(ν1)`, `M(ν0)(ν7)`).
  Row 1 + row 7 is `±(0,1,1,0,−4,0,1,1,0)` or `±(0,0,2,0,−4,0,2,0,0)`: at most two sign changes, three needed.
Needed to formalize: export from `bottom_pos` the type of row 1 and the running-sum formulas (they are local `have`s
now); an `alt_N42a` instance for a three-row combination (the proof of `cmp2` with one more term); for (B) the rows
7 and 8 through the reflected system. Estimated 300–400 lines, no new idea.

Checks asked for in the second sitting:
- **Can the use live with `2p + 3`?** No. N5b with k deleted needs `2r̄ + 5 ≤ m̄ − 1`, i.e. `m̄ ≥ 2p + 4 − 2ē`
  (`br1.md` §8.2, `r̄ = p − ē − 1`, `ē = n − 1 − m̄`). For `ē ≥ 1` the compiled `rowsys2_ge` (`m̄ ≥ 2p + 2`) already
  suffices; for `ē = 0` the bound `2p + 4` is needed exactly and `2p + 3` misses by one node wherever k sits
  (k is deleted in every case). So `RowSys2Card 4` is needed only when every quotient node has a nonzero row [paper].
- **The two omitted facts** (row k = sum of two sign rows with moments 0 and 1; degree balance): not needed for
  `p ≥ 4`. Degree balance alone kills nothing (`enum/enum5.py` [search]); row k is never used. No new hypothesis set was
  introduced; `RowSys2` stays the statement. For the `p = 3` case they are not needed either [paper].

## 4. Enumeration [search]

`enum1.py`: all rows at positions 1, 2, m−1, m (1-indexed, other than k) allowed by `unit_shapeA/B`, symmetry among
them, and the alternation test for every combination with coefficients in {−1,0,1}: 0 surviving configurations for
`m = 2p + 2` and `m = 2p + 3`, p = 3,…,8. `e6.py`/`e7.py`: which pairs of rows suffice (two lowest + two highest rows:
nothing left for p ≥ 4, two configurations for p = 3). `e8.py`: the p = 3 configurations (A), (B) with all killing
combinations. `e9.py`: the split-position translation of `omit_N42e` tested against direct computation, p = 3..8, no
violation. None of this is evidence for general p; the general-p part is now the compiled §3.

## 5. Tournaments, odds, next obligation

- Nothing here uses graphs: the statements are about a symmetric integer matrix on distinct hyperreal nodes. Symmetry
  of M enters through `M i j = M j i` between the four end rows (items 1, 4 of §3). Tournaments enter upstream.
- Odds (estimates, not results): `RowSys2Ne3p3` true as stated 93% (exhaustive over the compiled row shapes at
  m = 9 [search], plus the paper argument above); closable in Lean from the compiled tools 80%.
  `RowSys2Card 5` not examined.
- **Next formal obligation for a builder:** `RowSys2Ne3p3`, along (A) and (B) above; then
  `rowsys2_card4_of_p3` gives `RowSys2Card 4`. The consumer must still split on "row k of the quotient is zero"
  (§1) and on `ē = 0` versus `ē ≥ 1` (§3).
