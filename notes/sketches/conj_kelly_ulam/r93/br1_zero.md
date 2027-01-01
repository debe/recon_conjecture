# r93 BR1 zero: the vanishing fold row, type T1 (rows a, b of M zero)

Status: sketch plus local compiles. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch, axioms `propext, Classical.choice, Quot.sound`, no placeholder; [stmt] a Prop that
elaborates, not a theorem; [paper] argument of these sittings, not formalized; [unverified] not reread; [open].

Setting (`br1.md` §9): `NPair G H a b p`, `M = dM G H`, T1: rows a, b of M zero. Then M lives on T0 × T0, T0 is the
changed set, U = T0ᶜ ∋ a, b. Notation: t = |T0|, m = n − t, r = p − m = `rQ` − 1 (r ≥ 1 in T1), ξ = x_a = x_b,
u = A(e_a + e_b), u_a = A e_a, δ = u_a − u_b, q = first e with `uG G e a ≠ uG G e b`. Given: 2p + 5 ≤ t, 20 ≤ n.
State of the class (coordinator, sibling `r93_br1_t3`): T3 and T1 with q ≥ p compile locally. Left: T1 with q < p.

## 0. Files and commands

`lean/Recon/Scratch/r93_br1_zero/` (gitignored). From `lean/`:
`borg schedule run --label r93-zero -- sh Recon/Scratch/r93_br1_zero/lc.sh <File> [olean]`; order
`Col Tern T1 Cnt Entry Part` (first five with `olean`; `Part` needs `r93_br1_t3/olib`, which itself imports `ZeroLib.Col`).
Last run (1 Jan 2027, PoleLib oleans of 21:44, T3Lib of 22:30): six files, exit 0, 0 errors, warnings only
(deprecated `if_pos`/`if_neg`, one linter note); every `#print axioms` gives the three standard axioms.

| File (lines) | Content | State |
|---|---|---|
| `Col.lean` (229) | `FoldZeroTarget`, `NoQuadZero` [stmt]; `sign_support`, `col_one`, `t3_col`, `dvec`, `t1_col` | [local], sitting 1 |
| `Tern.lean` (270), `T1.lean` (115) | `exists_Hq0`, `ternary_lin`; `t1_first` (both superseded by `Cnt`, `Entry`) | [local], sitting 1 |
| `Cnt.lean` (228) | **`zero_of_many`**, `remove_exc2`, `cprof_prodShift`, **`multi_const`** | [local] |
| `Entry.lean` (296) | `adj_T1`, `adj_val`, **`t1_entry`**, `two_bin`, `Yv_twin`, **`t1_first_ne`** (case (d)) | [local] |
| `Part.lean` (214) | `colP_cnt`, `colP_sym`, `nq_T1_core`, **`nq_T1_part`**, `T1ColResidual` [stmt], **`nq_T1_of_residual`** | [local] |

## 1. Tests by counting zeros [local]

In T1 every common profile V has `Q_V(ξ) = 0` (third clause of `IsHq`, fold defect zero), so the doubled node is a free root.
```lean
theorem zero_of_many (hN : NPair G H a b p) (Hh) (hH : IsHq G H a b p Hh) (hma : mx G (dM G H) p a = 0)
    (hmb : mx G (dM G H) p b = 0) {e : ℕ} (V) (hV : CProf G H e V)
    (hroots : rQ G H a b p + e ≤ ((T0 a b (dM G H)).filter fun i => V i = 0 ∨ Hh.eval (xs G i) = 0).card) :
    ∀ i ∈ T0 a b (dM G H), Hh.eval (xs G i) ≠ 0 → V i = 0
theorem multi_const (hN : NPair G H a b p) (ha0 : ∀ j, dM G H a j = 0) (hb0 : ∀ j, dM G H b j = 0) {d : ℕ}
    (W) (hW : CProf G H d W) (hd : 2 * (rQ G H a b p + d) ≤ n) (S : Finset Hyperreal)
    (hS : ∀ i ∈ T0 a b (dM G H), W i ∈ S)
    (hbud : ∀ j, 1 ≤ j → j < S.card → (j + 1) * (rQ G H a b p + j * d) ≤ j * (T0 a b (dM G H)).card + j) :
    ∃ c : Hyperreal, ∀ i ∈ T0 a b (dM G H), W i = c
```
Proof of `multi_const`: for c ∈ S the profile ∏_{c' ≠ c}(W − c') of cost (|S| − 1)d vanishes off the class of c; if no
class can be dropped, every class has more than t − `rQ` − (|S| − 1)d nodes, against `hbud`. No product of interpolants
is formed, so it needs less than `ternary_lin`: in the notation above **t > (1 + 1/j) r + (j + 1) d for j < |S|**.
For three values: t > 2r + 2d and 2t > 3r + 6d (`ternary_lin` needed t ≥ 2r + 3d). `remove_exc2` is `remove_excQ`
under the budget its proof uses, `2 (rQ + d) ≤ n`.

## 2. Entry of the pair [local]

- **`t1_entry`**: V common of cost c, zero on T0, `V a = V b ≠ 0`, the other columns of supp V constant on T0, and the
  two budgets (`2 (rQ + c + 1) ≤ t + 1`, `3 (rQ + 2 (c + 1)) ≤ 2 t + 2`) ⟹ u constant on T0. First generation (c = 2)
  holds from 2p + 5 ≤ t alone; this replaces `t1_first`.
- **`t1_first_ne`, case (d)**: `D` common of cost 2, zero on T0, `D a ≠ D b`, both nonzero, other columns of supp D
  constant on T0, `Yv G a ≠ Yv G b`, 20 ≤ n, 2p + 5 ≤ t ⟹ `∃ ca cb, ∀ i ∈ T0, aE G i a = ca ∧ aE G i b = cb`.
  D_a + D_b ≠ 0: A(xD) has four values at cost 3 (`multi_const`, |S| = 4; the budget j = 3 uses 20 ≤ n).
  D_a + D_b = 0: δ has three values at cost 3; δ ≡ ±1 ends; δ ≡ 0 gives a third unchanged vertex (`Yv_twin`), so
  t + 3 ≤ n, and A(x D²) is binary at cost 5.

## 3. T1 with Y_a = Y_b through the sibling's closure [local]

`nq_T1_core` instantiates `closure_false` (`r93_br1_t3/Main.lean`; E = T0, free mode) and leaves its hypothesis
`hcolP` open: u, as a common profile of cost d0 with d0 + t ≤ n + 1, is constant on T0.
```lean
theorem nq_T1_part (hN : NPair G H a b p) (hn : 20 ≤ n) (ha0 : ∀ j, dM G H a j = 0) (hb0 : ∀ j, dM G H b j = 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card) (hY : Yv G a = Yv G b)
    (h : 3 * n ≤ 3 * (T0 a b (dM G H)).card + p + 3 ∨
      ∃ q, (∀ e < q, uG G e a = uG G e b) ∧ p + n ≤ 2 * q + (T0 a b (dM G H)).card) : ¬ QuadOn G H a b
def T1ColResidual : Prop := ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (a b : Fin n) (p d0 q : ℕ), NPair G H a b p →
  20 ≤ n → (∀ j, dM G H a j = 0) → (∀ j, dM G H b j = 0) → 2 * p + 5 ≤ (T0 a b (dM G H)).card → 3 ≤ q →
  (∀ e < q, uG G e a = uG G e b) → uG G q a ≠ uG G q b → 2 * q + (T0 a b (dM G H)).card < p + n →
  3 * (T0 a b (dM G H)).card + p + 3 < 3 * n →
  CProf G H d0 (fun k => aE Hyperreal G k a + aE Hyperreal G k b) → d0 + (T0 a b (dM G H)).card ≤ n + 1 →
  ∃ c : Hyperreal, ∀ i ∈ T0 a b (dM G H), aE Hyperreal G i a + aE Hyperreal G i b = c
theorem nq_T1_of_residual (hres : T1ColResidual) (hN) (hn) (ha0) (hb0) (hcard5) (hY : Yv G a = Yv G b) :
    ¬ QuadOn G H a b
```
`nq_T1_part`: first alternative is 2m ≤ r + 3 (`colP_cnt`), second is 2q ≥ p + m (`colP_sym`, `t1_col` at order q;
q = p is the sibling's `nq_T1x`). **`T1ColResidual` is the exact open obligation for Y_a = Y_b: 2m ≥ r + 4 and
3 ≤ q < (p + m)/2.** It is [stmt] only and may be too strong as stated (§4: the interface gives u, not e_a + e_b).

## 4. The separator: the two ranges do not overlap [paper]

Late entry, column of cost d = N + 2 (N nodes in R, N ≤ m − 1), ι = |supp δ ∖ T0|, N + ι ≤ m − 1.
- No separator needed: counting, u not constant ⟹ 2t ≤ 3r + 6d, so 6N ≥ r + 4m − 2.
- `t1_col` at q: u ≡ 1 if 2q ≥ r + d + 1 + ι. Separator small: u_a = A(x (Y_q − Y_q(b)) Z)/… is binary at cost d + q,
  binary test needs d + q ≤ m + 2; the factor identity (u − 1)(u − 2u_a) = 0 by counting needs q ≤ 2(m − N).
- With Z = e_a + e_b available (cost d − 1) the four classes of (u_a, u_b) can be counted: indicators of 11, 00 cost 2d,
  of 10, 01 cost D₁ = max(2d, d + q). Both 10 and 01 present (A): 2(t − r − D₁) ≤ r + d. One absent (B): the degree
  identity Σδ = 0 bounds the other by r − 1 + ι, and it has ≥ t − r − d − q nodes, so q ≥ m + 5. [rough, unverified]
- Remaining after all of this: (G1) q ≤ d, r ≤ m − 5, 5N ≥ r + 4m, 3 ≤ q ≤ (r + d + ι)/2; (G2) q ≥ m + 5,
  2q ≤ r + d + ι, r ≤ 2m − 4. With the present `hcolP` (only u): 2m ≥ r + 4 and q < (p + m)/2.
So for a long chain (N close to m) and 3 ≤ q ≲ (p + m)/2 neither range applies. n ≥ 20 removes only m ≤ 3.

## 5. The four ideas for late entry

1. Keep the pair in K: on K the vector x satisfies (ω − A_K)x = λ + cZ and A_K x² = F̃(x) − c₂Z with c = Σ ±x_i over
   the units whose column deviates at the pair. It is the walk vector of A_K + (c/2ξ)·J_{ab}, c/2ξ not real, so
   `Rigidity1` (real B, x the walk vector of a graph) does not apply; the ends of its proof (`TwoEnd`, `ThreeEnd`,
   `AntiEnd`) use all rows. A new rigidity statement, not a corollary. [paper]
2. Delete a unit v: TT for (G − v, H − v) holds without budget (cards), but `xs (G − v) = xs (H − v)` labelwise is
   M Aᵏ e_v = 0 for all k (for a chain: M u = 0, M A u = 0, …). Available only for short chains: M(xV) = 0 for every
   common V of cost ≤ m − 2 (pairing against polynomials of degree t − 1), so M(xu) = 0 when N ≤ m − 4. [paper]
3. Cheaper realisation: what is needed is any V vanishing on T0 with V_a = V_b ≠ 0 (no clearing of other units:
   `t1_entry`). For generations of sizes k₁, … the cost drops from N + 1 to about g + (separation inside one
   generation); for a chain of single nodes (D_j ∝ e_{v_j}) nothing is gained: cost g + 1 = N + 1. [paper]
4. Residual family, worst case: single-node chain v₁ – … – v_{g−1} – {a, b}; each v_j is joined to all or none of the
   rest; the relation Y = F(x) then holds at **every vertex except v₁**. With η = 0 it is a pendant path ending in the
   pair. Not excluded. No model satisfying all identities was constructed; abstractly the three interpolation
   conditions for u are consistent at t ≤ 1.5r + 3d (H' = h², u = q/h, deg q = r/2 + d, all roots on nodes).

Further tools, not formalized [paper]:
- H'-markers: for every common W of cost w, H'(x)W − Q'_W(x) (H' = Hh/(X − ξ)) vanishes on T0 and costs ≤ r + w.
  For W = A x^q its values at a, b differ by H'(ξ)·D_q. Inside the closure this marks the pair at cost r + q, and
  makes u_a binary at cost max(r + q + 1, d) when the other columns of its support are known; covers q ≤ m + 1 − r.
- When 0 is a simple root of Hh, every pair polynomial of the three-valued count has the extra root 0:
  u not constant ⟹ 2t ≤ 3r + 6d − 3.
- dim of the common profiles of cost ≤ c is at most p + c + 1, far below the number of rooted trees: many linear
  relations among tree profiles. Not used.

## 6. Y_a ≠ Y_b (q = 2) [paper; not written]

`closure_false` asks `Yv G a = Yv G b` in free mode, so this case needs a variant of the sibling's closure:
- one of D_a, D_b zero: the other vertex is an ordinary unit of the first generation; weaken `hfree` to
  D a = 0 ∨ D b = 0 ∨ D a = D b for the first profile.
- both nonzero: `t1_first_ne` gives both columns on T0. The state then has e_a, e_b at cost nu + 3 (one above `kap` in
  the separated state); deviations off T0 are detected at standard cost by A(x(D_a e_a + D_b e_b)) when D_a ≠ −D_b.
  **Sub-blocker:** D_a = −D_b and a later vertex with A_ka = A_kb ≠ η needs e_a + e_b from D² (cost nu + 3, column
  nu + 4), one above the binary budget when R fills U and t ≤ 2p + 6.

## 7. Tournaments, H1 twists

Every lemma uses `exists_Hq` (weighted Kelly with symmetric A) and M symmetric with M_ab = 0; nothing is available for
tournaments. H1 twists have zero fold on every orbit: `NPair` fails, all statements are vacuous. The hypotheses of
`multi_const`, `t1_entry`, `t1_first_ne` were not tested for joint consistency.

## 8. Verdict and odds (estimates, not results)

- T1, Y_a = Y_b: reduced in local compile to `T1ColResidual`. As stated (u only): about 15%. With the closure passing
  e_a + e_b and the list of §4, §5: gaps G1, G2 remain; about 25% without a new identity.
- T1, Y_a ≠ Y_b: the column lemmas compile; closure variant not written; about 55% up to the sub-blocker of §6.
- `NoQuadZero` in T1 in full: about 15%. What would settle it: a rigidity statement with one exceptional row (§5.4), or
  a Sys-level model of the single-node chain.

Next formal obligations: (1) expose in `closure_false` the unit e_a + e_b (cost d0 − 1) in `hcolP`, then formalise
§4 A/B as `t1_entry_sep` on top of `zero_of_many`; (2) the `hfree` weakening of §6; (3) `T1ColResidual`, or the
statement "relation at all rows but one pendant row" as a candidate Prop next to `Rigidity1`.
