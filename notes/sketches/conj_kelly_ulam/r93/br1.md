# r93 BR1: Rutz's skeleton with exactly one repeated walk pair

Status: sketch plus local compiles. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch with axioms `propext, Classical.choice, Quot.sound` and no placeholder;
[paper] argument of this session, not formalized; [stmt] a Lean Prop that elaborates, not a theorem; [open].

Setting. G, K aligned hypomorphs on `Fin n`, n ≥ 14, not isomorphic, M = A − A′, x the common walk vector at ω.
Exactly one pair a ≠ b has equal walk sequences (`OnePair G a b`), so x_a = x_b and x is injective otherwise.
Fold: the quotient has n − 1 distinct nodes, the doubled node k = {a, b}; M̄_ik = M_ia + M_ib ∈ {−2..2},
row k of M̄ = row a + row b, M̄_kk = 2 M_ab. P = the transposition (a b).

## 0. Files and commands

All in `lean/Recon/Scratch/r93_br1/` (gitignored). Compile from `lean/`:
`borg schedule run --label r93-br1 -- sh Recon/Scratch/r93_br1/lc.sh <File> [olean]`.
Private oleans live in `r93_br1/olib/BR1Lib/` and are imported as `BR1Lib.<File>` (`lc.sh` adds that root to
`LEAN_PATH`; nothing was written outside `r93_br1/`). Rebuild order: `python3 gen_base.py` (in `r93_br1/`), `Base olean`
(73 s), `lake env lean -o Recon/Scratch/r93_br1/olib/BR1Lib/Anti92.olean Recon/Scratch/r92_rep/anti.lean`, `Recip1 olean`,
then `P4`, `Model`, `Fold0` (3 s each). Last run: all four exit 0, no error, no placeholder.

| File | Content | State |
|---|---|---|
| `gen_base.py` → `Base.lean` (7998 lines, namespace `Recon.BR1`) | copy of `r93_rutz/Full_slim.lean` lines 1–7793, K3 without `recip`, `prof_pairing`, `cprof_*`, `pow_form`; `Pair` weakened to `14 ≤ n ∧ aligned ∧ ¬iso`; `pair_inj` deleted | [local] compiles unchanged otherwise |
| `Recip1.lean` | `OnePair`, `Pair1`, `BR1Statement` [stmt], `merged_alg`, `edge_hyper`, `recip_off`, `pair_entry`, `recip_merged` | [local] |
| `P4.lean` | `fold_sum`, `p_ge1`, `two_degrees1`, `p_ge_three1` | [local] |
| `Model.lean` | `RowSys1`, `RowSys2`, `RowSys2Card` [stmt]; `rowsys1_model`, `rowsys1_no_card` | [local] |
| `Fold0.lean` | `path3_star`, `fold_zero_false` (uses r92 `one_pair_anti_graph`) | [local] |
| `PoleK.lean` (second sitting, §8) | `weight_test`, `pair_moment_at`, `pair_moment`, `anti_symmetric`, `pair_removal`, `pole_at_pair`, `cprof_Y`, `pole51_at_pair`, `weight_fold`, `single_removal` | [local] |

## 1. What compiles

- **No distinctness is used up to (5).** `Base.lean` compiles with the weakened `Pair`: all node lemmas (N1 … N101, SP, CRL,
  RA, R80–R82, R2, RS, AS, W), the whole of L31 (its own hypothesis), and for every aligned nonisomorphic pair:
  `pair_xs, pair_wc, pair_ker_wc, pair_mxp_low, pair_chg, deg_balance, class_two, two_degrees, hom_weighted, tree_total,
  prof_pairing, cprof_*, pow_form, recip_cleared, dM_row`. These are usable for any number of repeated rows (also on H1 leaves).
- **(3) with one doubled node** (`Recip1.lean`), for `hP : Pair1 G H a b`:
  - `recip_off hP i (hia : i ≠ a) (hib : i ≠ b) : ∑ j, (dM G H i j : Hyperreal) / (xs G i - xs G j) = 0`
  - `pair_entry hP : dM G H a b = 0` (double pole)
  - `recip_merged hP : ∑ j ∈ (Finset.univ.erase a).erase b, ((dM G H a j : Hyperreal) + dM G H b j) / (xs G a - xs G j) = 0`
  - Tool: `merged_alg` (any infinite field, char ≠ 2): if `Σ_{i,j} m_ij x_i x_j Π_{l≠i,j}(1 + x_l c)` vanishes for all c,
    m symmetric with zero diagonal, m_ab = 0 and exactly the nodes a, b coincide, then
    `Σ_{j≠a,b} (m_aj + m_bj) x_j/(x_a − x_j) = 0` (derivative of the edge polynomial at its double root).
  So M̄ satisfies (3) in every row, on n − 1 distinct nodes. Rows a and b have no identity of their own.
- **(4) on the quotient, and Lemma 4.1 for free** (`P4.lean`):
  `p_ge1 hP p (hpn : p < n) (hv : (∃ i, i ≠ a ∧ i ≠ b ∧ mxp G H p i ≠ 0) ∨ mxp G H p a + mxp G H p b ≠ 0) :
  (Finset.univ.image fun i => G.degree i).card + 1 ≤ p` and `p_ge_three1 … : 3 ≤ p`.
  Reason: the deck budget is n, the quotient has n − 1 nodes, so the sign test gains one; a graph with one repeated
  pair is not regular. `p` is any order at which the fold of M xᵖ is nonzero; vanishing below p is not used.
  **B41a, B41b (stars, CRL, Lemma 3.1 with B = (A + A′)/2) are not needed for BR1.**
- **The fold of M is not zero** (`Fold0.lean`):
  `fold_zero_false hP (hrest : ∀ i l, i ≠ a → i ≠ b → l ≠ a → l ≠ b → dM G H i l = 0)
  (hfold : ∀ i, i ≠ a → i ≠ b → dM G H i a + dM G H i b = 0) : False`.
  This closes the two inputs left open in r92 (`hpath` from `tree_total` with the star pair (A xᵉ)(A xᶠ), `hpair` from
  `pair_entry`). So **BR1 ⇔ "M̄ ≠ 0 is impossible"**, and the first fold defect p̄ = min{e : fold(M xᵉ) ≠ 0} exists
  ([paper]: Vandermonde on the n − 1 nodes turns "fold(M xᵉ) = 0 for e ≤ n − 2" into `hrest`, `hfold`; `vander_BP` is in Base).
- **Lemma 4.2 does not survive verbatim** (`Model.lean`): `rowsys1_model : RowSys1 (fun j => (mu j : Hyperreal)) mM 3 8 9`
  on `Fin 10`, and `rowsys1_no_card : ¬ ∀ ι u M p a b, RowSys1 u M p a b → 2 * p + 5 ≤ Fintype.card ι`.

## 2. Survival table (skeleton order)

| Skeleton statement | One doubled node | Replacement / state |
|---|---|---|
| node lemmas, RS, AS, W, L31a–h | unchanged | [local] Base |
| `pair_xs … two_degrees, hom_weighted, tree_total, prof_pairing, cprof_*, pow_form` | unchanged | [local] Base |
| `pair_inj` | false | `xs_ne` [local] |
| `recip` (K3) | false in rows a, b (singular term) | `recip_off, pair_entry, recip_merged` [local] |
| `pIdx_spec, pIdx_bounds` | unfolded p exists, 2 ≤ p [paper]; but M xᵖ may be g(e_a − e_b), fold zero | use p̄; existence via `fold_zero_false` [local] + Vandermonde [paper] |
| `p_ge` (4) | false when the fold of M xᵖ is zero; otherwise one better | `p_ge1` [local]; sharp form n + D ≤ p̄ + m̄ [paper] |
| `M_Xc` | only for the fold below p̄; rows a, b only in sum | [paper] |
| `lem41_lin, lem41_false, lem41` | not needed | `p_ge_three1` [local] |
| `lem42`, `row_sys_card` | verbatim if at most one of a, b is in S (RowSys holds on S) [paper]; false as a statement about unfolded rows [local]; on the quotient unknown | `RowSys2Card c` [stmt]; c = 3 [paper]; Section 5 consumes c = 5. **First blocker** |
| `cprof_Ypow`, `pole_profile` | need M x² = 0 in rows a and b separately, i.e. no antisymmetric defect below p̄ | normalisation, §3 item 2 [open] |
| `exists_H`, `rat_form` | hold on S̄ ∖ {k} with the paper's budget (r̄ = p̄ − ē − 1 pays for the lost node) [paper] | not formalized |
| `remove_exc`, `binary_const` | pass at k without separators (§8) | `single_removal`, `pair_removal`, `pole_at_pair` [local] |
| `no_quadratic` | needs Lemma 3.1 for a graph with one repeated pair when a, b ∈ K; unit vectors at a, b not separable | `rigidity1` [open], §5 |
| `no_cubic, pole_raw, pole_rat, pole51` | downstream | not attempted |
| §6–7 (`row_data, row_bounds, lem61, lem71, lam12, narrow15`) | rows meeting a or b see U_a, U_b, which are not 1/(x − ρ) unless the pole form holds at a, b; N8, N61, N71 need a double root (interlacing of derivatives of order ≥ 1 survives for multiplicity ≤ 2 [paper]) | not attempted |
| §8–10 | not re-read. Expected [paper]: an equitable partition with a cell of ≥ 3 vertices (or two cells of size 2) still contradicts one repeated pair; the window left by (15) is narrower but not empty | not attempted |

## 3. New obligations, exact

1. [local] `recip_off`, `pair_entry`, `recip_merged`, `p_ge1`, `p_ge_three1`, `fold_zero_false` (above).
2. [open, paper sketch] **Normalisation of the antisymmetric defect.** With p the unfolded index:
   `anti_step : Pair1 G H a b → (∀ e < p, mxp G H e = 0) → (∀ i, i ≠ a → i ≠ b → mxp G H p i = 0) →
   mxp G H p a + mxp G H p b = 0 → mxp G H p a ≠ 0 →
   2 * p + 2 ≤ n ∧ ∀ e ≤ p, mxp G (H.comap (Equiv.swap a b)) e = 0`.
   Sketch: row a is a nonzero sign row on distinct nodes with p vanishing power sums, so 2p ≤ n − 2 (NI). `prof_pairing` with
   V = x^{p−1} gives U_a = U_b for every common U of cost ≤ n − p − 2, in particular (A xᵉ)_a = (A xᵉ)_b for e < p.
   `tree_total` on the pair ((A xᵖ)², (A′xᵖ)²), cost 2p ≤ n − 2, gives {(A xᵖ)_a, (A xᵖ)_b} = {(A′xᵖ)_a, (A′xᵖ)_b}, hence the swap.
   Consequence: of K and PKP one has a nonzero fold at its first defect. **Cost:** PKP is hypomorphic with the same x but its
   cards at a, b are crossed, so `Pair` (aligned) must be replaced by "hypomorphic, equal walk vector, not isomorphic";
   `deg_balance` then has to be re-derived (it follows from M̃ xᵉ = 0 for e ≤ D − 1 by Lagrange on the D degrees and
   standard parts [paper]). Not needed if G − a ≅ G − b.
3. [stmt] `RowSys2 u M p k` and `RowSys2Card c : ∀ ι u M p k, RowSys2 u M p k → 2 * p + c ≤ Fintype.card ι` (`Model.lean`).
   Wanted: c = 5. [paper] c = 3: every end row i ≠ k has l̄ ≥ p + 1 (Newton with one double root; P′₊(ξ_i) = P′₋(ξ_i) = 0 is
   impossible at an end), support ≥ 2p + 1, so m̄ ≥ 2p + 2; at equality the two rows at the end not containing k are the
   patterns τ_A, τ_B read in unit steps with k doubled at an odd position ≥ 5, and their difference is (1, 1, 0, −2, 0, …),
   no sign change. Row k itself only gives l̄_k ≥ p + 1, i.e. p + 1 support nodes. Cases m̄ = 2p + 3, 2p + 4: not done.
4. [open] `rigidity1`: `rigidity` with `hinj` replaced by "exactly one pair of equal walk values" and `7 ≤ card V`. §5.
5. [local, §8; was open] Pole form at the doubled node: for common W of cost ≤ 3 vanishing on S̄ ∖ (Z ∪ {k}): W a = 0 ∧ W b = 0. §4.

## 4. Models of the surviving identities

- **Swap model (first genuine failure).** M = δ sᵀ + s δᵀ, δ = e_a − e_b, s a sign vector off the pair with vanishing power
  sums of orders < p. Fold zero. It satisfies M1 = Mx = 0, `pow_form`, (3) in the three surviving forms, symmetry,
  entries ±1, and it violates the conclusions of `p_ge`, `lem42` (m = 2p + 2 is possible; `rowsys1_model` has p = 3, m = 10).
  Every one-edge identity is blind to it. It is excluded only by the path identity with exponents (e, 1, f) **and**
  non-isomorphism: it is K = PGP (`fold_zero_false`). No identity excludes it, and none should.
- **Pole form at k (cases where `remove_exc` gives nothing). Superseded by §8: both cases are excluded.** Let c_a, c_b be the columns a, b of M and W = C(x)Y − B(x).
  The identities give only: W_a c_a + W_b c_b has vanishing power sums through n − p − 3. If the moment sequences of
  c_a, c_b (orders p … n − p − 3) are not proportional, W_a = W_b = 0. Otherwise: (β) c_a = c_b and W_b = −W_a: the two
  values Y_a, Y_b lie symmetrically about B/C(ξ_k); (δ) v_b c_a − v_a c_b ≠ 0 with n − p − 2 vanishing moments.
  Excluding (β) needs W² (cost 2(3 + |Z|)) against x^{p}: budget n ≥ 2|Z| + p + 8, worst case (|Z| = p − 2) n ≥ 3p + 4,
  while (15) leaves n ≤ 3p + 1. This is the budget wall of r92 §2 in its smallest form: separating a from b costs one more
  copy of the exceptional-node polynomial. Extra information that would remove it: a cheap common profile with
  different values at a and b (Rutz §11), or P ∈ Aut(G) (then every profile is symmetric and W_a = W_b = 0 follows).

## 5. Rigidity (Lemma 3.1) with one repeated pair [paper]

Used only in `no_quadratic` (B51e), on G[K] when a, b ∈ K. Uses of distinctness in the proof and what replaces them:
- "some same-degree pair has Δ ≠ 0": fails only when the degrees off the pair are distinct, i.e. G is the antiregular
  graph or its complement (there a, b are twins). For these ℓ = A d is two different quadratics in d on the two halves
  (−d²/2 + (n − ½)d below, −d²/2 + (n − 3/2)d + const above), so Y is not quadratic in X once both halves have three degrees.
- a = −1, three degrees: "singleton" becomes "singleton or {a, b}". Middle class {a, b}: δ₂ ∈ {0, ±2} is possible with
  D₂ the midpoint and δ = ±(1, −2, 1); the paper's "all differences vanish" fails. Outer class {a, b}: same with |δ| ≤ 2.
- two degrees: the exceptional class can be {a, b} instead of one vertex; the others split into three groups by the
  number of neighbours in the pair; the counting "w = 1 or n − 2" has to be redone.
Three open sub-cases; no counter-model found; n ≤ 4 is a trivial counter-model (at most three classes), so a bound is needed.

## 6. Tournaments and H1 twists

- Tournaments: every input is `xv_al`, `gp_al`, `weighted_kelly` (A symmetric). Nothing here is available. No step proves
  too much.
- H1 twists: classes are the τ-orbits, M̄ = 0. `recip_*`, `p_ge1` are 0 = 0 or have a false hypothesis (`hv`). The analogue
  of `fold_zero_false` for ρ pairs needs the pairs separated at cost ρ and fails on budget (r92); for one pair the only
  "twist" is the swap, which is an isomorphism. With one orbit of size two and P ∈ Aut(G) the class BR1 contains the
  twin graphs (for example antiregular graphs); there `fold_zero_false` is consistent with K ≅ G.

## 7. First blocker and odds (first sitting; the pole-form item and the odds are revised in §8)

**First step that really fails:** (3) in rows a, b, and with it every statement about unfolded rows (`p_ge`, `lem42`):
the swap model. Replaced and compiled: folded (3), `p_ge1`, `fold_zero_false`. **First exact blocker not passed:**
`RowSys2Card 5` (Lemma 4.2 on the quotient; only c = 3 on paper), followed by item 2 (normalisation with crossed cards)
and the pole form at k (cases β, δ). Sections 6–10 were not rerun.

Odds (estimates of this session, not results): `RowSys2Card c` for some c ≥ 4 closable in Lean at the size of N42a–f
(about 3000 lines): 50%; item 2 in the hypomorphic (non-aligned) setting: 70%; pole form at k without a new idea: 30%;
`rigidity1`: 50%; BR1 for n ≥ 14 by this rerun alone: about 10%. Better sub-targets:
(i) **exactly one of a, b in S** (`Pair1 G H a b → b ∉ chg G H → False`): then M has no entry at b, the fold is M itself,
no antisymmetric defect exists, all nodes on S are distinct, and Sections 4–7 use only nodes on S except `no_quadratic`;
(15) then gives S = V, a contradiction. Needs a port of the blocks with "injective on S" and `rigidity1` for G[K] when
b ∈ K: about 40%. (ii) neither in S: as (i) plus the three-valued profile A 1_{a,b} in `no_quadratic`: 25%.
(iii) a, b twins in G and in K (all profiles symmetric, quotient with a weight-two node): 25%.

Next formal obligation for a builder: `RowSys2Card 3` from the sketch in §3.3 (unit-step versions of `row_count`,
`row_shape`, `row_sys_ne_a`), then decide c by the cases m̄ = 2p + 3, 2p + 4.

## 8. Second sitting: the pole form at the doubled node

**Verdict: the step passes.** Cases β and δ of §4 are excluded, with no budget wall and no separate separating
profile. The wall of §4 (n ≥ 3p + 4 against n ≤ 3p + 1) came from treating k together with the other exceptional nodes,
which charged the separator of Z (degree up to p − 2) twice. Removing Z̄ ∖ {k} first leaves a cost-3 profile that M
sees only on {a, b}; then W separates a from b by itself exactly when W_a ≠ W_b, and W² costs 6, not 2(3 + |Z|).
Compile: `borg schedule run --label r93-br1 -- sh Recon/Scratch/r93_br1/lc.sh PoleK` (imports `BR1Lib.Base`,
`BR1Lib.Recip1`): exit 0, no error, no warning, no placeholder; axioms `propext, Classical.choice, Quot.sound` for all
seven theorems printed. Local compile only; nothing is checked.

### 8.1 What compiles (`PoleK.lean`, 612 lines) [local]

- `weight_test u (hu : Injective u) (w : ι → ℤ) (hw : w ≠ 0) N (h : ∀ j ≤ N, ∑ i, (w i : ℝ*) * u i ^ j = 0) :
  2 * ((N : ℤ) + 1) ≤ ∑ i, |w i|`. From N1 (`sign_test`): N + 1 alternating integer partial sums. For entries in
  {−2..2} this replaces Newton's identities; it is the tool for every folded row.
- `pair_moment_at hP (hW : CProf G H d W) e (h0 : ∀ i, i ≠ a → i ≠ b → W i * mxp G H e i = 0) (he : d + e + 1 < n) :
  W a * mxp G H e a + W b * mxp G H e b = 0` ((5) against x^{e−1}, collapsed to the pair).
- `anti_symmetric hP e (hoff : ∀ i, i ≠ a → i ≠ b → mxp G H e i = 0) (hg : mxp G H e a ≠ 0) (hU : CProf G H d U)
  (he : d + e + 1 < n) : U a = U b` (first half of the normalisation, §3 item 2).
- `pair_removal hP (hW : CProf G H d W) (hd1 : 1 ≤ d) (hdq : d ≤ q) (hn : 2 * d < n)
  (hn4 : W a = 0 ∨ W b = 0 ∨ W a = W b ∨ 4 * d < n) (hq : ∀ e < q, mxp G H e a = 0 ∧ mxp G H e b = 0)
  (h0 : ∀ i, i ≠ a → i ≠ b → W i = 0 ∨ ∀ e, mxp G H e i = 0) :
  ((W a = 0 ∨ ∀ j, dM G H a j = 0) ∧ (W b = 0 ∨ ∀ j, dM G H b j = 0)) ∨ (W a = W b ∧ ∀ j, dM G H a j + dM G H b j = 0)`.
- `pole_at_pair hP (hW : CProf G H 3 W) (h2a : mxp G H 2 a = 0) (h2b : mxp G H 2 b = 0) (h0 : ∀ i, i ≠ a → i ≠ b →
  W i = 0 ∨ ((∀ l, l ≠ a → l ≠ b → dM G H i l = 0) ∧ dM G H i a + dM G H i b = 0))` : same conclusion (d = q = 3, n ≥ 14).
- `pole51_at_pair hP (h2 : mxp G H 2 = 0) ρ f0 f1 f2 c (hc : c ≠ 0) (hpole : pole form at every i ≠ a, b whose
  folded row is nonzero)` : the pole form holds at each of a, b with a nonzero row of M, **or**
  `(xs G a - ρ) * (Yv G a - Yv G b) = 0 ∧ ∀ j, dM G H a j + dM G H b j = 0` (k is not a changed node of the quotient).
- `single_removal hP (hia : i ≠ a) (hib : i ≠ b) (hU : CProf G H d U) (hn : 2 * d + 1 < n)
  (h0 : ∀ l, l ≠ i → U l = 0 ∨ ∀ e, mxp G H e l = 0) (hUi : U i ≠ 0) :
  (∀ l, l ≠ a → l ≠ b → dM G H i l = 0) ∧ dM G H i a + dM G H i b = 0` (the preprint's removal at a node of Z̄ ∖ {k},
  on the quotient: the folded row of i has an entry in {−2..2} at k, handled by `weight_fold`).

Proof of `pair_removal`, with α_e = (M xᵉ)_a, β_e = (M xᵉ)_b: W and W·W give W_a α_e + W_b β_e = 0 (e ≤ n − d − 2) and
W_a² α_e + W_b² β_e = 0 (e ≤ n − 2d − 2).
(A) W_a ≠ W_b, both nonzero: α_e = β_e = 0 for e ≤ n − 2d − 2; a sign row on n − 2 distinct nodes with n − 2d − 1
vanishing power sums is zero once n > 4d. This kills **β** (c_a = c_b, W_b = −W_a) and the generic part of **δ**.
(B) W_a = 0 ≠ W_b: row b has n − d − 1 vanishing power sums, so it is zero.
(C) W_a = W_b ≠ 0: the folded row c̄ = c_a + c_b has n − d − 1 vanishing power sums, so c̄ = 0 or Σ|c̄_j| ≥ 2(n − d − 1).
Pointwise |c̄_j| + |δ_j| ≤ 2 for δ = c_a − c_b, so Σ|δ_j| ≤ 2d − 2; δ has q vanishing power sums, so δ = 0 or
Σ|δ_j| ≥ 2q ≥ 2d. Hence δ = 0, c̄ = 2c_a, and c_a is a sign row with n − d − 1 vanishing power sums: zero.
This is the rest of **δ** (ratio −1). For d = 3 the whole step needs only n ≥ 13 and M x² = 0 in rows a and b.

### 8.2 Hypotheses actually used, and the chain on the quotient

Asked to assume: `RowSys2Card 5`, the normalisation, the pole form off k. Used by the compiled step: only
**M x² = 0 in rows a, b** (normalisation at order 2) and the vanishing of W off k. `RowSys2Card` enters earlier:
1. [paper] H̄, Q_W on the m̄ nodes of S̄, deg Q_W ≤ r̄ + d₀ with r̄ = m̄ + p − n = p − ē − 1 (ē = n − 1 − m̄); the value at k
   is ξ P̄′(ξ)(W_a v_a + W_b v_b), not multiplicative in W.
2. [paper] Rational form off Z̄ ∪ {k}: **delete the node k** and apply N5b (`rational_form`, in Base) verbatim to the
   m̄ − 1 remaining nodes; its hypothesis 2r̄ + 5 ≤ m̄ − 1 is m̄ ≥ 2p + 4 − 2ē. So `RowSys2Card 4` suffices here
   (the node lost is paid by r̄ = r − 1). Output: Y·C(x) = B(x) where H̄ ≠ 0, deg C ≤ 1, deg B ≤ 3.
3. [local tool + paper assembly] Z̄ ∖ {k}: `single_removal` with U = g_i(x)(C(x)Y − B(x)), g_i vanishing on the other
   nodes of Z̄ and at ξ; cost ≤ p − ē + 1, and 2d + 1 < n holds for m̄ ≥ 2p + 3.
4. [local] k: `pole_at_pair` with W = C(x)Y − B(x).
5. [local tool + paper assembly] `binary_const` at k: `pair_removal` with `hn4` by the binary alternative
   (W_a − c, W_b − c ∈ {0, ε}), so only 2d < n and d ≤ p are needed; off k by the degree count on m̄ − 1 nodes.
6. [open, unchanged] `no_quadratic` (needs `rigidity1`, §5; when k ∉ S̄ also the three-valued profile A(e_a + e_b)).
   `no_cubic` survives on the quotient [paper]: (2m̄ + 2p + 4)/3 < m̄.
So the pole form at k is no longer an obstacle of its own; it is exactly as open as `no_quadratic`.

### 8.3 The four lines of the brief

1. **Cheap separating profile.** None is needed. None exists in general either [paper]: for d = A_a − A_b off the pair,
   (A xᵉ)_a − (A xᵉ)_b = Σ d_j x_jᵉ, and d is a sign vector whose moments 0, 1 vanish; no identity forces a separation
   at any e below (n − 2)/2. Agreement of all cheap profiles does **not** give a stronger equitability: it says only
   that d has many vanishing moments, like a row of M. The exact dichotomy [paper]: all tree profiles of G of every
   cost agree at a, b ⟺ a, b lie in one cell of the coarsest equitable partition ⟺ (cells are {a, b} and singletons)
   a, b are twins ⟺ P ∈ Aut(G). Otherwise the first separating A xᵉ has e ≤ (n − 2)/2 (`weight_test`), in general
   above every budget. What the identities force is `anti_symmetric` and case (C) above, nothing more.
2. **P ∈ Aut(G).** Then every G-profile, hence every common profile, is symmetric; in `pair_removal` only (C) occurs and
   the hypothesis `hn4` is free. Nothing else follows: the profile side was never the problem. What stays is the matrix
   side: c_a ≠ c_b in general (a, b are twins in K iff c_a = c_b), M̄ has entries ±2 in row and column k, and `rigidity1`
   meets the twin sub-case of §5. K and PKP are then both aligned hypomorphs (G − a ≅ G − b), so item 2 of §3 is free.
3. **The numerical gap.** Not needed: the step at k costs n ≥ 13. |Z̄| ≤ r̄ − 1 = p − ē − 2 is unchanged and harmless.
   (15) on the quotient [paper, rough, unverified: assumes Lemma 7.1 with one double root]: m̄ ≤ 3q − 3ē − 2 (from
   J ≤ deg L̄ ≤ q − ē − 2) and m̄ ≥ 2p + 2s − 2 (an end row may have ±2 at k), so 2(p − q) + (2s + 1 − q) + 3ē ≤ 1:
   ē = 0, p = q ∈ {2s, 2s + 1}, n ∈ {3p − 2, 3p − 1}. The paper's slack 2 becomes 1; if no end row has ±2 at k the
   two bounds contradict each other outright. `p_ge1` does not enter (15). Worth a sitting of its own.
4. **Model.** No model of β or δ survives `pair_removal`. The only alternative left is γ: W_a = W_b ≠ 0, c_a = −c_b ≠ 0
   (k ∉ S̄). It is consistent with everything compiled (the swap model of §4 restricted to k), it needs no pole form
   for the fold, and it cannot occur once ē = 0 is known (item 3, unverified).

### 8.4 Normalisation (item 2 of §3), remark

`anti_symmetric` is the first half. The second half (replace K by PKP) is a relabelling of K: `tree_total`,
`hom_weighted`, `recip_cleared` compare labelling-invariant totals, and x, the degrees and M″ 1_C = P M 1_C are
P-invariant, so every consequence used transfers [paper]. In Base the aligned clause of `Pair` is used in exactly
`pair_xs`, `pair_wc`, `card_degrees`, `almost_regular_K5`, `hom_weighted`, `recip_real`, `dM_row`; a weak pair with
these as fields, closed under `H.comap (Equiv.swap a b)`, is the obligation. Revised estimate 80%.

### 8.5 Revised odds (estimates, not results)

Pole-form step at k: done locally given its hypotheses (was 30%). Remaining risks: `RowSys2Card 4` (c = 3 on paper;
50%), normalisation (80%), `rigidity1` / `no_quadratic` (50%), Sections 6–7 with one double root (60%), Sections 8–10
not reread (50%). BR1 for n ≥ 14 by this rerun: about 15–20% (was 10%). Sub-target (i) of §7: about 45%.

**Next formal obligations, in order:** (1) quotient `exists_H` with the node k deleted, then N5b verbatim, then assemble
steps 3–5 from `single_removal`, `pair_removal` (all tools compiled); (2) the weak-pair transfer of §8.4;
(3) `RowSys2Card 4`; (4) `rigidity1`.

## 9. Third and fourth sittings: Section 5 on the quotient (`lean/Recon/Scratch/r93_br1_pole/`)

Tags as before: [local] compiles in Scratch with axioms `propext, Classical.choice, Quot.sound` and no placeholder;
[stmt] a Prop that elaborates; [paper] argument only; nothing here is checked or gated.
**Result (fourth sitting): the pole form for one repeated pair with a nonzero fold row at the doubled node compiles
with no other hypothesis [local]. The case of a zero fold row (T1, T3) is not treated here (sibling `r93_br1_zero`).**
Compile from `lean/`: `borg schedule run --label r93-pole -- sh Recon/Scratch/r93_br1_pole/lc.sh <File> [olean]`,
order `Fold0p Sys Inst Q Pole Cubic Bin Bridge NQ Switch` (each with `olean`), then `Final`, `Final3`. Last full
ordered run: twelve files, exit 0, 0 errors, no `sorryAx`; warnings are deprecations or unused binders.
Prerequisite oleans, built once with `lc.sh ext <dir> <File>` from read-only sources: `PoleK`, `P4` (`r93_br1`),
`Use` (`r93_br1_rig`); `lc.sh` also reads `BR1Lib`, `RigLib`, `CardLib` from the sibling `olib` folders.
`Sys.lean` is generated by `gen_sys.py`. `Fold0p.lean` is a generated copy of `r93_br1/Fold0.lean` with namespace
`Recon.BR1.F0`: the original declares `Recon.BR1.aE_symm`, which clashes with `RigLib.Two0` once `Use` is imported.

### 9.1 Targets (`Final3.lean`, `Final.lean`)

```lean
theorem pole_one_pair3 (hP : Pair1 G H a b) (hn : 20 ≤ n)
    (hzero : ¬ ∀ j, dM G H a j + dM G H b j = 0) :
    ∃ H' p, (H' = H ∨ H' = swapG H a b) ∧ NPair G H' a b p ∧ PoleForm G H' a b        -- [local]
theorem hzero_swap (hP : Pair1 G H a b) :
    (∀ j, dM G (swapG H a b) a j + dM G (swapG H a b) b j = 0) ↔ (∀ j, dM G H a j + dM G H b j = 0)  -- [local]
```
`pole_one_pair3_at` [local]: the same with the first alternative of `PoleForm` at the pair (the second needs a
zero fold row). `pole_one_pair2` (`Final.lean`, third sitting, [local]): conditional form with `hcard`, `hquad`.
`swapG H a b = H.comap (Equiv.swap a b)` (P K P). `T0 a b M`: vertices i ∉ {a, b} with a visible fold row.
`NPair G H' a b p`: `OnePair`, `xs G = xs H'`, the tree identity `TT G H'`, `dM a b = 0`, `3 ≤ p`, no defect below p,
nonzero fold of the defect at p. `PoleForm`: ∃ ρ f0 f1 f2 c, c ≠ 0, the pole form with `xs ≠ ρ` at every i ∈ T0, and
at the pair either the pole form at each of a, b with a nonzero row, or `(ξ − ρ)(Y_a − Y_b) = 0` with a zero fold row.
The statement about Y is about G only; the fold and `T0` are the same for K and P K P (`fold_choice`, `T0_choice`).
The choice of H′ is not free: the conclusion is for the normalised one of K, P K P, and after a switch for the other.
The ending (`br1_end`) reads quotient data; its `WRow` hypotheses are Section 6 and are not produced here.

### 9.2 What compiles [local]

| File | Content |
|---|---|
| `Sys.lean` | `Sys G a b M CP` (weak pair as a `def`); `pairS_moment`, `antiS`, `pairS_removal`, `singleS_removal`, `pairS_one`, `cp_sep`, `cp_uG`, `swap_step` |
| `Inst.lean` | `sys_of_pair`, `xs_swapG`, `prof_swap`, `mx_swap`, `sys_swap`, `fold_swap`, `anti_budget`, `normalise` |
| `Q.lean` | `NPair`, `T0`, `gen_mom`, `fold_mom`, `exists_Hq` (node k deleted; pairs of profiles agreeing off {a, b}; gives `n ≤ |T0| + p`), `rat_formQ`, `remove_excQ` |
| `Pole.lean` | `pair_stateQ`, `pole_rawQ` (NPair, 13 ≤ n, 2p + 3 ≤ |T0|, ¬QuadOn, ¬CubicOn ⟹ PoleForm), `exists_NPair`, `card_p3` |
| `Cubic.lean`, `Bin.lean` | `no_cubicQ` (relation on T0 only); `binary_constQ` (2(r + d) < |T0|), `ternary_constQ` (3(r + d) < |T0|) |
| **`Bridge.lean`** | `foldM`, **`fold_rowsys2`**, `rowsys_of_rowsys2`, `fold_choice`, `T0_choice`, **`card_bridge`** |
| **`NQ.lean`** | `uvec`, `cprof_unitQ`, `cprof_colQ`, **`binary_constK`**, **`nq_main`** |
| **`Switch.lean`** | `swapG_swapG`, `weak_swap`, **`NPair.swap`**, **`switch`** |
| **`Final3.lean`** | `hzero_swap`, **`pole_one_pair3`**, `pole_one_pair3_at` |

Change to a third-sitting file: the third clause of `IsHq` (`Q.lean`) now reads "for every c with
`wv a + wv b = c * (mx p a + mx p b)`, `Q(ξ) = H(ξ) c`" (before: c = W a for common W). `Pole`, `Cubic`, `Bin`,
`Final` recompile unchanged apart from the import `Fold0p`.

### 9.3 Fourth sitting, the four steps

**(1) Bridge.** `fold_rowsys2 (hP : Pair1 G H a b) (p) (3 ≤ p) (no defect below p off the pair) (folded defect zero
below p) (hzero) : RowSys2 u (foldM a b (dM G H)) p k` on `ι = {i // i ∈ insert a (T0 a b (dM G H))}`, `u i = xs G i`,
`k = a`. Reciprocal identity from `recip_off` (rows in T0) and `recip_merged` (row k); power sums by `sum_nodes`; no
zero row from visibility and `hzero`. It is stated for the aligned H because `recip_off`, `recip_merged` need
`Pair G H`; `card_bridge` transfers to H′ ∈ {H, swapG H} through the invariance of the fold:
```lean
theorem card_bridge (hP : Pair1 G H a b) (H') (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (hzero : ¬ ∀ j, dM G H' a j + dM G H' b j = 0) :
    (4 ≤ p → 2 * p + 3 ≤ (T0 a b (dM G H')).card) ∧
    (((∀ j, dM G H' a j = 0) ∨ (∀ j, dM G H' b j = 0)) → 2 * p + 4 ≤ (T0 a b (dM G H')).card)
```
First part: `rowsys2_card3` and `rowsys2_ne3_p4` (`CardLib`, sibling, [local]). Second part: with a zero row at a or
b the fold entries on line k are signs, the fold is an ordinary `RowSys`, and `row_sys_card` gives 2p + 5 ≤ |T0| + 1
(no restriction on p). p = 3 in the first part is `card_p3`.

**(2) `no_quadratic`, T2 and T4 together.**
```lean
theorem nq_main (hN : NPair G H a b p) (hn : 20 ≤ n) (hzero : ¬ ∀ j, dM G H a j + dM G H b j = 0)
    (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card)
    (hcardz : ((∀ j, dM G H a j = 0) ∨ (∀ j, dM G H b j = 0)) → 2 * p + 4 ≤ (T0 a b (dM G H)).card)
    (hq : QuadOn G H a b) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ i ∉ T0 a b (dM G H) ∧ dM G H a i ≠ 0 ∧
      ∃ d, d + (T0 a b (dM G H)).card + 1 ≤ n ∧ CProf G H d (uvec i)
```
The conclusion is a *switch event* (an antisymmetric invisible column whose unit vector is a cheap common profile);
it is not `False`. Proof: assume no event and port upstream `no_quadratic` with `chg G H` as the changed set.
- F1: a common W of cost d ≥ 1 (d + |chg| ≤ n + 2) vanishing on T0 vanishes at each of a, b with a nonzero row:
  `pairS_one` when a row is zero (T2), `pair_stateQ` when both are nonzero (its second alternative contradicts
  `hzero`). Its `hn4` holds for D′ because D′ a, D′ b ∈ {−η, 1 − η, 0}.
- noAS: without an event the support of such a W avoids `chg`: a changed invisible i ∉ {a, b} has M a i ≠ 0, both
  rows a, b nonzero, so W a = W b = 0 and `cprof_unitQ` on supp W gives the event, with budget from
  |supp W| + |R| + |T0| + 2 ≤ n. So `Good R` can ask R ∩ chg = ∅, columns of R are common (`cprof_colQ`).
- Binary test: both rows nonzero, `binary_constQ` (|chg| ≥ |T0| + 2, so 2(r̄ + d) ≤ 2p + 2 < |T0|); one row zero,
  `binary_constK`, which uses the doubled node as a node (the weight of W at the pair is W b or W a times the folded
  defect; new `IsHq` clause) and needs 2(r̄ + d) ≤ 2p + 4 < |T0| + 1, which is `hcardz`.
- Residual graph B0 = G[Rᶜ]: x(B0) = x(G)/λ by `walk_unique`; `rigidity1_use` with |Rᶜ| ≥ 12 (|T0| ≥ 2p + 3,
  n ≤ |T0| + p, n ≥ 20) and the pair (a, b) when both are outside R. Injectivity of x on R uses `hzero` (a or b is
  changed, so R does not contain both).

**(3) Switch.**
```lean
theorem switch (hN : NPair G H a b p) (hcard : 2 * p + 3 ≤ (T0 a b (dM G H)).card) {i : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hiT : i ∉ T0 a b (dM G H)) (hai : dM G H a i ≠ 0) {d : ℕ}
    (hd : d + (T0 a b (dM G H)).card + 1 ≤ n) (hU : CProf G H d (uvec i)) :
    NPair G (swapG H a b) a b p ∧
      ((∀ j, dM G (swapG H a b) a j = 0) ∨ (∀ j, dM G (swapG H a b) b j = 0))
```
The column pair (A e_i, A′ e_i) is a profile pair of cost d + 1 agreeing off the pair; `exists_Hq` gives η ∈ {0, 1}
on the non-exceptional nodes, the factor x − ξ makes the pair common and `remove_excQ` extends η to T0; `gen_mom`
against A xᵉ, read at the pair, gives for all e in budget (M xᵉ)_b + D_e = 0 or (M xᵉ)_a − D_e = 0 (one alternative
for all e, fixed by the sign of M a i and η), D_e = (A xᵉ)_a − (A xᵉ)_b. Hence D_e = 0 below p (`NPair.swap`) and a
row of P K P at a or b has all moments zero, so it is zero (`sign_row_zero`). No lower bound on n beyond NPair.

**(4) Assembly.** `exists_NPair` gives H′; `card_bridge` and `card_p3` give the bounds; if `QuadOn`, `nq_main` gives
an event, `switch` gives H″ = swapG H′ (one of H, swapG H by `swapG_swapG`) normalised at the same p with a zero row
at a or b; in H″ an event is impossible (M″ a i ≠ 0 with i invisible forces both rows nonzero), so `nq_main` for H″
gives ¬QuadOn; `no_cubicQ` and `pole_rawQ` finish for H″, or for H′ when ¬QuadOn held at once.

### 9.4 What is still a hypothesis, first blocker

- `hzero` (fold row of the doubled node not zero) is the only hypothesis beyond `Pair1` and 20 ≤ n. It is the same
  statement for K and P K P (`hzero_swap`).
- Dependencies that are local compiles of siblings, not checked: `rowsys2_card3`, `rowsys2_ne3_p4`, `row_sys_card`,
  `rigidity1_use`, and `Full_slim` through `BR1Lib.Base`.
- **First blocker, unchanged from the third sitting: the zero fold row (T1, T3).** Every cheap common profile
  vanishing on T0 is then symmetric at the pair, the column A(e_a + e_b) is three-valued on T0, and
  `ternary_constQ` needs 3(r̄ + d) < |T0| against the available 2p + 5 ≤ |T0|. Fully quantified missing lemma
  (open, possibly false): NPair G H a b p, 20 ≤ n, ∀ j, M a j + M b j = 0, 2p + 5 ≤ |T0|, `CProf G H d (e_a + e_b)`
  with 2(r̄ + d + 1) < |T0| ⟹ ∃ η, ∀ i ∈ T0, A_ia + A_ib = η. Alternative: exclude the type (`r93_br1_zero`).
- Not done after the pole form: Section 6 on the quotient (the `WRow` inputs of `br1_end`), which has to accept the
  pole form for the H′ delivered here and the pole form at a, b as in `pole_one_pair3_at`.

### 9.5 Odds (estimates, not results)

Pole form under `hzero`: a local compile; residual risk in sibling dependencies and a fresh recompile (about 95%).
Zero fold row: about 35% by the three-valued column, unknown by exclusion. Section 6 and the ending on the quotient,
given the pole form: about 55%. BR1 for n ≥ 20 by this route: about 18–22%.

## 10. Fifth sitting: `no_quadratic` with a zero fold row, type T3 (`lean/Recon/Scratch/r93_br1_t3/`)

Tags as in §9; nothing here is checked or gated. **Result: `nq_zero_T3` compiles with no extra hypothesis [local];
so does the T1 system it leads to, and `card_zero`. What is left of the zero fold row is one subtype of T1.**
Compile from `lean/`: `borg schedule run --label r93-t3 -- sh Recon/Scratch/r93_br1_t3/lc.sh <File> [olean]`, order
`Gen Clo Main T3 Sw2` (each with `olean`), then `Zero3`. Last full ordered run: six files (1750 lines), exit 0,
0 errors, no `sorryAx`, standard axioms. `lc.sh` reads `BR1Lib`, `RigLib`, `CardLib`, `PoleLib`, `ZeroLib` (read
only; from `ZeroLib.Col`: `t3_col`, `t1_col`, `dvec`, `mx_fold_p`). No file outside the folder was changed.

```lean
theorem nq_zero_T3 (hN : NPair G H a b p) (hn : 20 ≤ n) (hzero : ∀ j, dM G H a j + dM G H b j = 0)
    (ha : ∃ j, dM G H a j ≠ 0) (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card) : ¬ QuadOn G H a b
theorem nq_T1x (hN : NPair G H a b p) (hn : 20 ≤ n) (ha0 : ∀ j, dM G H a j = 0) (hb0 : ∀ j, dM G H b j = 0)
    (hcard5 : 2 * p + 5 ≤ (T0 a b (dM G H)).card) (hD : ∀ e < p, uG G e a = uG G e b) : ¬ QuadOn G H a b
theorem card_zero (hP : Pair1 G H a b) (H') (hH' : H' = H ∨ H' = swapG H a b) (hN : NPair G H' a b p)
    (hzero : ∀ j, dM G H' a j + dM G H' b j = 0) : 2 * p + 5 ≤ (T0 a b (dM G H')).card
theorem pole_zero_cases (hP : Pair1 G H a b) (hn : 20 ≤ n) (hzero : ∀ j, dM G H a j + dM G H b j = 0) :
    ∃ H' p, (H' = H ∨ H' = swapG H a b) ∧ NPair G H' a b p ∧
      (PoleForm G H' a b ∨ ((∀ j, dM G H' a j = 0) ∧ (∀ j, dM G H' b j = 0) ∧ ∃ e < p, uG G e a ≠ uG G e b))
```
All [local], with `pole_T3`, `pole_T1x` (`Zero3.lean`). **Files.** `Gen.lean`: `remove_excQ2` (budget
`2 (rQ + d) ≤ n`), `binary_constR` (fold defect zero: ξ is a root of H and of the interpolant, one factor X − ξ is
divided out, budget `2 (rQ + d0) < |T0| + 2`), `unit1/2/3` (the pair costs one separator factor; `unit3` gives
e_a + e_b), `cp_col`, `pairS_zero_at`. `Clo.lean`: `ext_state`. `Main.lean`: `closure_false`. `T3.lean`: `nq_T3`,
`nq_T1x`. `Sw2.lean`: `switch2`, generated from `r93_br1_pole/Switch.lean` (three edits, below).

**The closure (`closure_false`), one proof for both types.** State (R, s): R is the removed set and may contain a, b;
s says that a and b have separate unit profiles. In the state `SymSt` (a, b ∈ R, not separated) the doubled node is
represented by e_a + e_b and its column is A(e_a + e_b). Costs count the pair once: κ(R, s) = 1 + ν(R) + s, ν(R) =
|R| − 1 if a, b ∈ R. `ext_state`: a common profile of cost κ + 1 vanishing on T0 and on R (except possibly at b in
`SymSt`) gives a state of larger measure 2|R| + s; five cases (separation of the pair; the doubled node enters;
one of a, b enters, the other inside or outside R; neither). The context `Ctx` has a blocked set E ⊇ T0 and a mode:
- symmetric mode (T3): every such profile is symmetric at the pair (`pair_stateQ` when a, b ∉ R, cost ≤ p;
  `pairS_zero_at` when W a = 0, cost ≤ p + 1) and vanishes on E; E = changed vertices off the pair;
- free mode (T1): E = T0, rows a, b zero, Y_a = Y_b. The pair can be separated once, by a column with A_ai ≠ A_bi;
  this costs one unit (s = 1) and is the reason for `binary_constR` and `remove_excQ2`: the worst column has cost
  n − |T0| + 2, so rQ + d0 ≤ p + 3 and 2p + 4 < |T0| is needed. With 2p + 3 the argument does not close.
The column of the doubled node is constant on T0 by hypothesis (`hcolP`): `t3_col` in T3, `t1_col` with q = p in
T1 (count: rQ + d0 + ι ≤ p + (n − |T0|) ≤ 2p from `n ≤ |T0| + p`), and for twins the binary test on u/2.
End: G[Rᶜ] with `rigidity1_use` (pair (a, b) when both are outside R), 12 ≤ |Rᶜ| from 2p + 5 ≤ |T0|, n ≤ |T0| + p.
**T3 (`nq_T3`, `nq_zero_T3`).** Without a switch event the closure gives `False`. An event (invisible i ∉ {a, b},
M a i ≠ 0, unit of cost d with d + |T0| ≤ n; the bound of §9 with `+ 1` can fail by one when R ∪ supp W is all of
the unchanged set) goes to `switch2`: P K P is normalised at p with both rows zero and `uG G e a = uG G e b` below
p, and `nq_T1x` applies to it (T0 and `QuadOn` are the same for K and P K P, `T0_swap`).
`switch2` = `switch` with `hd : d + |T0| ≤ n`, `hcard5`, `remove_excQ2`, and `hD` added to the conclusion.
**`card_zero`.** With a zero fold row the matrix on T0 alone is a `RowSys` (node k dropped: its line in the fold is
zero; `recip_off`, `sum_nodes`), so `row_sys_card` gives 2p + 5 ≤ |T0|, for every p ≥ 3 and for K and P K P.

**Residual (first blocker), exact.** `pole_zero_cases`: for `Pair1`, 20 ≤ n, fold row zero, the pole form holds for
the normalised H′, unless H′ is of type T1 and `uG G e a ≠ uG G e b` for some e < p. Then A xᵉ is a common profile of
cost e separating a from b, and P K P has an antisymmetric first defect below p. Two places of the closure fail
there: Y_a = Y_b (needs e ≥ 3; for e = 2 the first profile D may have D_a ≠ D_b, both nonzero), and `t1_col`, whose
count needs 2q with q the first such e. This is case (e) of `br1_zero.md` §4 together with (d); not worked on here.
Missing lemma: NPair G H a b p, 20 ≤ n, rows a, b zero, 2p + 5 ≤ |T0|, ∃ e < p, uG G e a ≠ uG G e b ⟹ ¬ QuadOn G H a b.

**Dependencies not checked:** `t3_col`, `t1_col` (`r93_br1_zero`), `rigidity1_use`, `row_sys_card`, `Full_slim`.
Tournaments, twists: as §6 of `br1_zero.md`. `NPair` may be empty; no joint consistency test was made.
**Odds (estimates, not results).** T3 and T1 with symmetry below p: about 95% to survive a fresh recompile.
Residual T1 subtype: about 40% (the separator of cost < p was not used). BR1 for n ≥ 20 by this route, given
the join of §9 with the ending: about 35–40%.
