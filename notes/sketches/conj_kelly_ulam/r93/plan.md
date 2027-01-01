# Round 93, part A: block plan for Rutz's theorem (n ≥ 14) in Lean

Status: [sketch + local compile]. Nothing here is checked. The preprint (zenodo 25721868) is UNVERIFIED; the two referee
notes (`r92/refA.md`, `r92/refB.md`) are paper reviews, not results. A local compile is not a verdict; only the gate judges.

## 0. Files and commands

| File | Content | State |
|---|---|---|
| `lean/Recon/Scratch/r93_rutz/Defs.lean` (548 lines) | shared definitions, transfer kit, walk expansion | compiles, no placeholder, axioms `propext, Classical.choice, Quot.sound` |
| `lean/Recon/Scratch/r93_rutz/Skeleton.lean` (about 1200 lines) | 112 block statements closed by the placeholder tactic, 25 real proofs | compiles; `rutz` depends on `sorryAx` only through the 112 statements |

```
cd lean && lake env lean Recon/Scratch/r93_rutz/Defs.lean          # no output, 6 s
cd lean && lake env lean Recon/Scratch/r93_rutz/Skeleton.lean      # 112 placeholder warnings, no error, 5 s
# private oleans, so that block files can import both (the Lake globs do not cover Scratch):
cd lean && mkdir -p .lake/build/lib/lean/Recon/Scratch/r93_rutz
borg schedule run --label r93-arch -- lake env lean -o .lake/build/lib/lean/Recon/Scratch/r93_rutz/Defs.olean Recon/Scratch/r93_rutz/Defs.lean
borg schedule run --label r93-arch -- lake env lean -o .lake/build/lib/lean/Recon/Scratch/r93_rutz/Skeleton.olean Recon/Scratch/r93_rutz/Skeleton.lean
```

Target (real proof in `Skeleton.lean`, last declaration `Recon.R93.rutz`):
`Recon.ClassReconstructible (fun n G => 14 ≤ n ∧ ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) → (∀ k x, w (k+1) x =
∑ y, Set.indicator (G.neighborSet x) (w k) y) → ∀ a b, (∀ k, w k a = w k b) → a = b)`.
It is derived by compiled proofs from: `pair_of_hyp` (real) → `main` (real) ← `pole51` (real) ← `lam18`, `narrow15`,
`sec9` (real), `sec10`. The root step is not proposed yet; it needs fidelity reviews and human approval.

Real proofs already in the skeleton (no work): `row_sys_card, rigidity, pair_of_hyp, pair_xs, pair_inj, prof_pairing`
(equation (5) from `tree_total`), `cprof_one/mulx/mul/lin/mono, lem41, pole51, row_bounds, lem62, rho_ne_zero, q_le,
q_ge_five, p_s_ge, R0_degree, sec9_three, sec9, main, wc_succ_indicator, rutz`.

### Rules for a builder
- One file `lean/Recon/Scratch/r93_rutz/Blocks/<Id>.lean`, `import Mathlib`, `import Recon.Scratch.r93_rutz.Skeleton`,
  `namespace Recon.R93.Built`, and the block's statement copied verbatim under the same name (so `Recon.R93.Built.<name>`).
- Open the same namespaces as the skeleton (`open Classical Polynomial` inside the namespace), so that the
  decidability arguments in the copied statement are the same terms as in the skeleton.
- Use only: Mathlib, `Defs.lean`, the real proofs listed above, and the skeleton statements named in the block's
  "deps" column. Lean cannot enforce this, since the whole skeleton is imported; a cyclic use is a defect.
- Do not change a statement. If it is false or unusable, stop and report the exact counter-reading.
- Gate style from the start: no placeholder tactic, no `omit`/`include`, no notation, no structure, no double quotes.
  The gate also rejects the bare words `class`, `partial`, `instance`, `prefix`, `export`, `attribute` even in comments.
- Final integration: the gate wants one file with helpers inside `namespace Recon.Checked.L_<target>` and imports from
  Mathlib, Basic, Statements and Checked only. So blocks are concatenated in dependency order (Defs, node lemmas, kits,
  L31, graph layer, Sections 4 to 10, glue), or large closed blocks become children of a reduction. Names in `Defs.lean`
  and in the skeleton do not clash with `Recon.Checked.L_kelly_weighted_counts` (that file is never opened).

## 1. Setting (tested on code)

**Hyperreals, t = ω.** `Hyperreal` is a linearly ordered field in Mathlib with `ArchimedeanClass.stdPart`
(finite: `0 ≤ mk x`; infinitesimal: `0 < mk x`). Compiled in `Defs.lean`:
- `seqHom : (ℕ → ℝ) →+* Hyperreal` with `seqHom_congr`, `seqHom_lt` (an identity or inequality for all real t = k > N
  transfers to ω), `exists_seq_rep`, `seqHom_eq_iff`, `seqHom_lt_iff` (for hand-made transfer in the other direction).
- `xs G v := seqHom (fun k => xv k G v)`, `xs_isWalkVec`, `xs_pos`, and **`xs_weighted_kelly`**: the checked weighted
  Kelly lemma at ω (12 lines).
- Over any ordered field: `IsWalkVec`, `walk_unique`, `walk_expand`; at ω: `Xv G v = ω² x_v − ω`, `Xv_expand`
  (`0 ≤ X − Σ_{j<N} wc_{j+1} ε^j ≤ 2 n^{N+1} ε^N`) and **`stdPart_Xv : stdPart (Xv G v) = G.degree v`**.

Why not ℝ(t) or Laurent series as the ambient field: Mathlib has no order on `RatFunc` or `LaurentSeries` and no
standard part there; the transfer of the checked real-t lemma would have to be rebuilt.

Three things the brief's proposal did not foresee, and how the plan handles them:
1. **ℝ\* has no integer orders.** `√ε` exists, so "R → a, hence R − a = O(ε)" is false for a general hyperreal. The
   preprint uses this for rational functions (Section 9.1 "R − u = O(ε)", Lemma 10.2 "D_h = O(ε)", the expansions in
   9.2). Fix: the scalars of Proposition 5.1 live in `ratSub = Subfield.closure (range ofReal ∪ {ω})` (`PoleData`
   carries the membership; block B51r gets it from uniqueness and Cramer), and `ratSub_order`, `ratSub_step` give
   integer orders and expansions to any order.
2. **Lemma 3.1 is not a statement about one value of t.** Its proof uses x at α(t), iterates the relation at ψ(ε) and
   differentiates in t. The hypothesis at ω alone does not give the relation at α(ω). The statement at ω is still
   true (the relation is a polynomial identity in the x_i, and it transfers to formal series by `Asym`), so L31 is
   bridged to formal power series in ε (`Xf`, `Yf`, `FRel`, `PowerSeries.subst`) and done there. Brief item 2 is not
   enough as written.
3. **Real closedness.** Rolle, interlacing and Descartes are used in the test after (3), (9), Lemmas 6.1, 7.1, 8.1,
   10.1, (13). Mathlib has none of this over a general ordered field. Every such fact is a node lemma about
   `Hyperreal` nodes whose conclusion is an inequality between naturals or `False`; the builder shows the real
   version with Mathlib analysis and transfers by hand (`exists_seq_rep`: represent the finitely many nodes as
   sequences; the hypotheses hold at almost every index; discrete data are constant on a set of the ultrafilter).
   Lemmas 8.1, 8.2 are statements about real numbers only.

## 2. Interfaces every builder should know

- `Pair G H`: `14 ≤ n`, cards matched by the identity, distinct walk sequences of `G` (`wc`), no isomorphism.
  Every glue block has the form `Pair G H → [PoleData G H ρ → [IsLam G H ρ Lam →]] …`.
- `dM G H : ℤ` entries of `M = A − A'`; `chg` = S; `dS` = degrees on S (D = its card); e = `n − (chg G H).card`;
  `mxp a` = `M x^a`; `pIdx`; `Yv` = `A x²`; `kerM g` (integer kernel vector); `ind P` (indicator); `nb G C i`.
- **Profiles.** `Prof G H d u u'`: the pair `(u, u')` is built from `(1, 1)` by: multiply by `x` (cost +1), product
  (costs add), `u ↦ A (x u)` on G and `A' (x u')` on H (cost +1), linear combination with a common hyperreal
  coefficient, cost weakening. `CProf d W := Prof d W W`. The only graph input after Section 2 is
  `tree_total : Prof d u u' → d + 2 ≤ n → Σ x_i u_i = Σ x_i u'_i`; `prof_pairing` is (5). Pairs, not only common
  profiles, are needed: the stars of Lemma 4.1 have `Y ≠ Y'`.
- `PoleData G H ρ`; `mrp ρ a` = `M (x − ρ)^{-a}`; `sIdx`; `qIdx`; `Jn` = J; `vsel` (the vector v of 6.2 up to a
  nonzero scalar); `Ext` (pole outside the nodes of S); `Rr ρ` = R; `IsLam` = (18) in the form used later:
  `Λ ≠ 0`, `deg Λ + J + 1 ≤ q`, and `Σ_i g_i (X_i − R)^J Λ(X_i)/Π'(X_i) = 0` for every integer `g` in the kernel.
- Residues: `resid N D a μ` = coefficient of `(z − a)^{μ−1}` of `N/D` at `a`; `stP` = coefficientwise standard part;
  `lvlDen A m a = Π_{b ≠ a} (z − b)^{m b}`; `clSum`. `tcl G k i0` = vertices sharing the first k coefficients of X
  with `i0` (`k = 0`: all vertices, levels = degrees), `lvls`, `lmul`, `Ltr`, `numP`.
- `Asym z f`: z has the expansion f in ε. Use it for every "coefficient of ε^k" step: show `Asym` of both sides, then
  `asym_zero`. Standard parts of finite sums replace limits.

## 3. Blocks

Risk: L low, M medium, H high, VH very high. Lines are estimates of Lean lines. "deps" lists skeleton statements
(real proofs and `Defs.lean` are always available). **Build first: L31c/d/f/h, CRL (+B820), K1+K2.**

### 3.1 Node lemmas (no graphs; nodes in `Hyperreal` unless a field `F` is named)

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| N1 | `sign_test` | p.5, test after (3) | – | 350 | M/H |
| N1c | `sign_test_classes` | (4) | N1 | 120 | L |
| N13 | `laurent_test_classes` | (13) | – | 450 | H |
| N6 | `interp_moments` (any field) | (6) | – | 200 | M |
| N12 | `recip_div` (any field) | (12) | – | 200 | M |
| NI | `newton_coeff` (char 0) | Newton, used in 4.2, 5.1, (8) | – | 250 | M |
| N5b | `rational_form` (any field) | Prop 5.1 "Rational form" | – | 350 | M |
| N42a | `row_count` | L4.2 "basic lower bound" | N1, NI | 350 | M/H |
| N42b | `row_shape` | L4.2 "possible sign patterns" | N1, NI, N42a | 500 | H |
| N42c | `row_exterior` | L4.2 external-support argument | N42b | 250 | M |
| N42d | `row_sys_ne_a` | L4.2, m = 2p+3 | N1, N42a, N42b | 250 | M |
| N42e | `row_sys_ne_b` | L4.2, m = 2p+4 and "last comparison" | N1, N42a–c | 600 | H |
| N42f | `row_sys_ge` | L4.2, m ≥ 2p+3 | N42a | 80 | L |
| N8 | `row_bound` | (8), (9), exterior form | NI | 450 | H |
| N61 | `extreme_row` | Lemma 6.1, (10) | NI, N8 | 400 | M/H |
| N71 | `end_row` | Lemma 7.1 | NI, N8 | 450 | H |
| N101 | `pole_class_row` | Lemma 10.1 | NI | 400 | H |
| SP | `stP_mul, stP_add, stP_C_X, stP_eval` | – | – | 150 | L |
| RA | `resid_lin, resid_shift, resid_const_den, resid_cancel` | – | – | 150 | L |
| R80 | `resid_const` | (20), "impossible at the lowest level" | RA | 150 | M |
| R81 | `resid_lemma81` | Lemma 8.1 | RA | 400 | H |
| R82 | `resid_lemma82` | Lemma 8.2 | RA | 350 | M/H |
| R2 | `resid_two` | L4.1 and 8.3, binomial expansion | RA | 120 | L |
| **CRL** | `cluster_residue` | Section 8 intro; L4.1 "B_f tend to the residues" | SP | 500 | **H** |

Hints.
- **N1.** Order the nodes; `c_i` = running sum. Abel: `Σ w_i g(u_i) = −Σ_gaps c_i (g(u_{i+1}) − g(u_i))` for every
  polynomial g of degree ≤ a. With fewer than a changes take `g' = ± Π (z − r)` with one root r at a node between
  consecutive nonzero gaps of opposite sign (a shared endpoint is allowed). Every nonzero gap term is then positive.
  Positivity of `g(v) − g(u)` for `g'` of constant sign on `(u, v)`: either transfer from ℝ (interval integral), or
  over any ordered field write each factor as `(z − u) + (u − r)` or `(v − z) + (r − v)` with nonnegative constants
  and use `∫_u^v (z−u)^α (v−z)^β > 0` (induction by parts as a polynomial identity). The zero-th moment makes the
  last running sum 0. Statement returns the alternating nodes, so linear combinations of rows can reuse it.
- **N1c.** The running sum at the top node of each class (in the order given by `hd`) is a sum of whole classes, so 0.
  The a + 1 alternating nodes avoid the D top nodes. Used with `ι` = the subtype of S, and again after dropping a class.
- **N13.** `g ∈ span{y^k : −K ≤ k ≤ N}`, so `g'` ranges over N + K powers (exponent −1 is missing). A nonzero real
  combination of b + 1 distinct real powers has at most b positive zeros with multiplicity (divide by the smallest
  power, Rolle, induction). With b < N + K changes pick the combination vanishing at the b separating nodes
  (b equations, b + 1 unknowns); its zeros are then simple and it has no other positive zero; orient and sum as in N1.
  Prove over ℝ with `Real.rpow`/`zpow` and Mathlib's Rolle, then transfer (conclusion is an inequality in ℕ).
- **N6.** `L = Σ_i C (w_i) Π_{k ≠ i} (X − C (u_k))`. Coefficient of `z^{b−1−j}` of L is a combination of the moments
  of order ≤ j: expand `Σ w_i/(z − u_i) = Σ_k (Σ w_i u_i^k) z^{−k−1}`; in Lean: induction on the number of moments,
  or `Polynomial.divX`-style recursion `Π(z − u_k) = (z − u_i) Π_{k≠i}`. `Lagrange.interpolate` gives the values.
- **N12.** `Σ_i w_i Π_{k≠i}(z − u_k) ≡ −Π_k(z − u_k) Σ_{j=1}^{J} (z−ρ)^{j−1} Σ_i w_i (u_i−ρ)^{−j}` modulo `(z−ρ)^J`
  (finite geometric identity `1/(z−u) = −Σ_{j≤J} (z−ρ)^{j−1}/(u−ρ)^j + (z−ρ)^J/((u−ρ)^J (z−u))`, cleared of
  denominators). Injectivity of u is not needed.
- **NI.** `Multiset.prod_X_sub_C_coeff` and `MvPolynomial.mul_esymm_eq_sum` / `psum_eq_mul_esymm_sub_sum`. `a = 0`
  gives equal numbers l of both signs. If `k > l` the two polynomials are equal.
- **N5b.** As refA; `Q_0 = H` because there are more than r nodes; `C Q_j = B Q_{j−1}` at every node (W4: also where
  `H = 0`), identically for `j ≤ b = ⌊(m−r−k−1)/2⌋ ≥ 2`; `C^b ∣ H`; `bk ≤ r`; `k ≥ 2` impossible since
  `k(r+3−k) > 2r` for `2 ≤ k ≤ r`. `B = 0`: take `C = 1`. Use `Polynomial` gcd (`EuclideanDomain`) for the reduced form.
- **N42a.** Discard zeros, cut the row into blocks at each return of the running sum to 0; steps have size 1, so a
  block has constant sign before its end and even length ≥ 2; N1 gives ≥ p blocks. If `l = p`, `L = P₊ − P₋` is a
  nonzero constant (NI), `P₋'(u_i) = 0` by the reciprocal identity, so each sign has nodes on both sides of `u_i`.
  Hypotheses are about the support of the row, which is weaker than "end position" and is what N42b–e need.
- **N42b.** refA W1: alternation of block signs is forced only in the case of one block of length four. `c < 0`,
  `L` linear, root `λ = u_i − 1/c` strictly between `u_i` and the least node of the sign that lies above. Flip rule:
  L changes sign between support nodes j, j+1 (1-based) iff j is even and the signs differ. `tauA`, `tauB` are 0-based.
- **N42c.** Same support and both rows `± tauA` or its reverse (`τ(2l+1−j) = (−1)^l τ(j)`), so the same `L` up to
  sign and the same λ. Opposite sides: λ is below and above the support. Same side:
  `z ↦ z − (Σ_{+} 1/(z−u_j))^{-1}` is injective there (difference of two values, Cauchy–Schwarz; no derivative needed).
- **N42d/e.** refA; the two scripts there enumerate exactly these cases for small p, the general p argument is the
  paper's. N42e needs `m ≥ 10` and `p − 1 ≥ 2`, both from `p ≥ 3` in `RowSys`.
- **N8.** `s ≤ l`: `P₊ − λP₋ ≠ 0` has degree ≤ l and is divisible by `(z−ρ)^s` (product of `1 − z/(u_j − ρ)` and
  Newton on reciprocal power sums: apply NI to the nodes `(u_j − ρ)^{-1}`). `λ = 1`: `l ≥ p + s`. `λ ≠ 1`:
  `P₋^{(k)}(ρ) = 0` for `l−p+1 ≤ k ≤ s−1`; two consecutive orders contradict simple roots of derivatives of a
  real-rooted polynomial with simple roots (Mathlib over ℝ: `Polynomial.card_roots_le_derivative`, Rolle; then
  transfer). Exterior: one such k is impossible (roots of a derivative lie strictly inside the hull).
- **N61.** refB. Translate so that ρ = 0, reflect so that nodes are positive. `(C_s/Q)'(z) = z^{s−1}/Q(z) ·
  Σ_a b_a [w^{s−1}]Q_a / (z − b_a)`; `[w^{s−1}]Q_a` has sign `(−1)^{l−s}` (elementary symmetric function of positive
  numbers). Pure algebra over an ordered field once (10) is an identity; no transfer needed.
- **N71.** Derivative fact needs interlacing: transfer. `s ≥ 2` is used as `k = s − 1 ≥ 1`. The sign group `Q` is the
  one with no node on the short side.
- **N101.** As refB: `P − Q = (λ−1) C`, `C` the Taylor polynomial of `Q` at `ρ` of degree `s − 1`; standard part of
  `C(u_{i0})` is `−(b−a)^s [(z−a)^{s−1}] (z−a)^u (z−b)^{l−u−1} ≠ 0` for `u ≤ s−1`; `C'/C = Q'/Q` at the own node is
  finite on the left and infinite on the right. Use SP for standard parts of polynomials.
- **R80.** At the least level every factor `(b − a − w)^{−m}` has positive Taylor coefficients.
- **R81, R82.** refB; real analysis only. R82 allows `u ∈ A` (`resid` does not cancel, which changes nothing).
- **CRL.** The sum is the divided difference of `g = Fn/(Q Π_{j∉T}(z − Z_j))` at the nodes of the cluster T. Define
  divided differences on a list of distinct nodes by the recursion, show the symmetric formula
  `Σ_i g(Z_i)/Π_{j≠i}(Z_i − Z_j)`, the Leibniz rule `(fg)[z_0..z_k] = Σ_r f[z_0..z_r] g[z_r..z_k]`, and for a
  polynomial `N[z_0..z_k] = Σ_d N_d h_{d−k}(z_0..z_k)` (complete homogeneous). For `1/D` use
  `0 = (D · 1/D)[z_0..z_k]`: finite by induction, and the standard parts satisfy the recursion of the Taylor
  coefficients of `1/D_0` at a. No complex analysis and no transfer. Mathlib has no divided differences.

### 3.2 Kits: rational scalars, one graph, asymptotic expansions

| Id | Lean name | deps | lines | risk |
|---|---|---|---|---|
| RS | `xs_mem_ratSub, ratSub_order, ratSub_step` | – | 300 | M |
| W | `xs_eq_of_wc, wc_eq_of_xs, xs_lt_of_degree_lt, equitable_walks` | – | 250 | L/M |
| AS | `asym_X, asym_C, asym_eps, asym_add, asym_mul, asym_zero, asym_st` | – | 250 | M |

- RS1: the matrix `ωI − A` over `ratSub` has trivial kernel (`walk_unique` after mapping), so the system has a
  solution in `ratSub`, which maps to `xs` by `walk_unique`. RS2: the set `{f(ω)/g(ω)}` with real polynomials is a
  subfield containing the generators (`Subfield.closure_induction`); `f(ω) = lead · ω^deg · (1 + infinitesimal)`.
- W1: the span of the walk columns over `Hyperreal` is A-invariant and contains 1; `ωI − A` is injective on it
  (`walk_unique`), hence surjective, so `xs` lies in it. (Remainder bounds alone do not give it: `ℝ*` has nonzero
  elements below every power of ε.) W2: first differing order in `Xv_expand`.

### 3.3 Lemma 3.1 (rigidity) — riskiest family

`rigidity` (at ω, real proof) ← L31a, L31b, L31e, L31f, L31h. Statement: `G` on any `Fintype`, `3 ≤ card`,
`xs G` injective, real `B` with `ω x = 1 + B x`; then `B x²` is not `α x² + β x + γ` for hyperreal α, β, γ. Used with
`B = (A + A')/2` (B41b) and with `G.induce K` and its own adjacency matrix (B51e).

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| L31a | `rigid_walks` | "walk columns for B and A agree" | AS | 120 | L |
| L31b | `rigid_bridge` | – (setting) | AS, L31a, W | 250 | M |
| L31c | `frel_ne_eps` | "We first show α ≠ t" | – | 350 | H |
| L31d | `frel_subst` | equation (7) | L31c | 400 | H |
| L31e | `rigid_one` | – | W | 40 | L |
| L31f | `rigid_three` | "At least three degrees" | L31c, L31d | 1200 | **VH** |
| L31g | `rigid_compl` | "w = 1 by complementation" | – | 400 | H |
| L31h | `rigid_two` | "Two degrees" | L31d, L31g | 1200 | **VH** |

- Formal setting: ε is `PowerSeries.X`; `Xf G i = Σ_j wc_{j+1}(i) ε^j`; `Yf = 2X − d + ε² B X²`;
  `FRel`: `Y_i = A2 X_i² + A1 X_i + A0` with Laurent coefficients (`A2 = ε² α`). Orders are `HahnSeries.order`.
- L31b: `ω² (B x²)_i` has the expansion `Yf` (uses `B 1 = d` and `ε B X = X − d`). Solve for `A0, A1, A2` at three
  vertices (Vandermonde over the Laurent field; `Xf` is injective by W1); for a fourth vertex the `4 × 4` determinant
  of `[1, X, X², Y]` vanishes in `ℝ*`, hence formally (`asym_mul`, `asym_add`, `asym_zero`).
- L31c: derivative in t is `−ε² d/dε` (`PowerSeries.derivative`); `(B − t) x' = x`; `z' = −(1 + γ z)/β`; a same-degree
  pair over a different-degree pair has a ratio of positive order that would be constant. Needs a repeated degree
  (pigeonhole: degrees 0 and `card − 1` do not both occur) and two degrees (else regular).
- L31d: substitute ψ in the formal walk identity `(1 − ε B)(1 + ε X) = 1`; `1 − ψ B` is injective on Laurent vectors
  (order argument); the scalar `(t − α)γ + β` is nonzero by L31c.
- **L31f and L31h exceed 600 lines and must be cut once more by their builder after a first pass.** Suggested cuts.
  L31f: (i) `F_ε(z) = z + ε L(z) + O(ε²)`, `ℓ = L(d)`, quadratic coefficient `a ≠ 0`, `a = ±1`; (ii) `a = 1`;
  (iii) `a = −1`: `R = 2W + bV − V'V` vanishes at the degrees, exactly three degrees, `r k = R'(D_0)`;
  (iv) the combinatorial end (`δ_j`), which is a statement about a graph with three degrees and ℓ constant on them.
  L31h: (i) slopes, `ε² α → 1/(u − w)`, `w` is a singleton; (ii) the "two groups" secant lemma; (iii) `w = 1` or
  `n − 2`, reduction to `w = 1` by L31g; (iv) parity and the `j = 2` secant argument.
  Substituting ψ into coefficients is only needed after they are known to be power series.
- L31g: `ε_s = −ε/(1 + ε)`; `y = −x/(1 + 1ᵀx)`; the walk columns of the complement span the same space.

### 3.4 Graph layer (Section 2)

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| KB | `pair_wc, pair_ker_wc, pair_mxp_low, pair_chg, class_two` | 2.1 | W | 250 | L |
| K4 | `deg_balance` | (2) | KB | 200 | M |
| K5 | `two_degrees` | L4.1 first paragraph | KB, W | 200 | M |
| **K1** | `hom_weighted` | remark after Lemma 2.2 | – | 350 | **M/H** |
| **K2** | `tree_total` | 2.2 | K1 | 400 | **M/H** |
| K3 | `recip` | (3), second half | KB | 250 | M |
| BP | `pIdx_spec, pIdx_bounds, pow_form, p_ge, M_Xc` | after (3), (4) | KB, K4, N1c, AS | 450 | M |

- KB: checked `walks_al` is about `ww (adjMatrix ℤ)`; relate it to `wc` by induction. `pair_chg`: `M ≠ 0` since
  `M = 0` gives `G = H`; symmetry `dM_symm`. `class_two`: `M 1_P = Σ_{j ∈ P} M e_j`, columns outside S vanish.
- K4: the multisets `{d_j − A_ij : j ≠ i}` and `{d_j − A'_ij : j ≠ i}` agree (degree sequence of the two isomorphic
  cards, degrees agree by `pair_wc 1`); descending induction on the degree value.
- K5: if D ≤ 1 then all vertices but at most one have one degree. All equal: regular, `equitable_walks` with a
  constant function contradicts distinct walks. Otherwise the isomorphism of the cards at the exceptional vertex r
  preserves "degree u − 1 in the card" = "neighbour of r", so it extends by `r ↦ r` to `G ≃g H`. The preprint's
  "both alternatives contradict nonisomorphism" is this.
- **K1.** Group `φ : W → Fin n` by its type `τ(φ) = (a b ↦ (φ a = φ b, Adj (φ a) (φ b)))`, a function into `Bool × Bool`.
  "φ is a homomorphism" depends only on τ. For a realisable τ the maps of type τ correspond to the induced embeddings
  of the quotient pattern (vertices: classes of the kernel; exponent of a class: sum of its exponents, still ≥ 1 and
  with the same total < n), so the sum over the fibre is an induced weighted count; use `xs_weighted_kelly`
  (`Pair` gives `Hypomorphic` with the identity) or checked `exp_al` at real t and transfer.
- **K2.** Eliminate `Prof` with the predicate "u and u' are the same finite combination of rooted counts": index type
  `ι`, patterns `(W_k, F_k, N_k ⊆ W_k, e_k ≥ 1, root exponent e0_k)`, coefficients `c_k`, with
  `rhom(i) = x_i^{e0} Σ_{φ : W → Fin n hom, φ(N) ⊆ nbrs(i)} Π x_{φ a}^{e_a}` and `Σ e + e0 ≤ d`. The root is not a
  vertex of W, so a product is the disjoint union (`Equiv.sumArrowEquivProdArrow`), `A (x ·)` is `Option W` with
  `none` joined to N and exponent `e0 + 1`, and the total `Σ_i x_i rhom(i)` is a count on `Option W` with all
  exponents ≥ 1 and total ≤ d + 1 < n: K1.
- K3: checked `gp_al` with `F = K₂` (`Fin 2`, `d = n − 3`) is an identity of real polynomials in c for every real
  t = k > n; transfer coefficientwise to ω; evaluate at `c = −1/x_i`: only the terms containing i survive;
  `x_i x_j/(x_i − x_j) = x_i²/(x_i − x_j) − x_i` and `M 1 = 0`. Needs `pair_inj`. For `i ∉ S` the row is 0.
- BP: `pow_form` from `prof_pairing` with the profiles `x^{a−1}`, `x^{b−1}`; zero powers from `M 1 = 0`. `pIdx`
  exists by Vandermonde on S. `p_ge` is N1c on the subtype of S with `w = M x^p` and `d` = degree (W3 for the
  order). `M_Xc`: `M X^a = 0` for `a < p`, then `Asym` and `asym_zero`; `Xc` is the Cauchy coefficient.

### 3.5 Sections 4 and 5

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| B41a | `lem41_lin` | L4.1 to "two simple roots" | KB, BP, K4, K5, N6, CRL, SP, RA, R2 | 350 | M/H |
| B41b | `lem41_false` | L4.1, stars | B41a, K2, N6, L31 | 450 | M/H |
| B42 | `lem42` | L4.2 | BP, K3, N42 (`row_sys_card`) | 150 | L |
| B51a | `exists_H, cprof_Ypow` | Prop 5.1, first two paragraphs | BP, N6 | 300 | M |
| B51b | `rat_form` | "Rational form" | B51a, N5b, B42 | 120 | L |
| B51c | `remove_exc` | "Removing exceptional nodes" | B51a, NI, B42 | 350 | M/H |
| B51d | `binary_const` | same, binary profiles | B51a, B51c, B42 | 150 | M |
| B51e | `no_quadratic` | "Excluding a quadratic" | B51d, L31, KB | 550 | H |
| B51f | `no_cubic` | "Excluding a cubic" | BP, B42 | 300 | M |
| B51g | `pole_raw` | conclusion | B51a–f | 250 | M |
| B51r | `pole_rat` | "F ∈ Q(t)[z], c, ρ ∈ Q(t)" | RS, B42, KB | 250 | M |

- B41a: `p = 2` and `p_ge` give `e + D ≤ 2`; K5 gives `e = 0, D = 2`; both degrees occur twice (`class_two`).
  N6 with `n − 2` moments of `v = M x²` in the X coordinates gives `L` of degree ≤ 1. `Σ_{d_i = u} v_i = 0` (K4) reads
  `α B_z + β B_1 = 0`; CRL with `Q = 1` and `resid_two` give `st B_1 ≠ 0` and `st (B_z/B_1) = u + (a−1)/(a+b−2)(w−u)`,
  strictly between the degrees. An elementary sign argument only places λ between the extreme nodes of the two
  clusters; the strict separation really needs CRL.
- B41b: pairs `(x^a (A x²)^j, x^a (A' x²)^j)` are `Prof` of cost `a + 2j`; `tree_total` gives
  `Σ_i x_i^{a+1} (Y_i^j − Y'_i^j) = 0` for `a + 2j + 2 ≤ n`. N6 gives Q, R, T of degrees ≤ 4, 6, 8;
  `T H² = 2QRH − Q³` at n ≥ 13 nodes, degree ≤ 12; `H ∣ Q` (H has the two distinct roots `−ω` and λ, neither a node);
  then `(A + A') x²` is quadratic in x: L31 with `B = (A + A')/2`.
- B42: `RowSys` on the subtype of S (`pair_chg`, `pIdx_spec`, K3, `lem41`).
- B51a: `H = z L`, `L` from N6 for `v = M x^p` on S (`n − p` moments, so `deg L ≤ r − 1`, `r = rIdx`); `Q_W` from
  N6 with weights `x_i W_i v_i` and `prof_pairing (x^a W, x^{p−1})`. `cprof_Ypow` needs `lem41` (`A x² = A' x²`).
- B51c: refA "Z"; cost after separation `max (p, r + 1) ≤ p + 1`; NI on column i with `k = n − p − 2 > l`.
- B51e: R ⊆ complement of S, maximal with "unit vectors on R are common profiles of cost ≤ 1 + |R|" and containing
  the support of `Y − F(x)` off S; `A e_i` is binary, common (`M e_i = 0`) of cost ≤ 2 + |R| ≤ e + 2, so constant
  `η_i` on S by B51d; maximality closes R. `K = Rᶜ`, `λ = 1 + Σ_R η_i x_i ≠ 0` (standard part 1),
  `x|_K/λ = xs (G.induce K)` by `walk_unique`, and `rigidity` applies.
- B51g: `W = C(x) Y − B(x)` has cost ≤ 3; B51c gives `Y = B/C` on S; `C` constant is excluded by B51e, B51f;
  divide `B` by the linear `C`; `c ≠ 0` by B51e.
- B51r: `(ρ, b_0..b_3)` solves `b(x_i) + ρ Y_i = x_i Y_i` on S. On any five nodes the `5 × 5` matrix
  `[1, x, x², x³, Y]` is invertible (else a cubic K with `K(z)(z − ρ) = 1` at five points), entries in `ratSub`
  (RS1), so Cramer puts the solution in `ratSub`; `f_k`, `c` are polynomial in it.

### 3.6 Sections 6 and 7

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| B6a | `pole_profile, sIdx_spec, row_data, vsel_spec` | start of 6, 6.2 | KB, BP | 350 | M |
| B61 | `lem61` | Lemma 6.1 | B6a, K3, N61 | 150 | L/M |
| B611 | `moments11` | (11) | B6a | 250 | M |
| B612 | `lam12, m_upper` | (12) | B611, B6a, N6, N12 | 300 | M |
| B62a | `ext_cases` | L6.2 to (14) | B611, B612, N13, B61, K5, B42 | 350 | M/H |
| B62b | `ext_zero_false` | "Recovering degree profiles" | B62a, B6a, B611, N13, N61, K4, B42 | 600 | H |
| B71 | `lem71` | Lemma 7.1 | B6a, K3, N71 | 120 | L |
| B715 | `narrow15` | (15) | B71, B612, K4, K5, W, B6a | 350 | M |
| B716 | `spread16` | (16) | B715 | 250 | M |
| B717 | `Yv_expand, pole17, R_spec, row_data_X` | (17) and the list after it | B6a, B715, K3, RS | 450 | M |
| B718 | `lam18` | (18) | B612, B715, B6a | 250 | M |

- B6a: `U = c⁻¹ (Y − f0 − f1 x − f2 x²)` by `cprof_*`. `s` exists: `U` is injective and nonzero on S, so
  `U, …, U^m` span the functions on S. `vsel` is `M (xW)` up to the factor ρ (when `q < p`, `ρ ≠ 0`: `xU^s =
  U^{s−1} + ρ U^s` on S; `s = 1` uses `M 1 = 0`); orthogonality to `kerM` by `dM_symm`.
- B611: budgets as refB: `(a−1) + (q−1) + 2 < n`, `2j + (q−1) + 2 < n`. Three cases of W: `x^{p−1}`, `U^s`, `U^{s+1}`.
- B612: `z L = Σ_i x_i v_i Π_{k≠i}(z − x_k)` because `Σ v_i = 0`; then N12. `m_upper`: `(z−ρ)^J ∣ L` for `ρ ≠ 0`.
- B62a: `y_i = ±(x_i − ρ) > 0` on S, `K = J − δ ≥ 0`; for the class function in N13 use `±degree`. (14) and the
  enumeration as refB; D = 1 with e ≤ 1 is K5.
- B62b: refB, including the two tight floors and "1_C is only an indicator on S".
- B715: all of (15) except the order interval is stated in ℕ without subtraction: `chg = univ`, `2p + 2s ≤ n`,
  `n ≤ 3q + 1`, degree window, `2 ≤ D`, `D + 2p + 2s ≤ n + 2`. `3q ≤ n + 1` follows with `q_le`.
- B717: `X_j − R = ω² (x_j − ρ)`; R is finite because `lem62` puts ρ between two nodes of S.

### 3.7 Sections 8 to 10

| Id | Lean name | Preprint | deps | lines | risk |
|---|---|---|---|---|---|
| **B820** | `split_test` | test (20) | CRL, SP, B715 | 400 | **H** |
| B83a | `R0_three` | Prop 8.3, D ≥ 3 | B820, R81, SP, K4, B717, B715 | 150 | M |
| B83b | `first_split_ker` | 8.3 "first split", 1st paragraph | BP, B717, B716, K4, AS | 400 | H |
| B83c | `first_split_shape` | 8.3 "first split", 2nd paragraph | B83b, B820, R80, R2, RA, KB, W | 450 | H |
| B83d | `R0_two_next` | 8.3 "next walk count" | B83b, B820, R80, B716, BP, W | 450 | H |
| B90 | `sec9_open` | Section 9, opening | B820, RA, R80, R81, K4, B715 | 350 | M/H |
| B9t | `no_split9` | Section 9, last sentence of opening | B820, R80, R82, B90, B717, RS | 250 | M |
| B91 | `sec9_two` | 9.1 | CRL, SP, B9t, B90, B716, BP, B717, RS, W | 500 | H |
| B92a | `sec9_one_split` | 9.2 first paragraph | B717, B90, RS, AS | 350 | H |
| B92b | `sec9_mid` | 9.2, case v0 = u | B717, B9t, B90, RS, AS, K4 | 400 | H |
| B92c | `sec9_outer` | 9.2 "outer degree", (21) | B717, B9t, B716, BP, K4, AS | 600 | H |
| B92d | `sec9_third` | 9.2 "third walk count" | B9t, B716, BP, K4, W | 350 | M/H |
| B101 | `lem101` | Lemma 10.1 | N101, B71, B717, K4, B715 | 300 | M/H |
| B102 | `lem102` | Lemma 10.2 | B71, B716, B717, RS, K4, B715 | 550 | H |
| B103 | `sec10` | conclusion | B101, B102, B820, R80, RA, B716, KB, W | 400 | H |

- B820: `S = univ` (B715). For `i` in the class, `Z_i = (X_i − L_ε)/ε^k` is finite with standard part `wc (k+1) i`
  (`Xv_expand`). For `j` outside, `ε^k/(L_ε − X_j)` is infinitesimal (first order where j leaves the class is < k):
  this is why the class must be a full truncation class; the preprint leaves it implicit. Take
  `Q = Π_{j∉C} (1 + ε^k w/(L_ε − X_j))` (`stP Q = 1`), `Fn = κ · numP`, pull the nonzero scalars out of the vanishing
  level sum (`IsLam` with the level indicator), apply CRL.
- B83a, B90: `k = 0`, so levels are degrees and `numP = (X − R)^J Λ`. `n ≥ 3q` gives `Jn = q − 1` and Λ constant.
  B90: `b > J`: cancel (`resid_cancel`, `resid_shift`) and R80; `b ≤ J`: R81 on the other levels, `K = J − b`;
  D = 4 is excluded here.
- B83b–d: each "M annihilates the coefficient" step is: one hyperreal vector identity `M w = 0`, divide by the
  right power of ε, take standard parts of the finite sum (refB "M annihilates claims"). Level indicators come from
  the restricted moments of order 0, 1, 2 and Lagrange interpolation on at most three levels (B716 bounds the levels).
  The case `|μ| → ∞` is a case split on `0 ≤ mk μ`; no rationality is needed there.
- B91: uses CRL itself (the level sums on W are not zero one by one); `R − u = O(ε)` is `ratSub_step` on `R_spec`.
- B92a–c: `P_ε(z) = (z − R)(α z² + β z + γ) + τ` with the scalars of `pole17` in `ratSub`; finiteness of its
  coefficients from the `4 × 4` system with nonsingular standard part; expansions by `ratSub_step`. refB: the terms
  with `g'` at the other two degrees vanish because ℓ is constant there (hypothesis `hoth`).
- B101: the extreme node at the end of the degree other than `st R`; `l = p + s − 1` exactly (`lem71` and
  `2l ≤ n − 1`); `hbal` is K4 on the row. B102: `D_h = O(ε)` needs `R ∈ ratSub` (`ratSub_step`).
- B103: normalise Λ by its larger coefficient instead of "an integral power of ε"; then `split_test` at `k = 1`
  (class of b) and at `k = 0`, `resid_shift`, `resid_cancel`, R80.

## 4. Riskiest blocks, to be built first

1. **L31c/d/f/h** (rigidity in formal series). Deepest argument, no reuse from Mathlib beyond `PowerSeries.subst`,
   and L31f, L31h still need one more cut. If the formal route stalls, the fallback is `RatFunc ℝ` with its Laurent
   embedding; the statements L31a–L31h do not change.
2. **CRL, then B820.** Six consumers (B41a, B83a–d, B90, B9t, B91, B103). Divided differences have to be built.
3. **K1 + K2.** They validate the `Prof` interface that Sections 4 to 6 consume. If K2 fails as stated, every glue
   block that uses `prof_pairing` has to be restated.
Next in line: N42e (long case analysis), N8/N71/N13 (real closedness by transfer).

## 5. Where the preprint is thinner than the referee notes say

- **Integer orders are used silently.** 9.1 "R − u = O(ε)", Lemma 10.2 "D_h = O(ε)", the expansions
  `P_ε − z(z − R) = ε N_1 + …` and (21) hold because the scalars are rational functions of ε. refB lists
  "scalars are in Q(ε), so limits exist in P¹" but not that the order of vanishing is used. Formal cost: B51r, RS.
- **Lemma 3.1 needs the relation as an identity in t** (at α(t), at ψ(ψ(ε)), and differentiated). Correct on paper;
  it forces the formal-series bridge and is the reason brief item 2 does not work.
- **Test (20)** needs the class to be a full truncation class, so that outside factors converge; implicit in the text.
- **Lemma 4.1**: "the root of L is strictly between the two clusters" is a limit statement about coalescing nodes
  (CRL); and the D = 1 case needs the explicit extension of a card isomorphism (K5).
- **The remark after Lemma 2.2** (homomorphism counts) carries all of 2.2 and of Lemma 4.1's stars; the stars are not
  common profiles, so (5) as stated does not cover them (refA W3 is close to this).
No step was found to be false.
