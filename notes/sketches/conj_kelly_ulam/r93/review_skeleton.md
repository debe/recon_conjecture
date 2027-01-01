# Round 93: red-team review of Skeleton.lean (112 placeholder statements)

Status: [paper review + scripts]. Not acceptance, nothing here is checked. TRUE means: I re-derived the argument for the statement as
written in Lean and found no failing inference; numerical tests are only an attempt to refute.
Skeleton recompiled: 112 placeholder warnings, no error. Scripts (gitignored): `lean/Recon/Scratch/r93_rutz/review/`
(`linear.py`, `rows.py`, `rows2.py`, `rigid.py`, `deps.py`, `probe.lean`).

**No statement is FALSE, none is SUSPECT as a statement. The defects are in the plan's "deps" column and its rule
"real proofs are always available" (Section 3).**

## 1. Blocks without a graph hypothesis

| Block | Verdict | Check, edge cases |
|---|---|---|
| N1 | TRUE | Abel summation; `a = 0` gives one nonzero sum; 1500 random exact draws (those with a nonzero kernel) |
| N1c, N13 | TRUE | For fixed nodes and classes the block says a constraint matrix has trivial kernel; exact rank for all class compositions, m <= 7, every split K + N = a. Empty index type excluded by `w != 0` |
| N6 | TRUE | `L = sum w_i prod (X - u_k)`; includes empty type and k > card; exact tests n <= 6 |
| N12 | TRUE | no injectivity needed, tested with a repeated node; J = 0 fine |
| NI | TRUE | degree <= l - k written without subtraction; k > l and repeated nodes fine; tested on Prouhet-Tarry-Escott data |
| N5b | TRUE | budget: deg(C Q_j), deg(B Q_{j-1}) <= r + 2j + k < m; k >= 2 impossible; B = 0 is covered by C = 1 (coprime); r = 0 fine; H = 0 nodes excluded correctly. Argument only |
| N42a | TRUE | 1064 critical points with l = p, all have >= 2 support nodes on both sides |
| N42b | TRUE | numerically solved rows: 114 (none below), 150 (one below), all tauA / tauB. 0-based indices are right |
| N42c | TRUE | argument (common root; injectivity by Cauchy-Schwarz, l >= 4) |
| N42d, N42e | TRUE | all symmetric omission patterns of the four end rows, p = 3..10, both orders: no survivor |
| N42f | TRUE | `Nonempty` is present and needed |
| N8 | TRUE | `1 <= p` gives equal counts, s = 1 fine, exterior form fine; 439 tight rows, none exterior |
| N61 | TRUE | 459 critical points at l = p+s-1 on the pole's side, none extreme |
| N71 | TRUE | 925 critical points at l = p+s-2, all have >= 2 nodes on both sides; `u i0 != rho` is needed and present |
| N101 | TRUE | C(b) limit nonzero for u <= s-1 since s <= l. 1522 critical points near b with u < s, none extreme. No extreme row occurred for u >= s either |
| SP1-4 | TRUE | `stdPart` of an infinite element is harmless in SP3 |
| RA1-3, R-cancel | TRUE | `1 <= mu` in RA2 is needed (`resid` at mu = 0 equals mu = 1); D(a) = 0 fine, inverse is 0 |
| R80, R81, R82 | TRUE | exact: gcd of the residue polynomials in u, 1120 cases (K <= B-2) and 640 (K >= B, r <= 3); u in A included |
| R2 | TRUE | exact, a, b <= 5; a = b = 1 reads 0/0 = 0, which gives the right root l1 |
| CRL | TRUE | divided-difference argument; exact rational nodes at eps = 1e-9 |
| RS1-3, W1-W4, AS1-7 | TRUE | argument; RS2 excludes 0; AS6 uses order N+1; W1 needs the span argument in the plan, as stated there |
| L31a, b, e | TRUE | argument; `2X - d + eps^2 B X^2` re-derived for real B with B 1 = d |
| L31c, d | TRUE | argument; psi = 0 is impossible by `hpsi`; the scalar (t - alpha) gamma + beta is nonzero by L31c |
| L31g | TRUE | argument, no order hypothesis needed (empty and one-vertex types included) |
| L31f, L31h | TRUE | every step of the preprint followed for general B. See the test below |

**Test of L31 for general B** (referee A tested only B = A). B = A + N with N W = 0, W the walk matrix. The relation at 10 to 14 values of t
is linear in N, alpha_t, beta_t, gamma_t; solved modulo 2^31 - 1. No solution for the 160 graphs with distinct rows on n <= 7 and for 1284 graphs
on n = 8 with singular W (one graph per walk matrix). Modular, so it is a refutation attempt, not a certificate.

Two failures seen while testing were numerical (a multiple root at the pole, and a cancelling leading coefficient), removed by dividing
both out exactly.

## 2. Glue blocks (Sections 2 to 10)

All TRUE conditional on the earlier blocks: argument checked by hand only. Under the hypothesis `Pair G H` they are vacuous if the theorem
is true, so no instance can test them. Budgets recomputed from the Lean text:

- `tree_total` d + 2 <= n; `prof_pairing` dU + dV + 2 < n; `pow_form` a + b < n with zero powers from M 1 = 0.
- `p_ge` is N1c with a = n-1-p; `IsH` degree r + d0, empty moment range still gives r + d0 >= m-1; `rIdx` does not truncate (p_ge).
- `remove_exc`: max(e+2, 3) + r - 2 <= p + 1; `binary_const`: 2(r + e + 2) = 2p + 4 < m.
- `moments11`: (a-1)+(q-1)+2 < n and 2j+(q-1)+2 < n; `Jn` does not truncate (q <= p <= m-1, m >= 2p+5); `vsel` right in all three cases.
- `lam12` deg L + e + 1 <= q; `m_upper` m + 3e <= 3q + 1; `narrow15` all seven parts, degree window from the two extreme rows.
- `spread16` 2|delta| <= j + 3; `lam18` and `IsLam` use e = 0 and rho != 0; `split_test` holds for every kappa (0 included) and for k = 0.
- `no_split9`: |cell| <= J uses `sec9_open` with i0 itself when deg i0 = st R, constant numerator otherwise.
- `sec9_mid`, `sec9_outer`: hypothesis `hoth` is what kills the g' terms; `lem101` gives s entries of each sign, so 2s.
- `main`: n < 3q gives n + 1 = 3q from 3q <= 2p + 2s + 1 <= n + 1.

## 3. Dependency graph (`deps.py`)

No cycle, neither in the plan as written nor after adding the hidden uses. Two defects of the plan:

**(a) The deps column is incomplete.** As written, `rutz` does not reach K1, K2, B41a, B41b. Missing entries (real proofs in italics):

| Block | add |
|---|---|
| B41b | *rigidity* is listed; nothing else |
| B42 | *lem41* |
| B51a | *prof_pairing, lem41* |
| B51c | KB (`pair_chg`), *prof_pairing* |
| B51e | B51a (`cprof_Ypow`), B42 |
| B51f | B51a (`cprof_Ypow`), KB (`pair_mxp_low`), *prof_pairing* |
| B6a | B51a (`cprof_Ypow`) |
| B611, B612 | BP (`pIdx_spec, pIdx_bounds`), KB, *prof_pairing* |
| B62a, B62b | K4, W (`xs_lt_of_degree_lt`) |
| B71, B715, B716, B717, B718 | *p_s_ge, rho_ne_zero, q_le, lem62, row_bounds*; B71 also KB |
| B83b | B715 |
| B83c | B715, B716, B717 |
| B83d | B715, B717, K4, AS |
| B90 | B717, SP |
| B9t | SP, *R0_degree* |
| B91 | K4, AS, B715, *R0_degree* |
| B92b | KB |
| B92c | KB, RS, B715 |
| B92d | KB, B715 |
| B103 | SP, K4, B717, *R0_degree* |

**(b) "Real proofs are always available" permits cycles.** Real proofs rest on blocks. Forbidden uses:

| Real proof | must not be used in |
|---|---|
| `pair_inj` | W |
| `prof_pairing` | K1, K2 |
| `row_sys_card` | N1, NI, N42a-f |
| `rigidity` | W, AS, L31a-h |
| `lem41` | N1, N1c, N6, SP, RA, R2, CRL, W, AS, L31, KB, K4, K5, K1, K2, BP, B41a, B41b |
| `pole51` | everything up to and including B51r |
| `lem62, rho_ne_zero, q_le, q_ge_five, p_s_ge` | everything up to B42, B51a, B6a, B61, B611, B612, B62a, B62b |
| `R0_degree` | everything up to B820, and B83a-d |
| `sec9_three` | everything up to B820, B83a-d, B90, B9t, B92a-d |
| `sec9` | the same and B91 |
| `main`, `rutz` | every block |

The likely accidents: `p_s_ge` or `rho_ne_zero` inside B62b or B612, and `lem41` inside BP or B41b.
