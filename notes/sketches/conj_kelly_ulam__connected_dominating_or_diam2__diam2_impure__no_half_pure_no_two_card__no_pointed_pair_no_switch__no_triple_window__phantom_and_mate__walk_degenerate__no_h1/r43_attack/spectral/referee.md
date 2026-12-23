# Referee: r43 spectral notebook (sign-twist normal form)

Red-team referee, 2026-12-23. Paper review; **nothing here is checked**. I read the notebook,
`check_sign_twist_one_graph.py` (re-run: it reproduces B, signs as printed), the brief, `open_core.md`,
the leaf's Lean statement (its no_h1 clause) and the checked helpers `cc`, `ww`, `good`,
`hagos_induction` (`Checked/L_…walk_degree_corank_one.lean`, lines 115-119, 186, 231). I did not
re-read He 2006 or Godsil-McKay 1981. The only computation is on the two graphs named in section 5:
`referee_check_obstruction.py` (sympy, exact arithmetic, under 1 s).

## Verdicts

| Item | Verdict | Exact point |
|---|---|---|
| Claim 1 | correct, with one wrong remark | (b) and (c) are already **checked** deck facts. `hagos_induction` gives, for an aligned hypomorph on n >= 3 vertices, `cc A k v = cc B k v` (= (A^k)_vv) and `ww A k v = ww B k v` (= (A^k 1)_v) for all k, plus tr A^k for all k, which gives phi_A = phi_B. The checked `found_matching_twist_normal_form` uses it. So "Only Tutte is missing from the checked library" (line 73) is wrong: Tutte is not needed at all. |
| Claim 2 | correct | The rows of Delta are perpendicular to W and to the degree classes, because aligned degrees agree. The Gram matrix of q_v q_v^T in the trace form is P' o P', so the dimension formula holds. B^k - A^k lies in the U-version, not the U'-version, as stated. |
| Theorem S | **correct** | See section 1. |
| Corollary S1 | correct | Delta_uv = sum_i (s_i(u)s_i(v) - 1)(A P_i)_uv. |
| Corollary S2 | correct | See section 2. |
| Corollary S3 | correct | V+ indicator in W forces D = +-I. "Modulo Tutte" is not needed (Claim 1 row). |
| Proposition S4 | implication correct; the hypomorph does no work in the headline | See section 3. |
| Section 5 obstruction | **confirmed by computation** | See section 4. |
| (T) | **not a gap** | Removed by `hagos_induction`. Continuation 1 ("a hypothesis, not a deck fact, until Tutte is formalised") is wrong in the favourable direction: the Lean obligation can take the checked cc/ww equalities as input. |
| (M) | not a well-formed statement | "up to an orthogonal map of the eigenspace commuting with the card data" is not defined. Section 5 shows only that diag-level data do not suffice. |
| (WS) | correct as a target for psi irreducible; the "same open form" sentence is overstated | See section 5. |

## 1. Theorem S, step by step

- **The idempotent diagonals needed.** The proof needs diag(eps(A) P_U) = diag(eps(B) P_U), where
  eps has coefficients in Q(theta), which lies in R. The map p -> diag(p(A)P_U) - diag(p(B)P_U) is
  linear in p, so the monomials are enough. diag A^k = diag B^k is checked `cc`. A = B on W follows
  from A^k 1 = B^k 1 (checked `ww`), and W_B = W gives the same P_W and P_U, so A^k P_W = B^k P_W.
  Subtracting gives the U-part. So "aligned hypomorph" supplies exactly what is needed, with no
  Tutte. theta may also be a main eigenvalue. That does no harm, because E = eps(A)P_U is the
  projection onto ker(A - theta) ∩ U and A is diagonalisable on the invariant subspace U.
- **Signs, not a general orthogonal map.** E = xx^T and F = yy^T have rank one, and x_v^2 = y_v^2
  forces y = Dx with D a +-1 diagonal (free off supp x). F = DED is then an identity of entries,
  so D cannot be replaced by any wider class. This is the only place where rank one is used.
- **Galois step.** sigma: Q(theta) -> Q(theta') is a real embedding, because A|_U is symmetric.
  sigma(psi_theta) = psi/(x - theta'), so sigma(eps_theta) = eps_theta'. A, B and P_U are rational,
  so sigma(E) = E', sigma(F) = F' and sigma(D) = D. Summing p(theta')F' over the roots of f gives
  p(B)P_f^B = D p(A)P_f D, since psi_A = psi_B. The sign vector is constant on the Galois orbit.
  The argument is valid.
- **Citation.** He's Thm 2 (as the notebook reports it) is about a simple eigenvalue of A, i.e.
  the full eigenspace. Theorem S is about a simple root of psi, which can also be a main eigenvalue
  of higher multiplicity in A. The proof re-derives what it needs from Claim 1(d) and does not use
  the citation, so the attribution "the per-eigenvalue sign statement is Godsil-McKay/He" is broader
  than the cited statement. It is not load-bearing.

## 2. Corollary S2

P_f^B = P_U = P_f for f = psi, so D commutes with P_U and with P_W. Hence D1 is in W, DW = W,
and A_in and A_cross preserve W and U, so they commute with R. This gives
B = A P_W + DAD P_U = A_in + A_cross R. I checked QAQ blockwise with Q = I (+) R_-.
R_- A_-- R_- = A_-- and A_+- R_- = R_+ A_+- both hold because A_in and A_cross commute with R. The
same argument gives same-side (B^k)_uv = (A^k)_uv for all k. (iii) Delta = A_cross(R - I) =
-2 A_cross P_U. (iv) P_U is block diagonal, so (A_cross P_U)_uv = (A P_U)_uv on cross pairs; the
value 1/2 and the condition |X| = |Y| follow. Correct.

## 3. Proposition S4: vacuous headline

Lambda = {x in Z^V : Rx in Z^V}, with R = 2P_W - I, depends on **G alone**. "Lambda = Z^V" means
"R is integral". The implication "R integral => integral-H1 involution" is correct against the
Lean clause. R is an integral orthogonal matrix with R1 = 1, so it is a permutation matrix of an
involution tau. R commutes with A, so tau is an automorphism. Every integer f perpendicular to the
walk vectors and the degree classes lies in U' ⊆ U = (-1)-eigenspace of R. The implication needs
neither psi irreducible nor a hypomorph. So "in D-noH1 with psi irreducible, **a non-trivial
aligned hypomorph forces** Lambda to be a proper sublattice" (lines 166-168) has an idle
hypothesis: Lambda is proper for **every** graph in D-noH1. The only hypomorph-dependent content
is that the columns of A_cross(D) lie in Lambda, which is a constraint on D. Recommendation: restate
S4 as that constraint.

## 4. Section 5: computed on X = Shrikhande - v and Y = rook(4x4) - v

Every bijection that sends N(v) to N(v') works. In the parent, A^2 = 4I + 2J (lambda = mu = 2),
so every quantity below depends only on membership in N(v).

- n = 15, |N(v)| = 6. diam X = diam X^c = diam Y = diam Y^c = 2.
- Cospectral; complements cospectral; spectra of A + J and A - 2J agree; Seidel spectra agree.
- A^k 1 and diag A^k agree entrywise under the bijection for k <= 15.
- W = span{1, 1_N(v)}: walk rank 2, so c = 13. psi_X = (x-2)^5 (x+2)^8, so the non-main
  multiplicities are 5 and 8. phi_X = psi_X (x^2 - 6x + 2).
- r35 Theorem 10 pair profile: equal as a multiset. A^2 is even equal entrywise under the
  bijection.
- K4 counts are 0 for X and 6 for Y. So X and Y are not isomorphic, and by Kelly's lemma
  (4 < 15) **they are not hypomorphic**. The notebook claims only this. The pair is not a
  counterexample to anything. It shows that Claim 1, Theorem 10 and positivity together do not
  determine a graph.
- Additional observation: the degree-class indicators of X span W, so U' = U has dimension 13.
  An involution on 15 points has an antisymmetric space of dimension at most 7. So X and Y have no
  integral-H1 involution, and X sits on the no_h1 side. I did not check the leaf's other clauses,
  so the obstruction is against the listed invariants only, not against arguments that use the
  leaf clauses. Theorem S is void on this pair (all multiplicities are >= 2), as the notebook says.

## 5. (WS) and "D-noH1 and D-cyc have the same open form"

(WS) is equivalent to reconstructibility of the psi-irreducible part, because by S2 every aligned
hypomorph has the form QAQ. The closing sentence of section 7(WS) overreaches in two places.

- **Simple versus irreducible.** It speaks of "the part of D-noH1 with simple non-main
  spectrum". For squarefree reducible psi (r >= 2), S1 gives r independent sign matrices, and B
  is not of the form QAQ with one reflection Q. Only irreducible psi yields (WS).
- **Disjoint instances.** By section 3, R_W is never a permutation in D-noH1. In D-cyc, H1 gives
  only W ⊆ Fix(tau) ⊆ W + span(degree classes), so R_W = P_tau only when Fix(tau) = W. The checked
  `found_matching_twist_normal_form` twists by tau, not by R_W. So (WS) restricted to D-noH1 and
  ML are instances of a common template on disjoint, or barely overlapping, domains. Neither
  implies the other. "Not different in kind" is an analogy, not a reduction. I did not verify the
  identification "(WS) for permutation R = lemma ML / CardOrbitwiseOn" against r40-r41.

The sanity tests (section 6) are acceptable.

## Files

- `referee_check_obstruction.py`: the section 4 computation (two named graphs only).
