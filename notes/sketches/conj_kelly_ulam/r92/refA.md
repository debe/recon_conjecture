# Referee A: Sections 2-5 of the Rutz preprint (Lemma 2.1 to Proposition 5.1)

Status: [paper]. A referee's agreement is not a result; nothing here is checked. Sections 6-10 were not read for
correctness. Displays were compared with the PDF pages 3-11, not only with the pdftotext output.
Script: `refA_check.py` (own code, exact arithmetic, 12 s, all assertions pass). It tests fragments; it proves nothing for all n.

## Verdicts

| Statement | Verdict |
|---|---|
| Lemma 2.1 | CORRECT |
| Lemma 2.2, and the homomorphism remark after it | CORRECT |
| (2) degree balance | CORRECT |
| (3) power and reciprocal identities | CORRECT (reciprocal half needs distinct rows) |
| 2 <= p <= m-1, sign-change test, (4) | CORRECT |
| (5) profiles and budget, (6) | CORRECT |
| Lemma 3.1 | CORRECT (all cases) |
| Lemma 4.1 | CORRECT; n >= 13 is enough, not 14 |
| Lemma 4.2 | CORRECT; one sentence misleading, harmless (W1) |
| Proposition 5.1 | CORRECT |
| n <= 13 (McKay 1997/2022) | CITED, not re-derived; the source was not opened |

No GAP-OPEN and no FALSE. The result is conditional on the census for n <= 13 only through Lemma 4.1.

## Wording problems (none changes a conclusion)

- **W1, Lemma 4.2, "either all blocks have length two or just one has length four and the block signs alternate".**
  With l = p+1 and p+1 blocks of length two there are p boundaries but only p-1 forced sign changes, so one boundary may fail
  to alternate. Alternation is forced only in the length-four case (p blocks, p-1 changes). Fix: read "alternate" as part of
  the second alternative. The first case does not use it: when x_i is below the support there are no flips, so positions
  2a, 2a+1 have equal signs, and that alone gives tau. When one support node is below x_i, the length-four case is forced.
- **W2, Lemma 4.1.** "Less than n" hides that only n >= 13 is used.
- **W3, Section 5.** "Common profile" has to mean: one Q(t)-combination of rooted patterns, the same on both graphs, with equal
  values. Single terms need not be common. (5) still holds, because it holds for each pair of terms before subtraction.
- **W4, Section 5, rational form.** The equality C Q_j = B Q_(j-1) at a node of Z needs its own reason: both sides are 0 there.

## Re-derivations

**Lemma 2.1.** (N+11^T)^-1 = N^-1 - x x^T/(1+1^T x), with 1+1^T x = q/p; the ith diagonal entry gives q_i/q = p_i/p - f_i^2/(pq).
p' = sum p_i and q' = sum q_i, so the changes a, b are constants. Change of f_i^2 = b p_i - a q_i, degree <= n-1, top coefficient b-a.
It factors as (change of f_i)(sum of two monics of degree n-1), so the change of f_i is the constant (b-a)/2. Sum over i:
n(b-a)/2 = b-a, so a = b (n >= 3). Then a(p_i - q_i) = 0 and q_i - p_i has top term (n-1)t^(n-2), so a = 0.

**Lemma 2.2.** Order n-1: injections with image V-v exist iff G-v = F, |Aut F| of them. Order k <= n-2: the restricted equation is
x_S = x^F + (tI-A_F)^-1 A_ST x_T; summing and grouping i in T by J = its neighbours in S gives (1). The left factor is
(n-k)/t + ... , not 0. Excess step: t x_phi(a) = 1 + (neighbours in the image: entries of A_F Y) + (outside: F_J with a in J). The right side
has total exponent sum(e)+1 <= n-1 and the old excess. U_F: 1/(z+c) = x/(1+cx); multiply by prod(1+c x_i); the coefficient of c^j has
|F|+j unit weights, and for |F|+j = n it is |I(F,G)| prod x_i, known by Kelly since |F| < n. Homomorphisms: all exponents are positive, so
every quotient has total < n.

**(2).** Card i has a_b - [d_i=b] - u_b + u_(b+1) vertices of degree b; a_b and d_i are aligned; descend from u_n = 0. M is symmetric,
so this also gives "column sums over a degree class are 0", which is how it is used later.

**(3).** U_(K2): the residue at c = -z_i is 2 sum_j M_ij/(z_j - z_i). No double pole, since M_ii = 0 and the z_i are distinct. Then
x_i x_j/(x_i-x_j) = x_i^2/(x_i-x_j) - x_i and M1 = 0.

**Test and (4).** Abel summation gives sum c_i (g(u_(i+1)) - g(u_i)) = 0 for deg g <= a; put f = g'. With s <= a-1 changes take f of degree s
with its roots at endpoints between opposite nonzero gaps; every term with c_i != 0 is then positive, and some c_i != 0. For w = M x^p the sums vanish
through n-1-p. m-1 gaps minus D-1 class ends leaves m-D, so at most m-D-1 changes, and p >= n-m+D.

**(5), (6).** Exponents after joining: d_U + d_V + 2, all positive, hence < n is exactly the budget of Lemma 2.2.
(6): sum w_i/(z-u_i) = sum_k (sum w_i u_i^k) z^(-k-1) = O(z^(-a-2)).

**Lemma 3.1.**
- Expansion: BX = t(X-d), so Y = d + 2(X-d) + eps^2 B X^2; the quadratic coefficient is t^2 alpha eps^4 = eps^2 alpha. B need not be symmetric or 0/1.
- alpha = t: x^2 = beta x' - gamma x, z' = -(1+gamma z)/beta, so ratios of differences of z are constants; but z = t - d + O(1/t). Contradiction.
- Identity behind (7): (B-alpha)[(t-alpha)x^2 - beta x] = (t-alpha)gamma + beta and (B-alpha)x(alpha) = -1. The scalar is not 0, or all x_i are equal.
- >= 3 degrees: l_i = L(d_i). L affine would make span(1,d) invariant. a^(-r) = 1 with a real gives a = 1 or -1.
  a = 1: secant 1 + O(eps^h) against 1 + rk eps^(h-1).
  a = -1: psi(psi) has no eps^2 term; psi V(U) + psi^2 W gives R = 2W + bV - V'V with top coefficient -8 (V'V = 8z^3+...). The composite has degree 4
  in z, which does not matter since only coefficients mod eps^3 are used. R has every degree as a root, so there are exactly three and the roots are simple;
  r > 0, so sign R' = sign k at every repeated degree.
  Middle singleton: |delta_3| < |delta_2| <= 1, so all are 0. Outer singletons: eliminating delta_2 gives delta_1, delta_3 both 0 or equal to the same
  +-1; some vertex then sees both, so every middle vertex sees both or neither, and deg v_1 = deg v_3. Contradiction. So the degree partition is equitable.
- 2 degrees: secant slopes 2 and 1 give eps^2 alpha -> 1/(u-w), so alpha is unbounded and (7) is available. Slopes 0 and 1 for U give
  top coefficient 1/(w-u) and limiting slope 2 at w; a second vertex of degree w would force 0. Groups argument: the slope difference is
  q_U (X_i+X_i'-X_k-X_k'), exact order j, against O(eps^(j+1)).
  Parts have sizes w and n-1-w, so w = 1 or n-2. Complement: y = -x/(1+1^T x) solves (s - (J-I-A))y = 1 at s = -1-t, the same for B, and J y^2 is
  constant. (n-1)u+1 even gives u odd, u >= 3; the groups u-1 and n-1-u at j = 2 give u = n-2 with n even. Contradiction.

**Lemma 4.1.** e+D <= 2. (1,1): all other vertices have one degree, so the card at the exceptional vertex determines its neighbours. (0,1): regular. (0,2): a class of
size 1 is killed by (2), against m = n. L = alpha z + beta has alpha B_z + beta B_1 = 0 with B_1 -> nonzero, root -> u + (a-1)/(a+b-2)(w-u), strictly between
since a, b >= 2. H's other root z = -t means x_i = 0, so it is not a node; the two roots differ for large t, so H has nonzero discriminant over Q(t).
Stars: centre weight a'+1 <= n-1-2j gives a <= n-2-2j and degree 2j (needs n >= 10 for j = 4).
T H^2 = 2QRH - Q^3: every term has degree <= 12, the n nodes are distinct, so **n >= 13 suffices**. At a root of H, Q^3 = 0; the roots are
simple, so H | Q. Then (A+A')x^2 lies in span(1,x,x^2), against Lemma 3.1 with the constant matrix (A+A')/2, which satisfies (tI-B)x = 1.

**Lemma 4.2.** l = p: L is a nonzero constant, c P_+ = c P_- at x_i forces c = 0, impossible at an end position.
Flip rule: relative sign -(-1)^(2l-j) for opposite signs; correct. Root: 1/|c| < nearest distance as l >= 2. Row shapes, both index shifts,
the D_k signs (tau(k-1) for b < a, -tau(k-1) for a < b), the count of p-1 pairs, a <= 6, b >= m-2, the reflections and the last table were redone by hand.
Script A: over ALL balanced sign rows, p = 3..7, exactly the two stated shapes survive.
Script B: over ALL omission quadruples of rows 1, 2, m-1, m, p = 3..9, no configuration survives m = 2p+3 or 2p+4.
The last comparison needs m >= 10 (first and last four disjoint) and p-1 >= 2; both follow from p >= 3.

**Proposition 5.1.**
- deg L <= m-(n-1-p)-2 = r-1. Q_W: budget (a+d0)+(p-1)+2 < n gives degree r+d0; an empty range means r+d0 >= m-1.
- Rational form: C^b | H since C^b | H B^b and gcd(B,C) = 1. If k = deg B - 2: bk <= r-h+b deg C <= r. b >= (r+3-k)/2 from m >= 2r+5;
  (k-2)r+3k-k^2 >= (k-2)k+3k-k^2 = k > 0. So deg C <= 1 and deg B <= 3.
- **Z.** x_i != 0, so Z is the zero set of L. Cost after separation: max(e+2,3)+r-2 = max(p, r+1) <= p+1. Joining with x^(a-1): p+a+2 < n iff a <= n-p-3.
  m-p-3 >= (m-1)/2 iff m >= 2p+5, tight. Column i has at most (m-1)/2 entries of each sign, so Newton gives equal node sets, which are disjoint; but
  M e_i != 0 as i is in S. At Z nodes C(x_i) = 0 would give B(x_i) = 0, against coprimality.
- Binary profiles: degree of Q_W(Q_W-H) <= 2(r+e+2) = 2p+4 < m, tight again.
- **Quadratics.** A diag(x)e_i is common because M e_i = 0 for i outside S. |R| <= e keeps the cost 2+|R| within e+2 at every step. At the end every
  vertex of K = V-R sees the same subset of R, and Y = F(x) on all of K since R contains the first support. Lemma 3.1 on G[K], |K| >= m >= 11.
  R empty is the direct case.
- Cubics: ceil(y/3) <= (y+2)/3 gives (2m+2p+4)/3 < m iff m > 2p+4. The profiles equal the powers only on S, enough since M lives on S x S.
- Then C is linear; c = 0 would mean C | B, excluded. deg F <= 2.

## Where n >= 14 is used

Only in Lemma 4.1, and n >= 13 is enough there. Everything else uses n >= 3 and, after Lemma 4.1, m >= 2p+5 >= 11. So in these sections
the census is needed for n <= 12 only. (Sections 6-10 may need more; not examined.)

## Where distinct walk rows are used

- Not used: Lemma 2.1, Lemma 2.2, (2), the power half of (3), (5), (6).
- Reciprocal half of (3): simple, separate poles. With repeated rows one only gets the sum over a walk class.
- Existence of p: without distinctness M x^a = 0 for all a is possible (M kills every walk-class indicator). This is the H1 situation, and there the
  method does not start.
- Ordering and the sign-change test for (4), and for single rows in Lemma 4.2 (each step of a partial sum has size 1 only if nodes are distinct).
- Lemma 3.1: a pair of repeated degree has nonzero Delta; equitable degree partition is a contradiction.
- Lemma 4.1: n distinct nodes for the degree-12 identity. Proposition 5.1: separating polynomials on Z, R, T; Newton on disjoint node sets; interpolation on S.

## Use of graph structure

Symmetric M: (3), (4), and both omission arguments in Lemma 4.2. 0/1 entries of A: the delta_j bounds in Lemma 3.1 and the steps of size 1 in Lemma 4.2.

## Limits of this review

Script C tests Lemma 3.1 only for B = A (all 160 graphs with distinct rows on n <= 7, and 2183 random ones on n = 8..11); the general B rests on the derivation.
No Lean was written. Easiest formal targets: Lemma 2.2 with unit exponents, then (5); Lemma 3.1 is self-contained but needs series at infinity.
