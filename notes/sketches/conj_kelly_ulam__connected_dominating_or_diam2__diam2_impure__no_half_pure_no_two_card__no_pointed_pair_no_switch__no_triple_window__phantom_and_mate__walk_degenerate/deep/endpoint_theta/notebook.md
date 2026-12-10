# Endpoint-tagged theta tests and one fixed vertex

2026-12-10. **Sketch only. No claim here is checked or independently refereed.**
No Lean submission is made. ML and the frozen walk-degenerate step remain open.
This notebook does not edit the referee-owned sections of `../arf_card_sums/notebook.md`.

## Target and scope

The first new target is the one-fixed-vertex, no-connector part of O4.1 in the
Arf notebook. Its C4.10(e) handles F empty on paper; C4.10(d) assumes full walk
rank for its general moment bound. Two changes below address those limitations:

1. Tag a **branch endpoint**, rather than the middle of the free bridge, in the
   theta test. This gives equality of four entries, not only their mixed difference.
2. Eliminate the non-main spectral part with a squared annihilating polynomial.

Together they give a candidate class exclusion with **at most one fixed vertex
and no Q-odd 5-cycle**. In particular this covers the remaining one-fixed-vertex
K_{2,4} case when the matching graph itself has cycle rank three. It does NOT
cover every graph whose *union of shortest Q-odd cycles* has rank three: longer
Q-odd cycles elsewhere are a real extra obstruction.

## Exact setting and notation

G is a finite simple graph, tau an involutive automorphism, K = G^Q a matching
twist on the same vertices, and G and K are hypomorphic. Write I for the pair
orbits, F for the fixed vertices, N = |I| + |F| and n = 2|I| + |F|. Assume H1:
walk vectors and degree-class indicators span every tau-invariant function.

The Q-girth is four. Its Q-odd 4-cycles are EXACTLY

    Z_st = a -- A_s -- b -- C_t -- a,     s,t in {1,2},

on six distinct pair orbits. Set x = y = (1,-1). Assume their signs are

    sigma(Z_st) = epsilon x_s y_t,       epsilon in {1,-1}.                (P)

For an aligned hypomorph this sign pattern is the paper implication C4.4(a)
of the Arf notebook: the two cycle signs at each A_s and C_t sum to zero. The
arguments below take (P) explicitly, not a tacit stronger marking hypothesis.

Let B be the unsigned orbit quotient: B_ij is the number of neighbours in orbit
j of one vertex in orbit i. Its inner product is

    <f,g> = sum_i |i| f(i) g(i),

and B is self-adjoint. For i in I let iota_i be the inner edge bit. Let C be the
antisymmetric signed matrix on I: C_ii = -iota_i; C_ij is the matching sign on
an edge of M, and zero otherwise. Use C' for the twist. B is unchanged by Q.
Put delta_A = e_A1 - e_A2, delta_C = e_C1 - e_C2, and

    Delta(X) = sum_st x_s y_t X_As,Ct.

Write delta_A(g)=g(A1)-g(A2), and similarly for C, when applying these
differences to a function. Then <delta_A, B^m delta_C> = 2 Delta(B^m), and
<delta_A,delta_C> = 0.
Do not confuse the unsigned quotient B here with the signed matrix called B
in t4.md: this notebook uses C for that signed matrix.

## Shared inputs, with their status

- The induced Kelly count is checked on main at
  `conj_kelly_ulam__disconnected__kelly_induced_count`. Its hom-count corollary
  is used on paper: for |H| < n, hom(H,G) = hom(H,K), by grouping maps according
  to their image induced subgraph and counting the surjective maps onto it.
- The even-subgraph expansion is t4.md section 6.1 (paper), re-expressed below
  as matrix identities for these particular theta graphs.
- H1 gives every orbit indicator as a linear combination of rooted-tree counts
  using at most N-1 edges: the walk span uses paths of length < r <= N; degree
  indicators are polynomials of degree < D <= N in degree, represented by stars.
  This is the finite interpolation argument of t4.md section 6.3, not an appeal
  to a colour-refinement theorem from the literature.

The rooted-tree functions agree pointwise in G and K: leaf elimination uses only
the common symmetric part of adjacency. Thus choosing a linear combination that
names an orbit in G names the same orbit in K. No labelled deck is assumed.

## ET1. Endpoint tags make the four two-walk entries equal

Write the full adjacency as A = S + T with S = A(1+tau)/2, T = A(1-tau)/2.
The matrices commute with tau and ST = TS = 0. For m >= 1 and pair vertices
u in i, v in j,

    (S^m)_uv = (B^m)_ij / 2,
    (T^m)_uv = sheet(u) sheet(v) (C^m)_ij / 2.

T vanishes at fixed vertices. For a theta graph with three paths of lengths
2,2,2 and a rooted tree at branch endpoint p, let g be the rooted-tree count.
Its hom count is sum_uv g(u) (A^2_uv)^3. Summing the sheet signs cancels the
odd powers of T^2, so its difference between K and G is

    (3/2) sum_ij g(i) (B^2)_ij [(C'^2_ij)^2 - (C^2_ij)^2].               (1)

The bracket is a sum of signed closed 4-walks. A Q-odd one must be a traversal
of a Q-odd simple 4-cycle; loops or backtracks leave too few edges. Each Z_st
contributes -4 sigma(Z_st) at its two opposite pairs. At the opposite hub pair
(a,b) these contributions sum to zero by (P). Consequently the only nonzero
entries of the bracket are

    [(C'^2_As,Ct)^2 - (C^2_As,Ct)^2] = -4 epsilon x_s y_t,                (2)

and their transposes. Formula (1) becomes exactly

    -6 epsilon sum_st x_s y_t [g(A_s)+g(C_t)] (B^2)_As,Ct.                (3)

The theta has five vertices. Every tree with <= N-1 edges fits the proper-size
budget, since 5+(N-1) <= n-1 when |I| >= 5, and our ring already has six pairs.
Kelly therefore makes (3) zero for every orbit-indicator g supplied by H1.
Taking g = 1_A1 and 1_A2 makes each row constant in t; taking g = 1_C1 and
1_C2 makes each column constant in s. Thus

    (B^2)_A1,C1 = (B^2)_A1,C2 = (B^2)_A2,C1 = (B^2)_A2,C2.              (ET1)

This is stronger than Delta(B^2)=0 and is not the middle-tag identity C4.10(b).

For completeness the untagged theta with path lengths 2,2,1 gives Delta(B)=0.
Its hom count is sum_uv (A^2_uv)^2 A_uv. The extra mixed antisymmetric term
counts closed 3-walks and has no Q-odd contribution. Its difference is therefore
-4 epsilon Delta(B), which vanishes by Kelly.

## ET2. The third moment when there is no Q-odd 5-cycle

Add the hypothesis: **M contains no Q-odd simple 5-cycle.** Consider the theta
with path lengths 2,2,3, which has six vertices. Its hom count is
sum_uv (A^2_uv)^2 A^3_uv. The same sheet sum gives the exact difference

    (1/2) sum_ij (B^3)_ij [(C'^2_ij)^2-(C^2_ij)^2]
      + sum_ij (B^2)_ij [C'^2_ij C'^3_ij - C^2_ij C^3_ij].               (4)

By (2) the first term is -4 epsilon Delta(B^3).

The second bracket counts signed closed 5-walks, split after two steps. With
Q-girth four and no Q-odd simple 5-cycle, any contributing walk is a traversal
of one Z_st with ONE diagonal step inserted. A backtrack would leave a Q-odd
walk of length at most three; two diagonal steps would do the same.

Here is the complete split classification, including the loop weights:

- Opposite endpoints A_s,C_t: the two-step path has no diagonal step. In the
  three-step path the diagonal can be at either endpoint or its intermediate
  hub. The two choices of intermediate hub in the two-step path give

      C'^2_As,Ct C'^3_As,Ct - C^2_As,Ct C^3_As,Ct
        = 2 epsilon x_s y_t (2 iota_As + 2 iota_Ct + iota_a + iota_b).    (5)

- Opposite endpoints a,b: each Z_st gives
  2 sigma(Z_st)(2 iota_a+2 iota_b+iota_As+iota_Ct). Its sum over s,t is zero.
- Adjacent endpoints on Z_st: the diagonal is in the two-step path and is at
  one of its endpoints. The contribution is 2 sigma(Z_st) times the sum of
  their inner bits. For a hub/A_s edge the sum over t is zero; for a hub/C_t
  edge the sum over s is zero.
- Equal endpoints cannot contribute; no other endpoint pair is possible.

Thus (5) and its transpose are the only surviving entries. By ET1 their weights
(B^2)_As,Ct in (4) are all the same. Their weighted sum is zero: every inner-bit
term depends on at most one of s,t, whereas the sign is epsilon x_s y_t.
Kelly applied to the six-vertex theta now gives

    Delta(B^3) = 0.                                                     (ET2)

This argument does not drop the longer cycles of the test graph: its two
5-cycles are exactly the diagonal-step correction just accounted for. If M has
Q-odd 5-cycles, there are additional terms, and ET2 is NOT asserted.

## LA1. A moment bound without full walk rank

Let L be self-adjoint on a real N-dimensional inner-product space, w a vector,
W = span{L^k w}, r = dim W. Let x,y have finite first walk depths kappa_x,kappa_y:
<x,L^k w> first becomes nonzero at kappa_x, and similarly for y.
Let their mixed moments <x,L^m y> vanish for 0 <= m <= m0.

On W, L has r distinct eigenvalues theta_i and an orthonormal eigenbasis v_i,
with c_i=<w,v_i> nonzero. Put omega(t)=product_i(t-theta_i). The finite Lagrange
identity gives polynomials u_x,u_y of EXACT degrees r-1-kappa_x,r-1-kappa_y with

    c_i <x,v_i> = u_x(theta_i)/omega'(theta_i),
    c_i <y,v_i> = u_y(theta_i)/omega'(theta_i).

Indeed sum_i theta_i^j/omega'(theta_i) is zero for j<r-1 and one for j=r-1.
These polynomials span the annihilator of the lower walk moments by dimension;
the first nonzero moment forces the displayed degree to be exact.

Let U=u_x u_y, D=deg U=2r-2-kappa_x-kappa_y, and
nu_i=(c_i omega'(theta_i))^(-2)>0. On W-perp let lambda range only over the
h DISTINCT eigenvalues with nonzero mixed projection coefficient b_lambda.
Then h<=N-r and for every polynomial p,

    <x,p(L)y> = sum_i nu_i U(theta_i)p(theta_i) + sum_lambda b_lambda p(lambda).

Set q(t)=product_lambda(t-lambda); the empty product is one. If D+2h<=m0,
substitute p=q^2 U. All the hidden terms vanish, and the moment hypotheses give

    0 = sum_i nu_i [q(theta_i) U(theta_i)]^2.

If D+h<r this is impossible: qU is a nonzero polynomial of degree <r, so cannot
vanish at all r distinct theta_i. Repeated eigenvalues in the ambient space,
and eigenvalues shared by W and W-perp, do not invalidate this root-count step.

Therefore, provided kappa_x+kappa_y > r+h-2 (equivalently D+h<r),

    kappa_x+kappa_y <= 2r+2h-m0-3.                                      (LA1)

Equivalently, with d_x=N-kappa_x and d_y=N-kappa_y,

    d_x+d_y >= m0+3+2(N-r-h).

This extends the paper C4.10(d) bound to arbitrary walk rank, with an extra
penalty for hidden dimensions that do not supply distinct active mixed atoms.

## ET3. Candidate class exclusion: at most one fixed vertex

In the exact ring setting above, assume |F|<=1 and no Q-odd 5-cycle. The
preceding arguments give <delta_A,B^m delta_C>=0 for m=0,1,2,3.

The unicyclic C4 test with pendant paths of lengths i,j at opposite positions
has 4+i+j vertices. Its twist difference is a nonzero constant times

    delta_A(w_i) delta_C(w_j) + delta_A(w_j) delta_C(w_i).

It vanishes whenever i+j<=n-5. Under H1 each twin pair has a finite walk depth
<=r-1: unequal degrees give depth one; equal degrees make all degree indicators
agree, so H1 requires a walk separator. A pair with depth one would make the
sum of depths <=1+(N-1)=N<=n-5, contradicting the displayed identity. Thus both
pairs have equal degrees as well.

Putting the first nonzero depths into this identity gives

    kappa_A+kappa_C >= n-4,   hence d_A+d_C <= |F|+4 <= 5.                (6)

This also ensures the auxiliary condition in LA1: n-4=N+|I|-4>=N+2,
whereas r+h<=N. Apply LA1 with m0=3 to obtain d_A+d_C>=6, contradicting (6).

**Paper consequence, not a checked result:** the hypotheses above cannot all
hold. If the matching graph itself has cycle rank three and the shortest-cycle
union is the K_{2,4} ring, every cycle is supported on that ring; an outside
cyclic edge would add a cycle-space dimension. Thus no Q-odd 5-cycle exists,
and ET3 applies to its one-fixed-vertex case. This uses the rank of M, not just
the rank of the shortest-cycle union. Bipartite M also automatically satisfies
the no-Q-odd-5-cycle hypothesis, regardless of its total cycle rank.

## Explicit control: three moments alone leave the boundary open

This is an abstract symmetric-matrix control, NOT a graph or an ML counterexample.
Take theta=(-3,-2,-1,1,2,3), lambda=sqrt(14/3), and a diagonal operator on R^7
with these seven eigenvalues. On the first six coordinates set

    w_i=1/omega'(theta_i), x_i=1, y_i=theta_i+lambda;

on the last coordinate set w=0, x=1, y=-6lambda. Then r=6, kappa_x=5,
kappa_y=4, and kappa_x+kappa_y=9=2N-5. The first three mixed moments are zero:
sum theta=0, sum theta^2=28, sum theta^3=0, and 6lambda^2=28. The fourth is

    <x,L^3 y> = 196/3 != 0.

So the previous three-moment spectral relaxation genuinely admits the first
one-fixed-vertex budget. ET2 supplies the additional graph-specific information;
it is not a consequence of those three moments alone. The code beside this
notebook checks this one exact control and the signed-ring coefficient tables
using rational/quadratic arithmetic, with no graph search and no numerical
rounding. Such a check is not Lean acceptance.

## Review and next actions

- **Independent referee: pending. Lean gate: not attempted.** No new step is
  checked or reduced, and no existing notebook's reviewed claims were edited.
- Highest-priority referee targets: coefficient (3); all four endpoint cases in
  the 5-walk split; the root-count condition D+h<r; and the proper-size tree-tag
  budget. The main-session derivations are given above rather than inferred
  from a computational search.
- This is NOT a route through all of ML. Cases still outside ET3 include two or
  more fixed vertices, longer routes/connectors, and a shortest K_{2,4} ring
  with additional Q-odd 5-cycles. General hypomorphs outside the H1 matching-twist
  model also remain outside this attack.
- Next mathematical target: describe the extra simple-5-cycle term in (4) and
  whether further endpoint tags isolate it. Do not silently assume it vanishes.
- Lean work would need the proper hom-count corollary of the checked induced
  Kelly lemma, the symmetric/antisymmetric theta identities, and LA1's finite
  spectral interpolation/positivity argument. They are not currently available
  as checked imports merely because they occur in this sketch.
