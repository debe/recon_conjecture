# r43 attack, line "spectral": sign-twist normal form for aligned hypomorphs

Thinker, 2026-12-23. Paper research (Lean-first suspended by the round brief). **Nothing here
is checked. Every argument is a sketch, mine, unrefereed.** No enumeration or sampling. One
hand-built 7-vertex graph was used to test the algebra of Theorem S
(`check_sign_twist_one_graph.py`, sympy, exact arithmetic); that is a test of a formula, not
evidence for any reconstruction statement.

Outcome in one paragraph. D2 is not closed. New on paper: **Theorem S**. For any graph (D2 is
not used), if every eigenvalue of A restricted to the orthogonal complement U of the walk
module is simple, every aligned hypomorph has adjacency
B = A·P_W + sum over irreducible factors f of D_f (A·P_f) D_f with diagonal sign matrices D_f.
When the non-main polynomial is irreducible over Q there is one sign matrix, it commutes with
P_W, and B = A_in + R_W·A_cross (R_W the reflection fixing the walk module): the fleet's
matching-twist normal form with a rational reflection in the place of the H1 involution.
If that reflection is integral it is an integral-H1 involution. The method stops, with an
explicit witness pair, at non-main eigenvalues of multiplicity >= 2; and in the simple case at
the same kind of statement as lemma ML. I found no use of diameter-2 positivity that kills
Delta, and the witness pair shows that positivity plus all listed invariants cannot.

## 1. What I read

| Source | Status | Used for |
|---|---|---|
| H. He, *Eigenvectors and Reconstruction*, arXiv:math/0607142v1 (2006) | **read in full** (pdftotext) | Thm 2, Cor 1-2: for a simple eigenvalue of hypomorphic real symmetric matrices the squared entries of the unit eigenvector agree; he attributes this to Godsil-McKay "Theorem 3.2". Thm 4 / Cor 3 (Godsil-McKay): the projection of 1 on each eigenspace agrees. Conjectures 1-3 (below). |
| Godsil, McKay, *Spectral conditions for the reconstructibility of a graph*, JCTB 30 (1981) 285-289, doi:10.1016/0095-8956(81)90046-0 | **secondary** (He's statements; search excerpt). Abstract not read | controllable / all-but-one eigenvalue simple and main implies reconstructible |
| Tutte, *All the king's horses*, 1979 | **secondary** (He; repo notes O5) | characteristic polynomial of G and of the complement are deck invariants. Not in the checked library |
| Hong Yuan, *An eigenvector condition for reconstructibility*, JCTB 32 (1982) 353-354, doi:10.1016/0095-8956(82)90012-0 | bibliographic record only; statement **UNVERIFIED** (search summary: a controllable card implies reconstructible). `options_algebraic.md` cites pages 245-256 for Hong 1982: the two page ranges disagree, unresolved | prior art check |
| Wang, Wen, Guo, arXiv:2408.02488 (2024) | **abstract** | reconstructible if a card is almost controllable with a nontrivial automorphism |
| Johnson, Newman 1980 (generalized cospectral iff orthogonal Q with Q1 = 1) | not read, **UNVERIFIED**; proved directly in Claim 1(d) for what is needed | - |
| Godsil 2012 (Ann. Comb. 16, arXiv:1010.3231), O'Rourke-Touri arXiv:1511.05080, Wang JCTB 122 (2017) | not re-read; statuses as in `notes/literature/options_algebraic.md` O1-O2 ([abs]) | controllable graphs are almost all graphs and have corank 0 |
| Repo: `deep/ideas_r28/algebraic.md`, `options_algebraic.md`, rounds 28-42, r35 Theorem 10 | read | what is known here: rows of Delta perpendicular to U-script, H1 iff the reflection is a permutation, corank <= 1 checked, the Shrikhande control |

Novelty of Theorem S and its corollaries: **UNVERIFIED**. The per-eigenvalue sign statement is
Godsil-McKay/He; the Galois step, the normal form and the cut are not in the sources I read.
He's Conjecture 2 ("the group G(A) can be chosen to be a twisted product of a subgroup of S_n
with Z_2^n") has the same shape; Theorem S gives the Z_2^n part factor by factor when the
non-main spectrum is simple.

## 2. Setting and notation

G a graph on V, n = |V| >= 3, A its adjacency matrix. H a hypomorph. **Aligned**: V(H) is
identified with V through a deck bijection, so G - v is isomorphic to H - v for every v;
B = A_H, Delta = B - A. Different deck bijections give different B (this freedom is real when
cards repeat). W = span{A^k 1} (walk module), U = W-perp, c = dim U (corank of the walk
matrix), P_W, P_U the orthogonal projections (rational matrices). psi = characteristic
polynomial of A restricted to U (rational coefficients, degree c): the **non-main
polynomial**. The leaf's clause walk_degenerate says the lattice of integer vectors
perpendicular to W and to all degree-class indicators has rank >= 2, so c >= 2 there.

## 3. Claims

### Claim 1 (aligned ties; known, restated because everything rests on it)

(a) phi_A = phi_B and the same for complements (Tutte 1979, cited, not checked here).
(b) (A^k)_vv = (B^k)_vv for all v, k. (c) A^k 1 = B^k 1 for all k.
(d) Hence W_B = W, A = B on W, U is invariant under A and B, psi_A = psi_B, and
**diag(p(A) P_U) = diag(p(B) P_U) for every real polynomial p**. For each v there is an
orthogonal Q_v with Q_v 1 = 1, Q_v e_v = e_v, Q_v^T A Q_v = B. The Seidel spectrum, and the
spectrum of every A + yJ, agree.

*Proof.* (b) sum_k (A^k)_vv x^{-k-1} = phi_{A-v}(x)/phi_A(x) and G - v, H - v are isomorphic.
(c) With R(x) = (xI - A)^{-1} and w(x) = 1^T R 1: det(xI - A - yJ) = phi_A(x)(1 - y w(x)), so
phi of the complement is (-1)^n phi_A(-x-1)(1 + w(-x-1)) and w is fixed by (a). The Schur
complement gives, for the card, w_{G-v} = w - (R1)_v^2 / R_vv (this uses R symmetric). Cards
and their complements are isomorphic, so (R1)_v^2 agrees, and (R1)_v = x^{-1} + ... has a unique
square root with that leading term. (d) A^k 1 = B^k 1 gives B w_k = w_{k+1} = A w_k. For p:
p(A) = p(A)P_W + p(A)P_U, the first summand is the same for B, and diag p(A) = diag p(B) by
(b). Q_v: the Gram data of the cyclic modules generated by {1, e_v} agree, and the complements
are cospectral. Seidel: S = J - I - 2A and the formula for det(xI - A - yJ). QED

Symmetric adjacency is used in (a) (Tutte), in the square root in (c), and in (d) for
orthogonality. Only Tutte is missing from the checked library; (c) is the checked `hww`.

### Claim 2 (the small module; answers question 2, first half)

Let U' = (W + degree-class indicators)-perp, c' = dim U', P' its projection. Then Delta lies in
Z(G) = {X symmetric, X(U'-perp) = 0, diag X = 0}, of dimension c'(c'+1)/2 - rank(P' o P')
(Hadamard square). All B^k - A^k lie in the analogous space for U.

*Proof.* Rows of Delta are perpendicular to W by Claim 1(c) and to degree-class indicators
(the neighbour degree multiset of v is card data; this is the checked row statement (R)).
Symmetric X killing U'-perp correspond to symmetric forms on U'; diag X = (<q_v, X q_v>)_v with
q_v = P' e_v; the Gram matrix of the q_v q_v^T in the trace form is P' o P'. QED

So "rank(P' o P') = c'(c'+1)/2 implies reconstructible" (c' <= 1 is the checked corank-one
class). This is a certificate forcing A_H = A_G, a **closed route** in the brief; recorded
only as the exact size of the module, not as a continuation.

### Theorem S (sign twist on simple non-main eigenvalues)

Let f be an irreducible factor of psi over Q whose roots are simple roots of psi. Let
P_f = g_f(A) P_U be the projection on U_f = ker f(A) in U (g_f the rational idempotent
polynomial: 1 mod f, 0 mod psi/f) and P_f^B = g_f(B) P_U. Then there is a diagonal matrix D_f
with entries +-1 such that for every polynomial p

    p(B) P_f^B = D_f p(A) P_f D_f,   in particular  P_f^B = D_f P_f D_f,  B P_f^B = D_f A P_f D_f.

*Proof.* Let theta be a root of f, psi = (x - theta) psi_theta(x), eps = psi_theta /
psi_theta(theta), a polynomial over Q(theta). E = eps(A) P_U and F = eps(B) P_U are the
orthogonal projections on the theta-eigenlines of A and B inside U (A, B symmetric on U,
theta simple in psi_A = psi_B). They are real symmetric of rank one, so
E(u,v)^2 = E(u,u) E(v,v), the same for F, and diag E = diag F by Claim 1(d). Write E = x x^T,
F = y y^T with unit vectors; then y_v = s_v x_v with s_v = +-1 (free where x_v = 0), so
F = D E D, D = diag(s). **Galois step:** E and F have entries in Q(theta) and D is rational.
For another root theta' of f apply the field isomorphism Q(theta) -> Q(theta') entrywise to
F = D E D: it carries E, F to the projections E', F' for theta' (they are the same
polynomial expressions with theta replaced), so F' = D E' D with the same D. Sum
p(theta') F' over the roots of f. QED

The step "equal diagonal implies equal up to a sign matrix" is where symmetry does the work:
a non-symmetric rank-one idempotent x y^T with prescribed diagonal is fixed only up to a
diagonal torus, not up to signs.

### Corollary S1 (normal form, psi squarefree)

If every root of psi is simple, with irreducible factors f_1..f_r:

    B = A P_W + sum_i D_i (A P_i) D_i,    Delta_uv = -2 * sum over i with s_i(u) != s_i(v) of (A P_i)_uv,

and sum_i D_i P_i D_i = P_U. So an aligned hypomorph is determined by G and the r sign
vectors: at most 2^{(n-1) r} candidates, each an explicit rational matrix that must be 0/1.
(Test: the 7-vertex graph in the script, corank 4, psi = (x-1)(x+1)(x^2+2x-1), B = swap of
two similar vertices; the formula reproduces B with D = I on the linear factors and a
non-trivial D on the quadratic one.)

### Corollary S2 (irreducible non-main polynomial: a cut and a reflection)

Let psi be irreducible over Q, D the sign matrix, V+ and V- its sign classes,
A_in = (A + DAD)/2, A_cross = (A - DAD)/2, R = 2P_W - I. Then
(i) D commutes with P_W and P_U; the indicator of V+ lies in W; W and U split as
W+ + W-, U+ + U- along the cut; A_in and A_cross each preserve W and U.
(ii) **B = A_in + R A_cross = Q A Q**, Q = identity on V+ and the reflection of R^{V-} fixing
W- on V-. H keeps all edges inside the two sides; the cross neighbourhoods are reflected
through the walk module. Same-side pairs have (B^k)_uv = (A^k)_uv for all k.
(iii) Delta = -2 P_U A_cross, and Delta = 0 unless U+ and U- are both non-zero (so c >= 2).
(iv) For a cross pair with Delta_uv != 0: (A P_W)_uv = 1/2. For u in V+ with cross
neighbourhood a: 2 P_U a = 1_X - 1_Y with X inside a, Y disjoint from a, |X| = |Y|.

*Proof.* For f = psi, P_f = P_f^B = P_U, so P_U = D P_U D. Then D1 lies in W, DW = W, and A,
DAD preserve W. B = A P_W + DAD P_U = A_in(P_W + P_U) + A_cross(P_W - P_U). A_cross commutes
with P_W. (iii) P_U A_cross maps R^{V-} into U+ and R^{V+} into U-, and equals A_cross P_U.
(iv) P_U is block diagonal for the cut, so for a cross pair Delta_uv = -2 (A P_U)_uv, and
A_uv = (A P_W)_uv + (A P_U)_uv. If Delta_uv = -1 then A_uv = 1, (A P_U)_uv = 1/2; if
Delta_uv = +1 then A_uv = 0, (A P_U)_uv = -1/2; both give (A P_W)_uv = 1/2. The vector
R a = a - 2 P_U a is the 0/1 cross neighbourhood of u in H, with the same sum as a (1 in W). QED

Classical Godsil-McKay switching is the case W- = span(1). The fleet's matching twist
(`found_matching_twist_normal_form`) is the case R = a permutation tau.

### Corollary S3 (a class, modulo Tutte; closed-route type, recorded for completeness)

If psi is irreducible over Q and W contains no 0/1 vector other than 0 and 1 (weaker: no
bipartition whose sign matrix commutes with P_W with U meeting both coordinate subspaces),
then every aligned hypomorph equals G, so G is reconstructible. c <= 1 is Godsil-McKay 1981.
I exhibit no graph with c >= 2 in this class (no search allowed); whether it meets the leaf
is unknown.

### Proposition S4 (integrality gives H1)

In Corollary S2 let Lambda = {x in Z^V : R x in Z^V}. Lambda contains W meet Z^V and the
columns of A_cross, and is stable under A_in, A_cross, D. If Lambda = Z^V, then R is an
integral orthogonal matrix fixing 1, hence the permutation matrix of an involution tau; tau
commutes with A_in and A_cross, so it is an automorphism, and every vector of U (in particular
every vector of the leaf's lattice) is tau-antisymmetric: an integral-H1 involution.
So **in D-noH1 with psi irreducible, a non-trivial aligned hypomorph forces Lambda to be a
proper sublattice**: the reflection through the walk module has a denominator that the
lattice generated by walk vectors and cross neighbourhoods under A_in, A_cross never sees.

*Proof.* R A_cross = B_cross is integral; R commutes with A_in, A_cross, D. An orthogonal
integer matrix is a signed permutation; R1 = 1 removes the signs; R^2 = I. QED

## 4. The questions of the brief, answered

1. **Invariants of a hypomorph.** Known ones hold with equality after alignment, not only up
   to an orthogonal map: equal walk matrix, equal diagonal of every spectral idempotent,
   equal projection of 1 on every eigenspace, rooted generalized cospectrality at every vertex,
   Seidel and all A + yJ spectra (Claim 1). New: Theorem S (off-diagonal entries of the simple
   non-main idempotents up to a Galois-constant sign vector). Laplacian polynomial: said to be
   in Tutte 1979, **UNVERIFIED**, and not derivable from Claim 1.
2. **Small module and positivity.** Module: Claim 2, and finitely many explicit candidates
   under Corollary S1. Positivity: under Corollary S2 it gives only, for cross pairs,
   ((A + A^2) P_W)_uv >= 1 + |((A + A^2) P_U)_uv|. I found no argument from the positivity
   of A^2 + A or of the complement that removes a candidate. Section 5 shows none exists at
   this level of information.
3. **A full theorem.** "Controllable implies reconstructible" is Godsil-McKay 1981 given
   Tutte, and the corank <= 1 version is checked here. Beyond it: Corollary S3 (irreducible
   and cut-indecomposable). D2 plays no role in either. Not obtained: any theorem that uses
   D2 together with a spectral hypothesis.

## 5. Explicit obstruction (where the method stops)

Let X = Shrikhande graph minus a vertex v, Y = 4x4 rook graph minus a vertex v' (n = 15,
non-regular, both diameters 2; `options_algebraic.md` F1 places both in `diam2_impure`). Take
any bijection X -> Y sending neighbours of v to neighbours of v'. By hand (walk-regularity of
strongly regular graphs and the card formula R_uu' - R_uv R_vu'/R_vv): X and Y are cospectral
with cospectral complements, have equal walk matrices, equal diagonals of all powers, hence
all of Claim 1 except the card isomorphisms; the pair profile multiset of r35 Theorem 10 is
equal (it depends only on the parameters and on e(N(v)) = 6 in both); both satisfy the
diameter-2 positivity. They are not isomorphic (neighbourhoods C6 versus 2K3 survive at
vertices far from v). They are not hypomorphic. So **no argument that uses only Claim 1,
Theorem 10 and the positivity of A^2 + A and its complement can force Delta = 0 or an
isomorphism**; card isomorphisms beyond characteristic polynomials must enter. Their non-main
eigenvalues have multiplicity >= 2, exactly the case Theorem S does not reach: there only
diag E_theta = diag F_theta is known, for projections of rank >= 2. This agrees with the r35
Shrikhande control. (Hand derivation, not computed this round.)

## 6. Sanity tests

- **Symmetric 0/1 adjacency.** Symmetry: Tutte; the square root in Claim 1(c); rank-one
  symmetric idempotents in Theorem S. 0/1: only Corollary S2(iv) and Proposition S4. Theorem S
  holds for hypomorphic rational symmetric matrices, i.e. edge-weighted graphs (He's setting),
  where reconstruction is open, so Theorem S alone cannot be expected to finish.
- **Stockmeyer's tournaments.** The matrix is not symmetric: Claim 1(a) fails (repo note
  `algebraic_methods.md` A11, not re-verified), and even with equal idempotent diagonals a
  rank-one idempotent x y^T is fixed only up to a diagonal torus over Q(theta), so there is no
  sign vector and no finite normal form.
- **Kocay's 3-uniform hypergraphs.** There is no symmetric matrix whose principal submatrices
  are the matrices of the cards (codegrees change when a vertex is deleted), so Claim 1 has no
  analogue.
- **Not an almost-every-graph statement.** Almost every graph is controllable (c = 0), where
  everything here is void. Theorem S speaks about c >= 2 with simple non-main spectrum, a
  structured non-generic family (for instance many graphs whose symmetry is an elementary
  abelian 2-group), and uses no probability.

## 7. What remains, exactly

- **(T)** Tutte's determinant theorem is assumed throughout Theorem S (for the constant term
  of phi; all other coefficients follow from the cards).
- **(M)** A non-main eigenvalue of non-main multiplicity >= 2. Missing statement: for aligned
  hypomorphs, F_theta = D E_theta D up to an orthogonal map of the eigenspace commuting with
  the card data. Section 5 shows this needs card isomorphisms.
- **(WS) walk-reflection switch.** For psi irreducible: *if Q A Q (Q = identity on V+,
  reflection fixing W- on V-) is a 0/1 matrix aligned-hypomorphic to A, then it is isomorphic
  to G.* For R a permutation this is lemma ML / `CardOrbitwiseOn` of rounds 40-41. So on the
  part of D-noH1 with simple non-main spectrum the open problem has the same form as in
  D-cyc; the two leaves are not different in kind there.
- **Unclear:** whether D-noH1 contains any graph with simple non-main spectrum, and whether
  the class of Corollary S3 is non-empty for c >= 2.

## 8. Continuation

1. Lean candidates, Tutte-free form: state Theorem S with hypothesis "diag(A^k) = diag(B^k)
   for all k" (a hypothesis, not a deck fact, until Tutte is formalised); Corollary S2 then is
   linear algebra over Q. First obligation: for symmetric rational A, B agreeing on a common
   invariant W with irreducible complementary polynomial and equal diagonals of all powers,
   there is a sign matrix D with B = A P_W + D A P_U D. Mathlib needs: spectral projections as
   polynomial expressions, `IntermediateField`/`AdjoinRoot` conjugation. Cost high (my guess
   800+ lines); value: a kernel-checkable reduction of "D-noH1 with irreducible psi" to (WS).
2. Mathematics: attack (WS) and ML together, with R a rational reflection. The new handle is
   Proposition S4: study the lattice Lambda and the level of R; a Wang-style argument (level
   divides an invariant factor of a walk-type matrix built from A_in, A_cross, D) could force
   R integral, i.e. force H1, on an arithmetic class.
3. Do not pursue: Corollary S3 and Claim 2 as classes (closed route), further vertexwise ties.
