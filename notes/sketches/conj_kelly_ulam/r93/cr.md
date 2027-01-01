# r93 cr: CR(L) on the H1 leaves — an exact obstruction, and what is left of the route

Thinker handoff, 2027-01-01. Nothing here is checked. Marks: [local] compiles in Scratch (whole proof, no hole),
[stmt] a Lean definition that elaborates and is not a theorem, [paper] argument of this session, [check] exact-arithmetic
identity or encoding test, [cited] literature (UNVERIFIED). Setting and notation of `r92/h1.md` §0 and `r92/mwk.md` §6, §9.

## 0. Verdict

- **CR(L) as stated in `r92/mwk.md` §9 (every rational μ, powers of the walk value only) is false** [local]. It fails on
  every integral-H1 graph with two main eigenvalues and enough pairs of distinct degrees, for a reason of one line: the
  divided-difference weights on the degrees give a product measure that satisfies the whole hypothesis. Explicit witness
  `W20` (n = 20, both diameters ≤ 2, a triangle of matching blocks): `cr3_fails_W20` [local].
- The statement cannot be repaired by the large-t order, by leading terms or by degree classes (ideas 1 and 3): on the
  witnesses the walk curve is `g_j(t) = a(t) + b(t)·d_j`, every order in 1/t gives the same equations, and the whole
  all-t system is classical Kelly counting of the cycle with pendant leaves.
- No strict improvement of the dense-twist bound T3 was obtained. In the worst case (s = p, f = 0, complete links) a pinned
  link has no budget left for a second letter, so the row arguments of Rutz §4 do not start.
- What survives is not a statement about the curve `t ↦ g(t)`. It is either (a) the old naming statement with the
  weighted tree-profile algebra (`ProfileFast` [stmt], truth unknown, useless for long Q-girth), or (b) a statement that
  uses that μ has entries in {0, ±1} and comes from the two signings B, B^Q. (b) is a three-dimensional
  Prouhet–Tarry–Escott problem; no tool here reaches it.
- Recommendation: stop CR(L) as a G-only lemma.

## 1. The obstruction

**Integral H1 says nothing about walks when degree classes are orbits.** `h1_of_degree_classes` [local]: if every degree
class is contained in one τ-orbit, the annihilator clause of the frozen H1 statements holds (the conclusion of the clause is
one of its own hypotheses, the degree-class sum at j = deg x). So the H1 leaves contain graphs whose walk space 𝒦 is as small
as two-dimensional. In general `Fix(τ) = 𝒦 + span{1_{d=c}}` gives: a degree class contains at most r − 1 orbits
(r = dim 𝒦), and r + D ≥ p + f + 2 [paper].

**Two main eigenvalues.** If `A d = α d + β 1` then `x(t) = ((t − α) + d)/(t² − αt − β)` for t ≥ n (`walk_affine` [local];
uniqueness from diagonal dominance, the case t² − αt − β = 0 treated separately). Every monomial `∏ g(j_m)^{e_m}` is then a
polynomial of degree e_m in the degree d(j_m), for every t.

**`cr_powers_obstruction` [local].** G on V with `A d = α d + β 1`, S a set of vertices with pairwise distinct degrees,
`|V| ≤ L·(|S| − 1)`. Put `w_i = 1/∏_{j∈S, j≠i}(d_i − d_j)` on S and 0 elsewhere, `μ(j) = ∏_m w(j_m)`. Then μ is nonzero on
every L-tuple from S, and for every real t ≥ |V|, every solution x of the walk equation and every e with e_m ≥ 1,
Σe < |V|: `Σ_j μ(j) ∏_m x(j_m)^{e_m} = 0`.
Proof: Σe < |V| ≤ L(|S| − 1) gives a position with e_m ≤ |S| − 2; the sum factorises over positions (`rank_one`);
`Σ_i w_i (a + b d_i)^e` is the coefficient of X^{|S|−1} of a polynomial of degree e (`moment_zero`, from Mathlib
`Lagrange.coeff_eq_sum`). For L = 3 and S = one vertex per pair the condition is p ≥ f + 3.

**Witness W20** [local + check]. Vertices 2j + a (pair j < 10, sheet a < 2), τ the sheet swap, quotient matrix (2 = complete
block, 1 = matching block or inner edge, 0 = empty):

```
0000000112  0000101012  0000102120  0001021201  0110020121
0002202210  0121020112  1012121012  1120211112  2201102221
```

crossed matchings (0,7) (0,8) (1,4) (3,6) (4,7) (4,9) (5,8), the other matchings parallel. Pairs have degrees 4, …, 13;
`A d = 7d + 21`; the pairs 2, 4, 7 are joined pairwise by matchings. In Lean: `h1_W20` (the H1 clause, verbatim),
`two_main20`, `aut20`, `matching_triangle20`, and

```lean
theorem cr3_fails_W20 : ∃ μ : (Fin 3 → Fin 20) → ℝ, μ ![4, 8, 14] ≠ 0 ∧
    ∀ (t : ℝ) (x : Fin 20 → ℝ), (20 : ℝ) ≤ t → WalkSol t W20 x →
      ∀ e : Fin 3 → ℕ, (∀ m, 1 ≤ e m) → ∑ m, e m < 20 →
        ∑ j : Fin 3 → Fin 20, μ j * ∏ m, x (j m) ^ e m = 0
```

(μ takes rational values.) Exact check in `cr_witness.py`: τ automorphism, degree classes, `A d = 7d + 21`, x(t)
symbolically, **diam(W20) ≤ 2 and diam of the complement ≤ 2** (this last fact is not in Lean). I did not test W20 against
the negated clauses of the leaf. A second witness W16 (degrees 1, …, 8, `A d = 5d + 3`, triangle on the pairs 1, 5, 6) is in
the same script; it has end vertices.
How found: the quotient matrix is an integer program once the degrees and α, β are fixed (row sums d_i, weighted row sums
αd_i + β, entries ≤ 2, diagonal ≤ 1). Exhaustive for p ≤ 7 without fixed points: no example with a matching triangle; first
ones at p = 8, 10, 11. This was a search for a witness against a candidate lemma, not for the conjecture.

**Longer cycles.** The same μ works whenever n ≤ L(p − 1). With any choice of letters from the tree-profile algebra the
product measure still works for L > (n − 1)/2 when 𝒦 restricted to the pairs is not everything, and for L > (n − 1)/3 when
r < (p + 1)/3 [paper: the letters of cost ≤ 2 span at most 3r − 1 dimensions]. So **no form of CR(L) with arbitrary μ holds
for all L ≤ p**; h1.md's remark that the dimension count fails for long cycles is an exact failure.

## 2. Where the statement is degenerate [paper]

- `g(t) = Σ_λ π_λ/(t − λ)` over the r main eigenvalues. `g(t)^{e_1} ⊗ ⋯ ⊗ g(t)^{e_L}` is a form of multidegree e in the points
  π(j) ∈ ℚ^r, evaluated on a rational normal curve of forms. The all-t span is bounded by the Hilbert function of the point
  configuration {π(j)}. A product measure w^{⊗L} is in the kernel iff `w ⊥ g(t)^e` for all t and all e ≤ ⌊(n − 1)/L⌋.
- r = 2 (points on a line): the all-t system for triangles is exactly `ν ⊥ {1, e_1, e_2, e_3}·Sym_{≤ n−4}(d_i, d_j, d_k)`
  (translation invariance of polynomials of bounded degree). The t-variation adds three degrees in special directions and
  nothing else; indicators need degree 3(p − 1) on ordered triples and 3(p − 3) on 3-subsets (Schur basis in the
  3 × (p − 3) box), so the kernel on 3-subsets is about 1/6 of the space for large p, as h1.md §3 counted for one t. Powers-only WK is then classical Kelly counting of the triangle
  with pendant leaves, plus those three degrees.
- r large is the good case: already `w ⊥ g(t)` for all t means `w ⊥ 𝒦`. Explicit all-n family with r = p: the signed double
  covers of the looped half graph H_p (i ~ j iff i + j ≥ p + 1; degrees 1, …, p, so integral H1 by `h1_of_degree_classes`;
  M_τ is a threshold graph, hence chordal, so every non-cut Q has Q-girth 3). Its walk curve is trigonometric: with
  t = 1/(2 sin(θ/2)), ζ = e^{iθ/2}, `g_i ∝ ζ^{2i} + i·ζ^{2p+1−2i}` [check, numeric]. Vacuity test (rank mod a prime,
  `halfgraph_rank.py`): p = 4, 5, 6 reach rank p³ with two parameters. So CR(3) is not false for a structural reason that
  is visible in every dense family; it is false exactly where the curve is degenerate, and H1 does not exclude that.

## 3. The five ideas, tested

1. **Large t as an ordering.** On W20 the order is the degree order for every t, no two pairs share a degree, so there is
   no later order at which anything separates. Rutz's Lemma 3.1 and his Sections 8–10 need a degree class with two
   different walk rows; here a degree class is one orbit. The link of a pinned pair is a signed symmetric matrix λ with
   `(x^a)ᵀ λ (x^b) = 0` for a, b ≥ 1, a + b ≤ n − 1 − s, which is Rutz's relation (3) with budget n − 1 − s on at most
   s − 1 nodes. The sign-change test gives `p' := min{b : λ x^b ≠ 0} ≥ n − s − m` (m = link degree) and each non-zero row
   has at least p' entries of one sign (Newton with zero padding; rows are balanced once p' ≥ 2, by the leading term in
   1/t). For s = p, f = 0, m = p − 1 this is p' ≥ 1: nothing. Where n − s − m is large the bound is
   `N_i ≥ m(n − s − m)/2`, which equals T3 at the worst corner. No strict improvement.
2. **Entry bounds.** Necessary: the obstruction has entries `∏ 1/P'(d_j)`, far from {0, ±1}, and it is not
   supported on distinct triples. On W20 the kernel of the all-t system on symmetric measures on 3-subsets has
   dimension 2 out of 120 [check, `w20_kernel.py`], so a matrix-type measure would have to lie in a plane (count only). For large p the kernel is 1/6 of the space, the matrix-type measures are 2^{O(p²)}
   points, the equations number about p³/7: heavily overdetermined, which suggests the matrix form is true and gives no
   proof. Cayley–Hamilton (T1, T2 for every L) adds, at order 1/t², for each eigenvalue λ ≠ 0 of B the two ties
   `tr(D P_λ D P_λ)` and `Σ_{μ≠λ} μ·tr(D P_λ D P_μ)/(λ − μ)` (D = diag d, P_λ the eigenprojections of B, respectively of
   B^Q; residues of `tr(D·B(z − B)⁻¹·D·B(z − B)⁻¹)`): finitely many scalar ties of the same kind, not the single
   transition strengths [paper, no check run].
3. **Leading terms and degree classes.** Exact form of the all-t system below the budget: with
   `Y_j = ε⁻¹ log(t g_j) = d_j + κ_2(j) ε + ⋯` (ε = 1/t, κ_2 = ℓ − d²/2), for all a ∈ ℕ^L (zeros allowed):
   `Σ_j μ(j) ∏_m Y(j_m)^{a_m} ≡ 0 mod ε^{n − L − |a|}` (the coefficient of ε^K in the original identity is a polynomial
   of degree K in e that vanishes on the simplex of admissible e, hence identically for K ≤ n − 1 − L). So a monomial of
   degree D is known to precision n − L − D: degree is traded against order, and a position may be unweighted at the
   price of truncation. Order 0 is classical Kelly with pendant leaves. A cluster that separates at depth h pays h per
   unit of degree; this reproduces the adaptive naming bound and nothing more. On the half-graph family κ_k has degree k
   in d and every order stays inside degree ≤ n − 1 − L: there the rank comes only from the orders K ≥ n − L.
4. **Beyond cycles.** Pendant weighted trees are the one thing that changes the picture: on W20 the tree-profile algebra
   at one t has dimensions 1, 2, 4, 8, 10 at costs 0, …, 4 [check, `profile_growth.py`], so every pair is named at cost 5
   and a triangle at 15 ≤ 19. With tree letters W20 has no surviving twist of Q-girth 3 [paper, on the hom form of WK,
   cited]. Generic growth is doubling (1, x, x², Ax², …); on the half graph it is 1, 2, 4, 7, 11, 16. The growth is at
   least one per unit of cost until saturation [paper: if 𝒫_{c+1} = 𝒫_c then 𝒫_c is closed under multiplication by x, and
   x is injective on orbits]. Chords: a shortest Q-odd cycle has none.
5. **Leaf conjuncts.** Diameter ≤ 2 both ways does not help: W20 has it. H1 itself does not help: it holds for a reason
   that ignores 𝒦. Negated classes: not examined, none is known to bound the profile cost.

## 4. What is left [stmt + paper]

```lean
def Prof (G : SimpleGraph V) (x : V → ℝ) (c : ℕ) (f : V → ℝ) : Prop :=   -- least family: 1 at cost 0, linear, monotone,
  ∀ P : ℕ → (V → ℝ) → Prop, …                                            -- f ↦ x f and f ↦ A (x f) at cost +1, products add
def ProfileFast (G : SimpleGraph V) (τ : V ≃ V) (L : ℕ) : Prop :=
  ∀ (t : ℝ) (x : V → ℝ), (Fintype.card V : ℝ) ≤ t → WalkSol t G x →
    ∃ c : ℕ, L * (c + 1) < Fintype.card V ∧
      ∀ i : V, ∃ f : V → ℝ, Prof G x c f ∧ ∀ j, x j * f j = if j = i ∨ j = τ i then 1 else 0
```

WK in hom form with tree letters + `ProfileFast G τ ℓ` ⇒ no aligned twist of Q-girth ℓ [paper: every traversal is named].
This is the naming statement of rounds 60–66 with the cheaper weighted letters; it is G-only and a side class unless its
complement is consumed. Its complement is the class of profile-slow graphs (`dim x𝒫_c < p` up to c ≈ n/ℓ); slope exactly
one means `A x^k ∈ Poly_{≤k}(x)`, the situation Rutz's Lemma 3.1 forbids when a degree repeats across walk classes. I know
no profile-slow integral-H1 graph with a matching triangle and no proof that none exists. For ℓ of order p/log p and above the
statement cannot hold in any graph (the number of tree letters of cost c is exponential in c, not more).

**Restatement check.** The obstruction is G-only; it does not mention K. `ProfileFast` is G-only and is not K ≅ G. The
matrix form ("for non-cut Q the measure of Q-odd ℓ-cycles violates a budgeted identity") is WDX of h1.md with a budget; it
is necessary for K ≇ G to be detected by cycles with trees and is not known to be equivalent to it.

## 5. Lean and checks

`lean/Recon/Scratch/r93_cr/cr.lean` (400 lines; imports `Mathlib`, `Recon.Basic`; gitignored, not archived in notes).
`cd lean && lake env lean Recon/Scratch/r93_cr/cr.lean`: exit 0, no warning, whole proofs; `#print axioms` gives
[propext, Classical.choice, Quot.sound] for `cr_powers_obstruction`, `h1_of_degree_classes`, `h1_W20`, `cr3_fails_W20`,
`matching_triangle20`. Proved: `kernel_trivial`, `sum_ad_affine`, `walk_affine`, `moment_zero`, `rank_one`,
`cr_powers_obstruction`, `h1_of_degree_classes`, the W20 block. Statements only: `Prof`, `ProfileFast`.

```lean
theorem cr_powers_obstruction (G : SimpleGraph V) {α β : ℝ}
    (h2 : ∀ i, ∑ j, ad G i j * dg G j = α * dg G i + β)
    (S : Finset V) (hinj : Set.InjOn (dg G) S) (L : ℕ) (hL : Fintype.card V ≤ L * (S.card - 1)) :
    ∃ μ : (Fin L → V) → ℝ, (∀ j : Fin L → V, (∀ m, j m ∈ S) → μ j ≠ 0) ∧
      ∀ (t : ℝ) (x : V → ℝ), (Fintype.card V : ℝ) ≤ t → WalkSol t G x →
        ∀ e : Fin L → ℕ, (∀ m, 1 ≤ e m) → ∑ m, e m < Fintype.card V →
          ∑ j : Fin L → V, μ j * ∏ m, x (j m) ^ e m = 0
theorem h1_of_degree_classes {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (hdeg : ∀ x, (G.neighborSet (τ x)).ncard = (G.neighborSet x).ncard)
    (hcls : ∀ x y, (G.neighborSet y).ncard = (G.neighborSet x).ncard → y = x ∨ y = τ x) :
    <the annihilator clause of the frozen H1 statements, verbatim>
```

Scripts in the same directory: `cr_witness.py` (W16, W20, exact), `profile_growth.py` (exact ranks at one t),
`halfgraph_rank.py` and `w20_kernel.py` (rank mod a prime). Not in Lean: the diameters of W20, the jet form of §3.3, everything in §4.

## 6. Next obligation and odds

**Formal, if WK is to be used on H1 at all:** the hom form of the checked `kelly_weighted_counts` for a cycle with tree
letters — for hypomorphic G, K on Fin n, real t ≥ n, walk solutions x, y, and a list of profile terms P_1, …, P_L of total
cost c with L + c < n: `trace(∏_m diagonal(x·P_m(G, x))·A_G) = trace(∏_m diagonal(y·P_m(K, y))·A_K)` (`WKCycTarget` of h1.md §6
is the case of trivial trees). Consumer: the naming class above.
**Mathematical:** either an integral-H1 graph with a matching triangle and `¬ ProfileFast G τ 3` (then the G-only route is
dead for triangles too), or a proof of the matrix form for triangles in the two-eigenvalue world, where it is a fixed-node
problem: a {0, ±1} measure on the Q-odd triangles of a signed graph, orthogonal to `{1, e_1, e_2, e_3}·Sym_{≤ n−4}` at the
integer nodes d_j.

Odds. CR(3) as stated: false (W20, local compile). CR(3) with tree letters and arbitrary μ (`ProfileFast` at L = 3) for
every integral-H1 graph: true 35%, provable with present tools 3%. Matrix form for triangles: true 90%, provable 3%.
CR(L) for all L ≤ p with arbitrary μ, in any choice of letters: false. Closing an H1 leaf by this route: 1%.
