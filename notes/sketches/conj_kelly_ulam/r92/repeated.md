# r92: the weighted Kelly method when walk rows repeat

Status: sketch plus local compiles. Nothing here is checked. Input treated as usable:
preprint Lemma 2.1, Lemma 2.2 (with its homomorphism remark) and (5); written WK below.
Tags: [local] compiles in Scratch, [paper] argument below, [stmt] statement only, [cited].

Setting. G, K aligned hypomorphs on V, n = |V|, A, A' adjacency matrices, M = A − A',
x the common walk series, walk classes C_1..C_r with values ξ_1..ξ_r (distinct, nonzero),
μ = largest class size. Fold: M̄_{kl} = Σ_{i∈C_k, j∈C_l} M_ij (block-block sums),
(M 1_C)_i (row-block sums).

## Lean artifacts

Files (compile: `cd lean && lake env lean Recon/Scratch/r92_rep/<f>.lean`, exit 0, axioms
`propext, Classical.choice, Quot.sound`, whole proofs, no placeholders):

- `lean/Recon/Scratch/r92_rep/anti.lean` [local]
  - `path3_pert`: for symmetric A, x_a = x_a', A − A' = δ sᵀ + s δᵀ (δ = e_a − e_a'),
    `path3 A' = path3 A − x_a (σ_f g_e + σ_e g_f − 2 σ_e σ_f)` with σ_e = Σ s_k x_k^e,
    g_e = (A x^e)_a − (A x^e)_a'. `path3 A x e f = Σ x_i^e A_ij x_j A_jk x_k^f`.
  - `vand` (Vandermonde on a finset), `exists_moment_ne` (Newton: two disjoint equal-size sets
    with distinct nodes differ in a power sum of degree ≤ their size; char 0).
  - `one_pair_anti` (field form) and
    `one_pair_anti_graph [Field F] [CharZero F] (G K : SimpleGraph V) (x : V → F) (a a' : V)`:
    hypotheses `a ≠ a'`, `x a = x a' ≠ 0`, x injective off {a,a'}, `hrest` (G, K agree off the
    pair), `hpair` (G.Adj a a' ↔ K.Adj a a'), `hfold` (each k ∉ {a,a'} has as many neighbours
    in {a,a'} in G as in K), `hdegK`, `hdeg` (degree of a equal in G and K, and equal to that of
    a' in G), `hpath : ∀ e f ≥ 1, e + f + 2 ≤ |V| → path3 (adF F G) x e f = path3 (adF F K) x e f`.
    Conclusion: `(∀ i j, K.Adj i j ↔ G.Adj i j) ∨ (∀ i j, K.Adj i j ↔ G.Adj (swap a a' i) (swap a a' j))`.
- `lean/Recon/Scratch/r92_rep/twist.lean` [local]
  - `twist_form`: symmetric integer M, zero diagonal, zero sums over the orbits of τ in every
    row ⇒ M_{i,τj} = −M_ij, M_{τi,τj} = M_ij, M vanishes on fixed vertices and inside orbits.
  - `invariant_of_equitable`, `twist_of_common_equitable (G K) (τ)`: if every vertex has equal
    G- and K-neighbour counts in each τ-orbit and G is equitable for the τ-orbits, then τ
    preserves adjacency in G and in K, and every changed pair i j has τ i ≠ i, τ j ≠ j,
    j ≠ τ i and `G.Adj i (τ j) ↔ K.Adj i j` (crossing matchings between orbits of size two).

Non-vacuity: K = G with a, a' interchanged satisfies all hypotheses of `one_pair_anti_graph`;
without `hpath` the conclusion fails (partial swap), so `hpath` is consumed.

## 1. What single edges see [paper]

Every one-edge identity depends on M only through M̄: (xᵃ)ᵀ M xᵇ = Σ M̄_{kl} ξ_kᵃ ξ_lᵇ, and
U_{K2}(t,c)(G) − U_{K2}(t,c)(K) = Σ_{k,l} M̄_{kl} / ((ζ_k + c)(ζ_l + c)), ζ = 1/ξ.
Forced, for all n and all multiplicities:

- (D) M̄_{kk} = 0 for every walk class (double pole at c = −ζ_k): G and K have the same number
  of edges inside each walk class. For a class {a, a'} of size two: M_{aa'} = 0.
- (S) Σ_{l≠k} M̄_{kl} / (ξ_k − ξ_l) = 0 for every k (simple pole, with M̄ 1 = 0).
- (Pw) Σ M̄_{kl} ξ_kᵃ ξ_lᵇ = 0 for a + b < n.
- (BR) If r ≤ (n+1)/2 then M̄ = 0 (tensor Vandermonde needs a, b ≤ r − 1).

Not forced, not visible: the row-block sums M 1_C. They are not even a consequence of
K ≅ G (at one repeated pair, K = G with a, a' interchanged has M 1_{\{k\}} ≠ 0 at rows a, a').
Restatement check: M̄ = 0 follows from K ≅ G (an isomorphism preserves x, hence classes), so
(BR) is a necessary condition of the conjecture, not a restatement; in the discrete case it is
the preprint's theorem. H1 twists satisfy M̄ = 0 with K ≅ G undecided.
Tournaments: M is antisymmetric, so (D) is empty; none of (S), (Pw) is available because
Lemma 2.1 (f_i² = p_i q − q_i p) and the "by symmetry" step of Lemma 2.2 need A = Aᵀ.

## 2. Common profiles [paper]

𝒫_c = Q(t)-span of common profiles of cost ≤ c; π_c = partition by equality of all U ∈ 𝒫_c
(coarsest partition cost c can see; π_1 = walk classes, since the only cost-≤1 profiles are
polynomials of degree ≤ 1 in x).

- **Multiset lemma.** For any profile U of cost c (common or not) and r + c·μ ≤ n − 1, the
  multisets {U^G_i : i ∈ C} and {U^K_i : i ∈ C} agree on every walk class C. Proof:
  Σ_i x_i^j (U_i)^b is an unrooted weighted homomorphism count of cost j + bc; Vandermonde in j
  (r values), Newton in b (≤ μ). This is the extension of Lemma 2.1 to profiles: cheap profiles
  are common up to a class-preserving permutation.
- **Profile-discrete theorem (G-only hypothesis).** If some profile U of cost c is injective
  on every walk class of G and r + c(μ − 1) < n/2, then G is reconstructible. Proof: the
  multiset lemma gives a unique class-preserving ψ with U^K∘ψ = U^G; K* = ψ*K has the same
  unrooted counts and the same x, so (5) holds for (G, K*) with U common; Lagrange indicators
  in (x, U) cost (r − 1) + c(μ − 1), and (5) gives x_i x_j M*_ij = 0.
- What c can be: c < (n/2 − r)/(μ − 1). This needs r < n/2, so it never reaches the preprint's
  regime (r = n) and misses the pair regime (μ = 2, r ≥ n/2) by c + 1 + (r − n/2). Non-vacuity
  of the class is not verified.
- Steps of the preprint with x replaced by a cost-c profile U: (2) survives; power identities
  survive with ⌊(n − 3)/c⌋ moments instead of n − 1; the pole identity in (3) is lost (the
  generating function in c exists only for x; with one factor U it holds up to at most c + 1
  unknown top coefficients, detail UNVERIFIED); (4) then needs m ≤ (n − 3)/c, so Sections 4–10 do not start for c ≥ 2.
- Restatement check: the theorem is not a restatement; its hypothesis is G-only.
  Tournaments: it must fail (Stockmeyer) and does at WK, as in item 1.

## 3. Exactly one repeated pair {a, a'}

Write P for the transposition, M = M_s + (δ sᵀ + s δᵀ), M_s = (M + PMP)/2, s = off-pair part
of (M e_a − M e_a')/2. M̄ = 0 ⇔ M_s = 0. Single edges see only M_s.

- **Closed: the antisymmetric part.** If M_s = 0 then K = G or K = PGP, so K ≅ G.
  [local] `one_pair_anti_graph`, given `hpath` (WK for the path with exponents (e,1,f)) and
  `hpair` (item 1 (D)). Mechanism: the path identity gives σ_f g_e + σ_e g_f = 2σ_e σ_f; Newton
  gives p ≤ |T|/2 with σ_p ≠ 0; then g = σ through degree n − 2 − p, and Vandermonde kills
  A'_{ak} − A_{a'k}. No profile separating a from a' is needed.
- **Open, exactly (BR1):** for aligned hypomorphs with exactly one repeated walk pair,
  A_kl = A'_kl for k, l ∉ {a,a'} and A_ak + A_a'k = A'_ak + A'_a'k for k ∉ {a,a'}.
  Restatement check: given WK and the closed part, BR1 ⇔ K ≅ G on this class, so BR1 is the
  one-pair case itself minus the antisymmetric escape; it is the statement a rerun of
  Sections 2–10 on n − 1 nodes would prove. Changes in that rerun: one node of weight two
  (entries of M̄ up to ±2), and every star/path identity gains the term
  x_a(σ_e g_f + σ_f g_e − 2σ_e σ_f). First-order fact [paper]: if the first antisymmetric defect
  comes before the first symmetric one, replacing K by PKP removes it, so one may assume the
  first defect M xᵖ has a nonzero symmetric part.
- Tournaments: `dt_mv_symm` (A symmetric) and the WK input both fail.

Several pairs [paper, budget-bound, not claimed in general]: with all classes of size ≤ 2,
ρ pairs and M̄ = 0, the same path identity with middle exponent j = 1..ρ separates the pairs at
cost ρ and gives, when 2p_α + ρ ≤ n − 1 and enough moments remain, a set S of pairs such that
K with the pairs of S swapped has zero row-block sums, hence (`twist_form`) is a crossing-matching
twist of G. For ρ ≈ n/2 the budget fails by about the cost of the separation.

## 4. The irreducible obstruction

- [paper] If Γ ≤ Aut(G) ∩ Aut(K) (same vertex set), every profile of G and of K is Γ-invariant,
  at every cost. (5) then sees only the Γ-invariant part of M. If the row-block sums over
  Γ-orbits vanish, every instance of (5) is 0 = 0: the method has no foothold and never gets one.
- [local] With cells of size ≤ 2 the converse holds at tree level: zero row-block sums and an
  equitable G give τ ∈ Aut(G) ∩ Aut(K) and K = G with crossed matchings
  (`twist_of_common_equitable`). Tree profiles are all common iff colour-refinement colours
  agree vertexwise, and then their identities hold for any two graphs with a common equitable
  partition and quotient (trivial reason: fractional isomorphism).
- [paper] The frozen integral-H1 clause is equivalent to: τ ∈ Aut(G) is an involution and
  span{Aᵏ1, 1_{d=j}} is the whole space of τ-invariant vectors; then the walk classes are the
  τ-orbits. Rows of M lie in H (walk vectors and degree classes are common), so under H1
  M_{i,τj} = −M_ij and `twist_form` applies: every aligned hypomorph of an H1 graph is such a
  twist and is invisible to (5). What still distinguishes G from K there are unrooted counts of
  patterns with a cycle through an odd number of crossed matchings, localised by poles (the
  brief's named-Kelly route), not profiles.
- noH1: the clause is G-only. It says each involutive automorphism τ has a nonzero τ-invariant
  integer vector orthogonal to walks and degree classes (a walk-degenerate quotient). It does
  not exclude twists, cells of size ≥ 3 with M 1_C = 0, or pairs of vertices that no cheap
  G-profile separates. No step above consumes ¬H1.

## Next formal obligations

1. `path3_al` [stmt]: for aligned G, K on `Fin n`, `t > n`, `1 ≤ e`, `1 ≤ f`, `e + f + 2 ≤ n`:
   `path3 (adF ℝ G) (xv t G) e f = path3 (adF ℝ K) (xv t G) e f`, from the sibling draft's
   `weighted_kelly` applied to P3 and K3 with exponents (e,1,f) and K2 with (e+f,1)
   (`lean/Recon/Scratch/r92_wkelly/WKelly.lean`, status not known to this note).
2. `class_edges_al` [stmt]: item 1 (D) from `weighted_kelly_pole` with F = K2 (partial fractions
   in c); supplies `hpair`.
3. BR1 (above): open mathematics, the size of the preprint's Sections 4–10.
