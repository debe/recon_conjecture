# r79 cross-field pass: probability / statistical mechanics, mathematical physics, dynamics

Thinker note, 2026-12-28. **Nothing here is a result.** Nothing is checked; one Scratch file
compiles locally. Every openai/math item is "openai/math manuscript, UNVERIFIED".

Tags: [ms] stated in the manuscript; [derived] my paper argument, not refereed; [lean] compiled
locally; [repo] already recorded in this repository.

## 0. Verdict

**No idea from these three fields survives the five filters.** Seven manuscripts were read for
their mechanism and each mechanism was run on the step "the f_z become one map". The outcome has
one shape throughout: the fields turn *agreement of marginals* into inequalities, limits, group
structures of characters, or Fourier bounds. None of that is a map, and each exact statement I
could extract is either walk or Kelly data (dead list), an order-n quantity the cards do not
compute, or equivalent to G ≅ K. The graph-specific tools of these fields (Perron–Frobenius and
Wielandt, reflection positivity, Lee–Yang, reversibility) all act on symmetric nonnegative
kernels, that is on invariants.

One formal by-product: `adj_iff_of_pair_counts` (section 4) compiles. It shows that the first
obligation of every "coupling compatible with two deletions" idea is a restatement.

Notation: π_z = f_z ∪ {z ↦ σz}; J = G − z; N = N_G(z); N′ = f_z⁻¹(N_K(σz)) ⊆ V(J);
v_z = 1_N − 1_{N′}; ρ_z = σ⁻¹f_z ∈ Sym(V − z); P_z the permutation matrix of π_z.

## 1. Manuscripts read

All under `/home/db/repositories/math/preprints/`. Catalogue: `overview.tex` 382–406 (dynamics),
522–580 (probability), 626–677 (mathematical physics).

| # | Folder | Read |
|---|---|---|
| 1 | `Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026` | `01-introduction`; `04-operators` Def. active space, Lemma exact-lines with proof, rectangle identities, fixed squares, polar group |
| 2 | `From-partial-permutation-information-to-Fourier-bounds-September-26-2026` | `introduction` (main theorem, both proof outlines); abstracts of the three Thorp companions |
| 3 | `The-Mezard-Parisi-formula-for-diluted-spin-glasses-September-23-2026` | `overview`, `cavity` (Lemma cavity increments with proof) |
| 4 | `The-sharp-exponential-rate-of-singularity-for-symmetric-Bernoulli-matrices-October-3-2026` | `01-introduction` strategy; `07-minor-moves`: gated deletion (proof), common quotient, layer lemma, symmetric kernel inequality (proof) |
| 5 | `Weak-mixing-of-triangular-billiards-with-an-irrational-angle-October-5-2026` | `introduction` (analytic contribution, proof strategy) |
| 6 | `The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026` | `introduction` (statements, strongly Rayleigh theorem) |
| 7 | `Threshold-parallel-repetition-for-finite-dimensional-entangled-games-September-25-2026` | `00-introduction`, `00b-marginals` (Lemma mean bound with proof) |

Skimmed, dropped: `A-finite-entropy-system-without-a-smooth-positive-volume-model-September-25-2026`.

## 2. Mechanisms, field-neutral, and the exact failing step

### M1. Rokhlin: trivial proper marginals force an abelian group of characters [ms 1]
- Mechanism. A joint law whose every (m − 1)-coordinate marginal is a product can deviate from
  the product only through "exact tuples": unimodular functions χ_i with ∏χ_i constant. For
  m ≥ 3 these form an abelian group (Lemma exact-lines; the proof is 2b_i = Σb_j ⇒ b = 0). A
  growth constraint (zero entropy, one time generator) then kills the group. What pays: sated
  extensions and the rectangle identities L_A J_t = J_s L_B between conditional operators.
- Run. Law λ_G of a uniformly relabelled G on {0,1}^{pairs}. Kelly gives λ_G − λ_K zero on every
  set of pairs missing a vertex, so its Fourier support is the spanning edge sets S, with
  coefficient a signed spanning-subgraph count [derived]. The "exact tuples" are spanning
  counts: Kocay/Tutte territory [repo r53]. Under H1 the abelian group is H¹(M_τ; ℤ₂) and the
  exact tuple is the twist Q [repo]. The second half has no analogue: nothing bounds the
  number of "likely words" except Müller-type counting, which needs the edge deck.
- Failing step: transport. The output is a character group (a separation structure). The
  rectangle identity, written for cards, is the square f_w ∘ ι = ι ∘ f_z, whose defect is the
  composite f_w⁻¹f_z: `iso_iff_comp_one` [repo r77].
- Filter 1 also fails: Ledrappier's three-dot relation is the hypergraph case, and the first
  half holds for tournaments unchanged.

### M2. Thorp/Fourier: complementary partial-permutation laws bound every Fourier matrix [ms 2]
- Mechanism. If a law on S_n has capped mass on all cosets gH_{M_i} for complementary blocks
  M_1..M_b, every nontrivial Fourier matrix is small, because one tensor factor of an irreducible
  restricted to ∏H_i has degree ≤ D^{1/b}. The sign character is invisible to ≤ n − 2 labels and
  is treated separately. What pays: degree growth of S_n irreducibles.
- Run. Put I_z = {π : π|_{V−z} is an isomorphism onto K − π(z)}. [derived] ψ(π) = #{z : π ∈ I_z}
  takes values in {0, 1, n} for n ≥ 3: three cards cover every pair, and ψ = 2 would leave
  exactly one pair wrong, against equal edge counts. So in a counterexample the I_z are pairwise
  disjoint and nonempty. With agreement graphs Agr(π) (pairs on which G and π*K agree) Kelly is
  Σ_π c_k(Agr_{G,K}(π)) = Σ_π c_k(Agr_{G,G}(π)) for k < n; as one identity,
  Σ_π I(D_π(G,K); x) − Σ_π I(D_π(G,G); x) = xⁿ(|Iso(G,K)| − |Aut G|), I the independence
  polynomial of the difference graph D_π = G Δ π*K.
- Failing step: the theorem is linear and quantitative; our question is exact (is a coset
  empty). The "sign needs separate control" remark is the wall itself: partial observations do
  not see the last bit. No map is produced; the identities above are Kelly's lemma.
- Filter 1 fails: nothing distinguishes graphs from tournaments.

### M3. Cavity: two systems compared through one common reservoir [ms 3]
- Mechanism (Aizenman–Sims–Starr form). Sizes N and N + 1 are both obtained from one N-spin
  reservoir by insertions; the increment is E log(site insertion) − E log(bond insertion).
  What pays: exchangeability of the insertion sites and multioverlap concentration, which makes
  the inserted "messages" independent.
- Run. Reservoir J, insertions N (gives G) and N′ (gives K). For every deck-determined partition
  function (Potts/Tutte) the insertion expectations agree: ⟨w_N⟩_J = ⟨w_{N′}⟩_J, i.e.
  Σ_{S⊆N} v^{|S|} Z(J/S) = Σ_{S⊆N′} v^{|S|} Z(J/S) [derived; this is T(G) = T(K) unfolded at z].
- Failing step: an equality of insertion expectations is an invariant identity. Turning it into
  N′ ∈ Aut(J)·N needs injectivity of N ↦ ⟨w_N⟩_J on Aut(J)-orbits, which is false for one
  functional and is the conjecture for all deck functionals together. No concentration is
  available: there is one finite reservoir, not a limit.
- Reflection positivity on the same picture [derived]. For entrywise nonnegative B and the
  amalgam A_z = J + z + z′ (z ~ N, z′ ~ N′, z ≁ z′):
  hom(A_z, B)² ≤ hom(G^{zz}, B) · hom(K^{σzσz}, B), with equality for generic B iff N = N′
  (G^{zz} = G with z duplicated). This is transport-shaped (the equality case is "f_z extends"),
  but neither side is computable from the cards: unfolding Σ_z hom(G^{zz}, B) by rooted Kocay
  gives sums over z of products of rooted counts at z of total order n + 1 (vertex second
  moments of rooted counts at half order), which no known argument computes from the cards [same
  wall as analysis.md §3, RK(paw)]. Cloning also works for 3-uniform hypergraphs, so filter 1 fails as well.

### M4. Symmetric integer matrices: discriminant groups along principal-minor paths [ms 4]
- Mechanism. For symmetric nonsingular B extending C by one row and column v, the groups
  ℤ^m/Cℤ^m and ℤ^{m+1}/Bℤ^{m+1} have a common quotient ℤ^m/(Cℤ^m + ℤv); symmetry (J = L^⊥ for
  the reduction mod p^t) doubles the layer loss: F_B(p,t) ≤ F_C(p,t) + t − 2U_t. What pays:
  symmetry of the pairing. This is the one manuscript whose basic move is our one-vertex
  extension G − z ⊂ G.
- Run [derived]. coker(A_G)/⟨e_z⟩ ≅ coker(A_{G−z})/⟨1_{N(z)}⟩. Over 𝔽₂ the matrices are
  alternating, so rank₂(A_G) − rank₂(A_{G−z}) = 2·[1_N ∉ col₂(A_{G−z})]. The 2-rank of A_G is
  deck-determined once det A_G mod 2 is (Tutte, UNVERIFIED here): cards of two different
  2-ranks fix it, and equal card ranks r leave only r = n − 2 with rank₂(A_G) ∈ {n − 2, n}. So
  the bit "1_N ⟂ ker₂(A_{G−z})" is the same for N and N′.
- Failing step: the class [1_N] ∈ coker(A_J) is non-walk information at the deleted vertex
  (opening O1), but the deck reaches it only through coker(A_G), an invariant whose
  reconstructibility is open above half order (d_i(A_G) is a gcd of card minors only for
  2i ≤ n − 1). No map. The rational shadow is Wang's level-of-Q method [repo options_algebraic
  O2, fields_menu §9: dead on walk-degenerate graphs]; the 𝔽₂ shadow overlaps `combconvex.md`
  §4. The gated-deletion path lemma (a nonsingular principal minor of codimension 1 or 2) has
  no transport content.
- Filter 1 holds (tournament matrices are not symmetric; no bilinear form for hypergraphs), but
  filters 2 and 3 do not.

### M5. Triangular billiards: one invariance plus an energy identity gives a transverse one [ms 5]
- Mechanism. An eigenfunction invariant along the flow field X satisfies a Cauchy–Riemann energy
  bound ‖Xf‖² + ‖Yf‖² ≤ λ²‖f‖², hence Yf = 0; density of the reflection holonomy (irrational
  angle) then forces constancy. What pays: [X, Y] = 0 locally and integration by parts.
- Failing step: two deletions have no commuting structure; "holonomy generated by reflections"
  translates to the groupoid of composites f_w⁻¹f_z [repo r14, r30, r77]. No obligation.

### M6. Factor of IID: one equivariant rule replaces every choice [ms 6]
- Mechanism. A global random object is built by an isomorphism-equivariant Borel rule from
  independent vertex labels, so no root or choice enters. What pays: negative dependence
  (strongly Rayleigh) giving monotone sequential sampling.
- Run. Labels U on V(G) make each card rigid and f_z the unique label-preserving map, but each
  z induces its own labelling U∘f_z⁻¹ of K. A labelling of K compatible with two cards is an
  isomorphism. The labelled deck determines G from three cards, the unlabelled one is the
  factor that forgets U: the labels carry the whole problem.
- Stability/Lorentzian variant (existence from discrete convexity, tried because supports of
  stable and Lorentzian polynomials are M-convex) [derived]: take maps φ : V(G) → V(K) that are
  induced on pairs with distinct images, P = Σ_φ ∏ x_{φ(v)}. The coefficient of x^𝟙 is
  |Iso(G,K)|, and the collision extensions φ_{z,u} = f_z ∪ {z ↦ f_z(u)} would put 𝟙 in the hull
  of the support. Failing step: φ_{z,u} is valid iff z and u are twins; fibres of valid maps
  are modules, so for prime G the support is {𝟙·[G ≅ K]} ∪ {n·e_s}, whose hull contains 𝟙
  for every pair. The support is not saturated and no symmetric-kernel hypothesis repairs it.

### M7. Threshold repetition: a global strategy restricts to local ones [ms 7]
- Mechanism. Fixing all other coordinates embeds a single game into coordinate i of a k-fold
  strategy, so each coordinate wins with probability ≤ v; conditioning bounds become threshold
  bounds. Direction: global ⇒ local.
- Failing step: we need local ⇒ global. In the isomorphism game each π_z wins unless a question
  hits z (value ≥ 1 − O(1/n)); rounding a near-perfect strategy to a perfect one is the
  conjecture, and the quantum relaxation is dead [repo fields_menu §1.4].

## 3. Directions named in the task, run without a manuscript

- **Couplings / joinings compatible with two deletions.** The pair-level form "one σ with
  G − z − w ≅ K − σz − σw for all z ≠ w" is equivalent to σ being an isomorphism, because
  [z ~ w] = e(G − z − w) − e(G) + d(z) + d(w). Compiled: section 4. So there is no
  intermediate "2-compatible hypomorphism"; filter 3 fails for every idea whose first obligation
  is of this shape. (For labelled graphs this is the q = 2 case of Pouzet's lemma via
  Gottlieb–Kantor; UNVERIFIED citation, Math. Z. 150 (1976), not opened.)
- **Averaged couplings (fractional isomorphism from card maps)** [derived]. X = (1/n)Σ_z P_z is
  doubly stochastic with A_G X − X A_K = (1/n)Σ_z (e_z v_zᵀ + v_z e_zᵀ)P_z, exact iff
  v_a(ρ_a⁻¹y) = −v_y(a) for all a ≠ y. At level k, restricting f_Z to a k-set with Z uniform
  gives local distributions over partial isomorphisms that are consistent up to total variation
  O(k/n), never exactly. Failing step: no rounding from approximate to exact Sherali–Adams
  consistency; exact consistency is WL-equivalence (dead as an invariant, open as W2 [repo]).
- **Energy landscape** [derived]. H(π) = |G Δ π*K| on S_n, Z_{G,K}(t) = Σ_π t^{H(π)}. Kelly
  gives Z_{G,K}(t) − Z_{G,G}(t) = O((1 − t)^{⌈n/2⌉}) (only spanning edge sets contribute) while
  the values at t = 0 differ. A polynomial of degree ≤ n(n−1)/2 has room for this; the moment
  argument closes only when m < ⌈n/2⌉ (H takes at most m + 1 values), a trivial range. Holds
  verbatim for tournaments: filter 1.
- **Perron–Frobenius / Wielandt equality case** [derived]. Under H1 the antisymmetric part of
  A_G is a signed graph (M_τ, σ_G) with diagonal −[u ~ τu]. If it is antibalanced, or balanced
  with no in-pair edge, equal signed closed-walk diagonals force the twisted signing to have
  the same extremal eigenvalue per component, Wielandt gives a diagonal ±1 conjugacy, and Q is
  a cut. This does produce the map, and it is graph-specific (nonnegativity). But it uses only
  closed-walk data, which `__walk_diag` already consumed [repo r56], and it is a side class
  `leaf ∧ S` with ¬S (both-ways frustrated) consumed by nothing. Dead by the brief's rules. It
  would extend the checked forest sibling (on a forest every signing is balanced), no more.
  Livšic's theorem is the same statement per orbit; the deck supplies only aggregated walk sums
  (depth-d blindness, [repo r54]).
- **Transfer operator.** The deletion chain satisfies D U = 2^h + 2 U D on level h [derived], so
  U is injective and ker D is the pure top-order part; δ_G − c·δ_K ∈ ker D is Kelly's lemma as a
  martingale that vanishes up to time n − 1. Hecke/Radon, [repo fields_menu §9]: dead.
- **Cocycle superrigidity.** Needs a group action with a spectral gap or malleability on the
  index set; the deck has none, and untwisting the card cocycle is `iso_iff_comp_one` [repo].
- **Marked rigidity / disagreement percolation.** Iterating α = π_w⁻¹π_z spreads the defect along
  the α-orbits of z and π_z⁻¹(σw): Kocay's partial automorphisms [repo card_maps_beyond_counts].
- **Degree displacement** [derived, = `walk_move` repo r77]. ρ_z*K^σ = G + star at z with signs
  δ_z(w) = d(ρ_z w) − d(w) ∈ {−1, 0, 1}, −1 only on N(z), +1 only off it. Regular graphs and the
  pure-degree class are the case δ ≡ 0. Nothing new.

## 4. Lean artifact (local compile only)

File: `lean/Recon/Scratch/r79_probphys/pair_coupling_kill.lean` (imports `Mathlib`,
`Recon.Basic`; no placeholders; **whole proof compiles**).

```
cd lean && borg schedule run --label r79probphys -- \
  lake env lean Recon/Scratch/r79_probphys/pair_coupling_kill.lean
→ J2087 finished status=0, no diagnostics
```

Control run (copy with `#check`, `#print axioms` and a deliberate `1 = 2`): printed the type
below, axioms `[propext, Classical.choice, Quot.sound]`, and the expected type-mismatch error
(status 1), so the compiler was elaborating.

```lean
theorem adj_iff_of_pair_counts (G K : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (σ : Fin n ≃ Fin n)
    (hdeg : ∀ v, dg G v = dg K (σ v))
    (h2 : ∀ z w, z ≠ w → e2 G z w = e2 K (σ z) (σ w)) :
    ∀ z w, G.Adj z w ↔ K.Adj (σ z) (σ w)
```

- `dg` is the degree as an integer sum; `e2 G z w` is twice the number of edges of G − z − w,
  written as a sum over ordered pairs avoiding z, w. Helper `e2_eq`:
  `e2 G z w = tot G − 2·dg G z − 2·dg G w + 2·ind G z w` for z ≠ w.
- `PairCoupled G K` (a `Prop`, statement only) is the obligation with honest 2-cards:
  `∃ σ, ∀ z ≠ w, Nonempty (G.induce {z,w}ᶜ ≃g K.induce {σ z, σ w}ᶜ)`.
- Not formalised: the bridge "isomorphic induced 2-cards have equal `e2`" and "PairCoupled ⇒
  σ preserves degrees" (for n ≥ 4, from the 2-card edge counts). Both are routine counting; the
  theorem above is the content.
- Use: a rejection certificate for "the coupling respects two deletions". It feeds no leaf.

## 5. Why nothing passes, filter by filter

| Candidate | F1 graph-specific | F2 transport | F3 not a restatement | Verdict |
|---|---|---|---|---|
| M1 exact-line group | no | no (characters) | – | separation |
| M2 Fourier from partial laws | no | no | – | Kelly's lemma |
| M3 cavity insertion equalities | partly | no | – | invariant identity |
| M3 amalgam Cauchy–Schwarz | no (hypergraphs clone) | yes, in the equality case | yes | sides not card-computable |
| M4 discriminant class [1_N] | yes | no | – | invariant, half-order ceiling |
| M6 M-convex support | – | would | – | support not saturated |
| pair-compatible coupling | – | yes | **no** (compiled) | restatement |
| averaged card maps | no | approximate only | – | no rounding |
| Wielandt on the anti-part | yes | yes | yes | walk data; side class, ¬S unconsumed |

The graph-specific facts these fields own are positivity facts about symmetric nonnegative
kernels. Positivity turns aggregated data into per-orbit data only when nothing cancels (regular
graphs, pure degree classes, forest matching graphs). On the open leaves the signs cancel.

## 6. For a later pass: do not repeat

- Averaged or probabilistic isomorphisms built from the π_z (section 3, commutator identity).
- Cauchy–Schwarz or reflection-positivity inequalities whose two sides live on n + 1 vertices.
- Couplings required to respect two deletions: `adj_iff_of_pair_counts`.
- Smith/discriminant groups of A_G: half the invariant factors are card gcds, the rest is open
  and is separation, not transport.
