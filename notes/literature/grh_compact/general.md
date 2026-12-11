# GRH-compact survey, slice `src/Lib/General`: reusable finite algebra and lemma ML

Status: **survey note**. Nothing here is checked and nothing here is a sketch of a proof of
ML. The external source was only read. It was not built, run or imported. Its GRH claim and
its axiom audit remain **UNVERIFIED** by us.

Source: lsernau/grh-lean, commit 72fead1, `grh-compact` (Lean v4.35.0, Mathlib 56a00585). It
follows Alpöge's strategy (https://alpo.ge/remark.pdf; see `GUIDE.md` §1 and §2).
- Local copy: `/tmp/recon-grh-source.vsIZl7/source/lsernau-grh-lean-72fead1/grh-compact/`.
- Paths below are relative to `src/Lib/General/` unless they say otherwise.
- Line numbers are those of the declaration keyword.

Scope:
- Read: all 82 file headers.
- Read in full or near full: `Combinatorics/Average`, every file in `Groups/` except
  `ArtinDefs`, `Algebra/ZerosCostDegree` and `Algebra/SumOverUnits`.
- Read at the docstring and statement level: `LinearAlgebra/{CommonEigenvectors, ValuedMatrix,
  SmoothMatrices, PartialDerivComm, AdelicRingDefs, ExtendColumns, ExpSurjective, HaarUnique,
  BlockMatrices, PartnerAlgebra}`, `Measure/SubgroupIntegral` and `Geometry/Lefschetz`.
- Skimmed through file headers only: `Geometry/*`, `Analysis/*`, `NumberTheory/*`,
  `Topology/*` and most of `Algebra/*`. These cover schemes, adelic and analytic material,
  p-adic lengths and Fitting ideals. None of it is finite combinatorics.

ML context:
- Statement and setting: `notes/rounds/16.md` §"What the round learned" 2, and
  `notes/rounds/16_prep/brief.md`, which defines H1, τ, M_τ and G^Q.
- Obstacle list: `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2/t4.md` §9.
- Excluded: the dead determinant route (`notes/literature/grh_compact_determinant_review.md`)
  is not revisited.

Compiler probe: `lean/Recon/Scratch/grh_compact_survey/general_probe.lean`.
- Command: `cd lean && lake env lean Recon/Scratch/grh_compact_survey/general_probe.lean`.
- Toolchain: our pin v4.36.0.
- Result: every Mathlib name quoted as "Mathlib has it" below resolves with `#check`. The two
  candidate Props `C1` and `C2` of §2 elaborate (statement only; nothing is proved).

## 0. Shape of the slice

`Lib/General` is the background layer for an automorphic-forms proof. Of 82 files:
- About 60 are schemes, adelic or measure material, complex analysis, p-adic or Fitting
  lengths, or theta and Weil representations.
- Finite combinatorics is limited to:
  - weighted means on finite groups (`Combinatorics/Average`, despite its folder name);
  - one double-counting lemma (`LinearAlgebra/SmoothMatrices`);
  - a multiplicity Combinatorial Nullstellensatz (`Algebra/ZerosCostDegree`).
- The slice has **no** `SimpleGraph`, no `MulAction.orbit`/`fixedBy` counting, no
  `ModEq`/parity counting, no Smith normal form or elementary divisors, and no
  Cauchy–Binet. A grep for `fixedPoints|fixedBy|MulAction.orbit|ModEq|SimpleGraph` over the
  slice hits only `Geometry/Lefschetz.lean:215` (an `orbitRel` quotient for GL_n over a
  number field) and p-adic `SModEq`.

## 1. Inventory of reusable declarations

"Mathlib" means our pin, `lean/.lake/packages/mathlib/Mathlib`, checked by grep and, where
marked (✓probe), by `#check` in the probe.

### 1a. Finite groups, characters, double cosets

| Source decl (file:line) | Statement (abbreviated) | Meaning | Mathlib v4.36.0 | Deps in source |
|---|---|---|---|---|
| `finMean`, `classInner`, `IsChar`, `IsIrrChar` (`Combinatorics/Average.lean:74,78,86,93`) | `finMean f := finsum f / Nat.card G`; `IsChar f := ∃ V : FDRep ℂ G, V.character = f` | averages and characters as plain functions G → ℂ | partly: `FDRep.character`, `FDRep.char_orthonormal` (`RepresentationTheory/Character.lean:248`). Mathlib has no `finMean` wrapper. | Mathlib only, but the file carries `seal Finset.univ Finset.sum Finset.prod` (l.9) and a global `attribute [simp↓ low]` (l.68) |
| `IsChar.exists_finMean_eq_natCast` (`Groups/VirtualCharacters.lean:43`) | `IsChar χ → ∃ m : ℕ, finMean χ = m` | the average of a character is a natural number (the dimension of the invariants) | yes: `FDRep.average_char_eq_finrank_invariants` (✓probe) | `finMean` |
| `IsChar.apply_inv`, `IsChar.isIntegral` (`VirtualCharacters.lean:52,55`) | `χ g⁻¹ = conj (χ g)`; `IsIntegral ℤ (χ g)` | standard character facts | the integrality part: `FDRep.isIntegral_character` (✓probe). The conjugate form was not found by grep; `char_dual` is l.201. | `exists_sum_addChar_zpowers` (l.46) |
| `IsChar.exists_classInner_eq` (`VirtualCharacters.lean:64`) | `IsChar χ → f ∈ virtualChars S G → ∃ m, classInner χ f = algebraMap S ℂ m` | inner products of a character with S-virtual characters lie in S | **no** packaged form; follows from `FDRep.scalar_product_char_eq_finrank_equivariant` (`Character.lean:226`) | `virtualChars` (l.19), `finMean_sum` |
| `irreducible_criteria_of_isClassFunction` (`Groups/IrreducibleCharacters.lean:20`) | three-part criterion: a class function with ⟨f,f⟩ = 1, …, is irreducible; ℤ-pairings give a virtual character; annihilators | recognising irreducible and virtual characters by pairings | **no** | `IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed` (Mathlib), `CentralProjections` |
| `card_hom_QZ` (`Groups/RatModInt.lean:59`) | `Nat.card (A →+ QZ) = Nat.card A` for finite abelian A | the Pontryagin dual has the same order | yes in essence: `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` (✓probe) | `QZ.ofZMod` |
| `index_pi_univ` (`Groups/IndexOfProduct.lean:9`) | `(Subgroup.pi univ H).index = ∏ i, (H i).index` | the index of a product of subgroups | **yes, identical**: `Subgroup.index_pi` (`GroupTheory/Index.lean:642`, ✓probe) | none |
| `exists_eq_map_mul_rep_mul` (`LinearAlgebra/PartialDerivComm.lean:123`) | `(∀ c, DoubleCoset.mk e.range K (r c) = c) → ∀ g, ∃ c γ (k : K), g = e γ * r c * k` | every element factors through a set of double-coset representatives | essentially `DoubleCoset.eq` / `mk_out_eq_mul` (✓probe) | none |
| `eq_and_eq_one_of_doubleCoset_rep` (`PartialDerivComm.lean:128`) | if Δ acts freely at r(d)K and `(r c)⁻¹ e γ r d ∈ K`, then `c = d ∧ γ = 1` | uniqueness of the factorization under a free action | **no** as stated; a few lines from `DoubleCoset.eq` | none |
| `classAut`, `classSum` (`PartialDerivComm.lean:106,135`) | `classSum Γ K f := ∑ᶠ c, (Nat.card (Γ ∩ g_c K g_c⁻¹))⁻¹ • f g_c` | weighted (mass-formula) sum over Γ\G/K | **no** mass formula. Mathlib has `relIndex_mul_card` (`Index.lean:364`) and `card_mul_eq_card_subgroup_mul_card_quotient` (`Coset/Card.lean:61`) (✓probe). The source's card identity `card_classes_eq_classSum` sits outside the slice (`src/Lib/Adelic/Hecke/ClassMean.lean:108`) and is topological (`HasFiniteType`, compact open K). | `DoubleCoset` (Mathlib) |
| `IsCentralProj.sum_norm_conv_le` (`Groups/CentralConvolution.lean:22`) | `∑ s, ‖∑ t, e.coeff t • f ((φ t)⁻¹ * s)‖^2 ≤ ∑ s, ‖f s‖^2` | convolution with a central self-adjoint idempotent is an ℓ² contraction | **no** | `IsCentralProj` (`CentralProjections.lean:22`), `LabelIdempotents` (outside slice) |

### 1b. Linear algebra over fields and ℂ (minors, positivity, inertia, eigenvectors)

| Source decl (file:line) | Statement (abbreviated) | Meaning | Mathlib v4.36.0 | Deps |
|---|---|---|---|---|
| `minors_eq_zero_iff` (`LinearAlgebra/CommonEigenvectors.lean:71`) | `{v : n → X → k}`: `(∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬ LinearIndependent k v` | functions on a set X are dependent iff every square evaluation minor vanishes | **no** packaged form. It is three lines from `span_flip_eq_top_iff_linearIndependent` (`LinearAlgebra/Dual/Lemmas.lean:1074`, ✓probe), `detRowAlternating.ext_of_span_eq_top` and `det_eq_zero_of_not_linearIndependent_cols`. | Mathlib only (+ classical `DecidableEq n` from `Base.lean`) |
| `exists_eigenvector_of_commute` (`CommonEigenvectors.lean:97`) | commuting `φ m` preserving finite-dim S over an algebraically closed k, U ≠ ⊤ ⇒ a common eigenvector with joint generalized eigenspace ⊄ U | a common eigenvector of a commuting family | via Lie theory: `LieModule.exists_forall_lie_eq_smul` (✓probe). The "not inside U" refinement is not packaged. | Mathlib Lie weights |
| `exists_eigencharacter` (`CommonEigenvectors.lean:129`) | `ρ : M →* End k W`, M commutative, S ≠ ⊥ ⇒ `∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m, ρ m x = χ m • x` | a common eigenvector whose eigenvalues form a character | not packaged | l.97 |
| `exists_words_comb_eq_zero` (`CommonEigenvectors.lean:116`) | no joint eigenvector with eigenvalues η ⇒ some combination c has `∑ c_L ∏ η = 1` and `∑ c_L Φ(L) = 0` | Nullstellensatz-style certificate that a joint eigenvalue is absent | **no** | l.106 |
| `exists_antitone_of_swap` (`CommonEigenvectors.lean:88`) | if P is closed under the adjacent swaps that fix an ascent, some σ with P σ makes f ∘ σ antitone | sorting by adjacent swaps inside an invariant set of permutations | **no** | none |
| `isConj_diagonal_of_isRoot_charpoly` (`LinearAlgebra/ValuedMatrix.lean:58`) | n distinct roots of charpoly g ⇒ `IsConj (diagonal x) g` | simple spectrum ⇒ diagonalizable | partial (eigenvectors are linearly independent: `eigenvectors_linearIndependent'`) | Mathlib |
| `sylvester_law_of_inertia` (`ValuedMatrix.lean:67`) | `hᴴ * signMatrix s * h = signMatrix t → ∃ τ : Perm n, ∀ j, s (τ j) = t j` | congruent ±1 diagonal matrices have the same signs up to order | the abstract form exists: `QuadraticMap.Equivalent.sigPos_eq` (`QuadraticForm/Signature.lean:121`, ✓probe); the matrix form does not | `signMatrix` (`Groups/ValuationPair.lean:117`) |
| `fischer_det_inequality`, `fischer_inequality`, `hadamard_det_inequality` (`LinearAlgebra/ExpSurjective.lean:111,116,125`) | PSD z: `‖det z‖ ≤ ‖det z₁₁‖ * ‖det z₂₂‖`; `‖det z‖ ≤ ∏ i, ‖z i i‖` | Fischer and Hadamard inequalities | **no** (grep `Fischer`/`det_le_prod`: none; `Matrix/Hadamard.lean` is the Hadamard *product*) | `ostrowski_taussky` (`Analysis/OstrowskiTaussky.lean`, `LinearAlgebra/HuaIntegral.lean`) |
| `norm_det_sq_le_of_posSemidef` (`LinearAlgebra/HaarUnique.lean:78`) | `(fromBlocks P A B Q).PosSemidef → ‖A.det‖^2 ≤ ‖P.det‖ * ‖Q.det‖` | Cauchy–Schwarz for determinants | **no** | Mathlib PSD API |
| `herm_represents_one` (`PartialDerivComm.lean:71`) | Hermitian β not ≤ 0 on S ⇒ `∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1` | an indefinite form represents 1 | **no** | Mathlib |
| `exists_mulVec_eq_of_annihilator` (`LinearAlgebra/AdelicRingDefs.lean:37`) | every linear form killing the columns of P in s and of P′ in s′ has `l(PX) = l(P′Y)` ⇒ `∃ x y, P x = P′ y` with x = X off s and y = Y off s′ | linear duality with prescribed coordinates | **no** packaged form | Mathlib duality |
| `exists_mul_add_mul_eq` (`AdelicRingDefs.lean:29`) | `ker x ≤ range y → ∃ e b, y * e + b * x = 1` | a generalized-inverse Bézout identity | **no** | `exists_generalized_inverse` (Mathlib) |
| `exists_GL_mul_inclMatrix` (`LinearAlgebra/ExtendColumns.lean:188`) | injective `b.mulVecLin` ⇒ `∃ u : GL n k, u * inclMatrix k ι = b` | independent columns extend to an invertible matrix | close: `Basis.extend` / `exists_linearEquiv_restrict_eq` | `inclMatrix` (`ValuationPair.lean:114`) |
| `amitsur_charpoly_mem_of_span` (`PartialDerivComm.lean:38`) | if Λ is spanned by elements whose charpoly has coefficients over B, then so does every element | Amitsur's formula (integrality consequence) | **no** | `exists_adjugate_of_charpoly_mem` (l.22) |

### 1c. Polynomial method and counting

| Source decl (file:line) | Statement (abbreviated) | Meaning | Mathlib v4.36.0 | Deps |
|---|---|---|---|---|
| `exists_le_cost_of_vanishing` (`Algebra/ZerosCostDegree.lean:271`) | κ : ι → ℕ⁺, ≥ ∏ κ_u distinct points where u^{κ_u} agrees with a polynomial of κ-weight < 1; f ≠ 0 vanishing to order d at all points ⇒ some monomial of f has κ-weight ≥ d | Combinatorial Nullstellensatz **with multiplicity** (Ball–Serra type; cited in `REFERENCES.md:157,169`) | only the plain version: `MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero` (`Combinatorics/Nullstellensatz.lean:235`, ✓probe) | `vanishingIdeal`, `mem_pow_idealOfVars_iff'` (source `ColumnLattices` chain) |
| `IsSampleTotal`, `IsSampleTotal.mul_eq_of_double_count` (`LinearAlgebra/SmoothMatrices.lean:68,74`) | weighted sums a = Σ w F(p) and b = Σ u F′(q), with total move-weights c and d; if the moves biject ⇒ `b * c = d * a` | generic weighted double counting | **no** packaged form (Mathlib: `Finset.sum_comm`, `card_eq_sum_card_fiberwise`) | Mathlib `Finsupp.lift` |
| `sum_eq_add_sum_units` (`Algebra/SumOverUnits.lean:7`) | `∑ c : ZMod N, f c = f 0 + ∑ c : (ZMod N)ˣ, f c` for N prime | splitting off zero | trivial from `Fintype.sum_eq_add_sum_subtype_ne` | none |
| `Finite.int_weight_induction` (`Groups/ValuationPair.lean:25`) | strong induction along `w : ι → ℤ` on a finite type | well-founded induction on an integer weight | trivial (`WellFounded.fix` / `Finite.wellFounded_of_trans_of_irrefl`) | none |

Not reusable for us: everything under `Geometry/`, `Analysis/`, `Measure/`, `NumberTheory/`
and `Topology/`; `Algebra/{AdicRingHomExt, CechDescent, FittingDuality, BlockFittingBound,
DepthBounds, LatticeComplement, MultivariateHensel, …}`; and `Groups/{ArtinDefs, CompactMean,
CyclicSubrep, ResidualIrreducibility, ValuationPair}` apart from the two helpers listed.
`Geometry/Lefschetz.lean:63` (Chase–Harrison–Rosenberg: a free finite action implies an étale
map) is about rings, not finite sets.

## 2. Transfer candidates (ranked; none is a reduction of ML)

The ML obstacles in t4 §9 and round 16 fall into two kinds:
- §9.2 and §9.3 ask for a new *card-tied* invariant or filter.
- §9.4, §9.5 and §9.6 say that available identities have no sign, are not sparse, or are
  blind to |Aut|.

Round 16 item 3 adds that **all walk and spectral data are provably blind to [Q]**. This
point disposes of the whole linear-algebra block 1b in one stroke:
- Inertia, eigenvectors, characteristic polynomials and minors of A(G) or of the signed
  matrix of (M_τ, σ) are all walk data or functions of the spectrum.
- So, by Lemma N, they cannot distinguish G from G^Q.

### C1. Prime-order fixed-point Kelly (generalizes checked `kelly_fixed_point_parity`)

- **Addresses:** t4 §9.6 (Burnside and fibre counting) and the FPK lever of round 16 item 4.
- **Mechanism:** let σ be a common automorphism of G and H of prime order p. The σ-orbits of
  non-invariant vertex sets have size exactly p. Kelly's induced count, which is checked
  (`L_conj_kelly_ulam__disconnected__kelly_induced_count`), equates the totals. So the
  numbers of σ-invariant copies of any X on k < n vertices agree mod p.
- **Source input:** the virtual-character integrality (`VirtualCharacters.lean:64`) is the
  general-group version, which gives congruences mod |Γ| for arbitrary common groups Γ.
  Mathlib's Burnside, `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`
  (✓probe), already suffices.
- **First obligation:** `C1` in the probe (elaborates):
  ```lean
  ∀ n : ℕ, ∀ G H : SimpleGraph (Fin n), Recon.Hypomorphic G H → ∀ (p : ℕ), p.Prime →
  ∀ σ : Equiv.Perm (Fin n), σ ^ p = 1 → (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) →
  (∀ x y, H.Adj (σ x) (σ y) ↔ H.Adj x y) → ∀ k : ℕ, k < n → ∀ F : SimpleGraph (Fin k),
  {S : Finset (Fin n) | S.map σ.toEmbedding = S ∧ Nonempty (G.induce (S : Set (Fin n)) ≃g F)}.ncard % p =
  {S : Finset (Fin n) | S.map σ.toEmbedding = S ∧ Nonempty (H.induce (S : Set (Fin n)) ≃g F)}.ncard % p
  ```
- **Why it fails for ML:** in ML the only common automorphism is τ. A counterexample has an
  asymmetric base (t5 §6, round 16 item 5), so C1 collapses to the checked p = 2 case.
  - It is also a pure consequence of Kelly's lemma, so it holds verbatim for tournaments and
    for k-uniform hypergraphs whenever the common automorphism exists. It cannot be the
    separating step.
  - **No downstream consumer, so do not propose it.**

### C2. Factorization (mass) criterion for the gluing double cosets

- **Addresses:** t4 §6 L6 (A = A_u A_v iff |A|·|A_u ∩ A_v| = |A_u|·|A_v|) and the
  "wrong double coset Λ_A τ Λ_A" profile in t5 Prop DC.
- **Mechanism:**
  - The source's `classSum` (`PartialDerivComm.lean:135`) is the weighted sum over double
    cosets.
  - Its representative lemmas (l.123, l.128) give unique factorization under a free action.
  - For finite groups this specializes to |A_u g A_v| = |A_u||A_v| / |A_u ∩ g A_v g⁻¹|, and
    to the one-class criterion.
- **First obligation:** `C2` in the probe (elaborates under `open Pointwise`):
  ```lean
  ∀ (A : Type) [Group A] [Finite A] (U V : Subgroup A),
    ((U : Set A) * (V : Set A) = Set.univ) ↔ Nat.card A * Nat.card (U ⊓ V : Subgroup A) = Nat.card U * Nat.card V
  ```
- **Proof route:** `Subgroup.card_mul_eq_card_subgroup_mul_card_quotient` together with
  `Subgroup.relIndex_mul_card`.
- **Why it fails for ML:**
  - `unique_copy_gluing` is already checked in its explicit form (∀ g ∃ h …), so C2 only
    restates its hypothesis as a count.
  - The t4 §10 remark applies: L5 and L6 are pure group theory plus counting and hold for
    tournaments. They cannot decide *which* double coset a card map lies in, and that is
    exactly ML's question.
  - At most a tactic-level helper; not a root.

### C3. Multiplicity Combinatorial Nullstellensatz (`ZerosCostDegree.lean:271`)

- **Addresses:** t4 §9.4. The Nash-Williams-type identity has no sign. A polynomial-method
  argument needs a *nonzero* coefficient rather than a positive count, which is the right
  shape for a "no sign" obstacle.
- **Mechanism (speculative):**
  - Encode a candidate card map x ↦ f as a point of a grid (permutation variables).
  - Let P vanish on maps that break τ-orbits on the lift of Z ∖ x.
  - A nonzero top coefficient would force a good map (Alon–Tarsi style).
- **First obligation:** not identifiable. One would first need a polynomial whose top
  coefficient is a deck invariant. The natural candidate is the signed count
  Σ_p I(D_p; −1) of t4 §9.4, whose top part is (−1)ⁿ|Iso(G, H)|, the unknown itself.
- **Why it fails:** the coefficient is the unknown, so the argument is circular. Every
  identity the deck supplies is also valid for tournaments, where the conclusion is false
  (Stockmeyer). Mathlib's plain Nullstellensatz would suffice for any first experiment, so
  the multiplicity version adds nothing until such a polynomial exists.

### C4. Positivity: Hadamard, Fischer and det Cauchy–Schwarz (`ExpSurjective.lean:111–125`, `HaarUnique.lean:78`)

- **Addresses:** t4 §9.4 and §9.6 (no sign; |Aut| invisible).
- **Mechanism (speculative):** write isomorphism or embedding counts as Gram-type inner
  products of PSD matrices and use the determinant inequalities to bound |Iso(G, H)| from
  the deck.
- **First obligation:** none identified that is not a tautology.
- **Why it fails:**
  - Cauchy–Schwarz gives |Iso(G, H)|² ≤ |Aut G|·|Aut H|, an *upper* bound, which is always
    true and says nothing about existence.
  - Lower bounds would need the unknown n-vertex coordinates. All < n coordinates already
    agree (`kelly_hom_count`, `kelly_induced_count`).
  - Holds equally for tournaments.

### C5. Evaluation-minor criterion (`CommonEigenvectors.lean:71`)

- **Addresses:** formal handling of H1. H1 is a span condition, `Fix(τ) ⊆ span 𝒰`, used
  verbatim in checked `found_matching_twist_iso_cut`. A minors criterion turns it into
  vanishing or nonvanishing of determinants. That could help transport H1 to cards G − x,
  which card-local arguments need.
- **First obligation:** a helper of the form "for `v : Fin m → Fin n → ℝ`, `LinearIndependent
  ℝ v ↔ ∃ x : Fin m → Fin n, det (of fun i j => v j (x i)) ≠ 0`". This is Mathlib-only and
  about three lines (`span_flip_eq_top_iff_linearIndependent` ✓probe).
- **Why it fails for ML:** H1 data are walk data, so they are blind to [Q] by Lemma N.
  Transporting H1 to cards does not produce the fibre-respecting card map that ML asks for.
  Helper only.

## 3. Porting notes (gate: no `attribute`, global `instance`, `structure`, `class`, `notation`, `set_option` beyond heartbeats, `#`, double quotes)

- **Global source setup that a port must not inherit:**
  - `LinearAlgebra/Base.lean` sets instance priorities (`attribute [instance 20] …`, l.11),
    shortcut instances and a simp set-up, and restates Mathlib matrix lemmas with classical
    decidability.
  - `Combinatorics/Average.lean:9` uses `seal Finset.univ Finset.sum Finset.prod`, and l.68
    and l.98 use `attribute [simp↓ low]` / `attribute [local simp]`.
  - Many short proofs (`by simp`, `by aesop`, `grind`) depend on this environment. Expect to
    re-prove with explicit simp sets and `open Classical` in a section, or with explicit
    `[DecidableEq n]` binders. Do not copy the proof terms.
- **C1:** no source code is needed. It is Mathlib (`MulAction`/`Equiv.Perm` orbit sizes for
  prime order, `ZMod`/`Nat.ModEq`) plus our checked induced-count lemma. All helpers fit in
  the `Recon.Checked.L_<id>` namespace. Gate-clean: no instances or attributes.
- **C2:** pure Mathlib pointwise-set group theory. `open Pointwise` is allowed (it is `open`,
  not `scoped`). The source's `classAut` and `classSum` are `def`s with `∑ᶠ` over
  `Quotient.out`; for finite groups use `Finset` sums instead. No `structure` or `class`
  needed.
- **C3:** the source lemma uses `MvPolynomial.weight`, `vanishingIdeal` and ideal powers, and
  its proof (`ZerosCostDegree.lean:271–313`) relies on `wellQuasiOrdered_le`, Chinese
  remaindering and a long `simp` chain.
  - The file's other content (`StdTableau … deriving Fintype`, l.80; the
    `instance : Coe Type (Φ → Type)`, l.83; `@[grind] def`, l.130) is forbidden or would
    need rewriting. The lemma itself does not need them.
  - Estimate: 150–300 lines if ever needed. Mathlib's plain version
    (`Combinatorics/Nullstellensatz.lean:235`) covers the multiplicity-1 case now.
- **C4:**
  - `fischer_det_inequality` depends on `ostrowski_taussky` (`Analysis/OstrowskiTaussky`,
    `LinearAlgebra/HuaIntegral`).
  - `hadamard_det_inequality` uses `induction'` and an `aesop` finish.
  - Port: about 100–200 lines over ℂ with `Matrix.PosSemidef`. Statements need no forbidden
    constructs, but the source's `signMatrix` and `inclMatrix` are plain `def`s, to be
    inlined or kept as namespace-local `def`s.
- **C5:** about 3 lines on Mathlib (`detRowAlternating.ext_of_span_eq_top`,
  `span_flip_eq_top_iff_linearIndependent`, `det_eq_zero_of_not_linearIndependent_cols`).
  `flip` and `of` are fine.

## 4. Bottom line

**Nothing in `src/Lib/General` touches ML.**
- The slice is the background layer of an automorphic and analytic proof.
- Its finite-group content is character theory, mostly already in Mathlib (`FDRep.character`
  API, `Subgroup.index_pi`, the order of the dual group).
- Its linear algebra (eigenvectors, inertia, minors) lives entirely in the walk/spectral
  world, which round 16 showed is blind to [Q].
- Its positivity, double-counting and polynomial-method lemmas are all valid verbatim for
  tournaments, so none can be the step that separates graphs from Stockmeyer's examples.

The two candidates that elaborate as Lean obligations are:
- `C1`: prime-order fixed-point Kelly;
- `C2`: the double-coset factorization criterion.

Both are correct-looking, cheap generalizations or restatements of already checked material
(`kelly_fixed_point_parity`, `unique_copy_gluing`). Neither has a downstream consumer in
ML, so neither should be proposed as a root. The only items worth remembering are:
- Fischer and Hadamard determinant inequalities, which Mathlib lacks;
- the evaluation-minor criterion, which is a 3-line port;
- the multiplicity Nullstellensatz;

each to be taken only if some future, concrete obligation needs it.
