# GRH-compact survey: size-versus-integrality skeleton and finite representation theory

Status: **literature/API survey; sketch-level**. Nothing here is checked. The source is a
read-only external Lean library. It was not built, imported or run. Its GRH claim and its
kernel/axiom claims are **UNVERIFIED** by us.

- Source: `lsernau/grh-lean` commit 72fead1, directory `grh-compact`, Lean v4.35.0
  (`grh-compact/lean-toolchain`). Paths below are relative to
  `/tmp/recon-grh-source.vsIZl7/source/lsernau-grh-lean-72fead1/grh-compact/src/`. This copy has
  no `.git`, so the commit id comes from the task.
- Strategy: Levent Alpöge, https://alpo.ge/remark.pdf. It was not fetched here, and every claim
  about it is UNVERIFIED.
- Slice read: `New/{Core,Heights,Endgame,TwistedHecke/ElementaryDivisors,Trace,Patching/OnePrime}`,
  `Lib/LocalGL/Green/*`, `Lib/GLn/Dual/ClassSum`, and the supporting `Lib/General` files they
  import (`Groups/CentralProjections`, `Combinatorics/Average`, `LinearAlgebra/PartialDerivComm`).
  `Columns`, `Rows`, `Forms` and `Lift` were inspected only through their declaration lists.
- Not repeated here: the dead route (`card_mul_sum_det_le` applied to pair-difference columns);
  see `notes/literature/grh_compact_determinant_review.md`.
- Compiled probe (development artifact, not a submission):
  `lean/Recon/Scratch/grh_compact_survey/integrality_probe.lean`. Run
  `cd lean && lake env lean Recon/Scratch/grh_compact_survey/integrality_probe.lean`; it exits 0
  with no messages.

## 1. Inventory of reusable declarations

"Ours" means our pinned Mathlib under `lean/.lake/packages/mathlib/Mathlib/`.

### 1a. Integrality, index and determinant (question c)

| Source | Statement (abbreviated) | Meaning | Ours |
|---|---|---|---|
| `New/Core/ModuleIndex.lean:20` `IndexDvd M N z` | `∀ n (Φ : Fin n → V), (∀ k, Φ k ∈ M) → ∃ m, det m ∣ z ∧ ∀ i, ∑ k, m i k • Φ k ∈ N` | "[M : M∩N] divides z", stated without quotients: every finite family in M can be recombined into N by a matrix whose determinant divides z | Not as such. Mathlib states index as a determinant: `AddSubgroup.index_eq_natAbs_det` (`LinearAlgebra/FreeModule/Finite/CardQuotient.lean:97`), `AddSubgroup.relIndex_eq_natAbs_det` (l.105), `Submodule.natAbs_det_basis_change` (l.84) |
| `ModuleIndex.lean:24,31,37,46,50` `IndexDvd.comap/.trans/.map/.sup/.comp` | pullback; `IndexDvd M N z → IndexDvd N P a → IndexDvd M P (z*a)`; pushforward; span of finitely many images gives `z ^ #s` | multiplicativity of the index | the index is multiplicative in Mathlib: `Subgroup.relIndex_mul_relIndex` (`GroupTheory/Index.lean:125`) |
| `ModuleIndex.lean:68` `IndexDvd.of_det_dvd` | `[ValuationRing O] {A : Matrix ι ι O} (h : A.det ∣ z) (e : map A.mulVecLin ⊤ ≤ N) : IndexDvd ⊤ N z` | a square matrix with image inside N bounds the index by its determinant (Hermite form over a valuation ring) | Smith/Hermite forms exist over PIDs (`LinearAlgebra/FreeModule/PID.lean`); there is no valuation-ring version and no `IndexDvd` |
| `ModuleIndex.lean:55,60` `HasType`, `HasType.prod` | an endomorphism y with yM ⊆ M and [M : yM + pⁿM] dividing p^l, l ≤ c; exponents add over products | elementary-divisor exponents of Hecke operators | no |
| `New/TwistedHecke/ElementaryDivisors.lean:34` `card_le_finrank_translatesIn` | columns of Q with a left inverse R (RQ = 1 on s), whose residues satisfy a condition, number at most the residue-field dimension of that condition | **rank bound mod 𝔪**: residues of a unimodular family are independent | the core is `LinearIndependent.fintype_card_le_finrank` (Mathlib) |
| `ElementaryDivisors.lean:45` `of_pairing` | RQ = 1, w a non-unit, a·w ∣ (βM − a·1); then `IndexDvd ⊤ (im(βQ) ⊔ z•⊤) (a^|E| z^l)` with \|E\| + l ≤ residue dimension | Smith normal form, then the rank bound | the ingredients are in Mathlib; the statement is not |
| `New/Heights/Heights.lean:21` `HeightLe c y` | ∃ H ≠ 0, α, e with ‖σH‖ ≤ eᵅ for all σ : ℂ ≃+* ℂ, ‖ι(H·y_ι)‖ ≤ e^{e_l} at every ℓ-adic ι, and α + Σ_{l<M} e_l ≤ c eventually | a height bound for a family indexed by p-adic embeddings | no (Mathlib has `padicNorm` and `Padic`; there is no height of this kind) |
| `Heights.lean:28` `log_product_formula` | `q.num.natAbs ⊔ q.den < M → log q + ∑_{p<M prime} log (padicNorm p q) = 0` | the product formula for ℚ, in logarithms | assembled from Mathlib (`Nat.prod_pow_prime_padicValNat`) |
| `Heights.lean:65` `HeightLe.nonneg` | `HeightLe c 1 → 0 ≤ c` | **the lower half of the template**: a nonzero algebraic number cannot be small at every place (product formula, via the norm of an algebraic integer) | the finite (ℤ) shadow is `Int.eq_zero_of_abs_lt_dvd` (`Algebra/Order/Group/Unbundled/Int.lean:83`), `Int.natAbs_le_of_dvd_ne_zero` (`Data/Int/Basic.lean:86`) and `Int.one_le_abs` (l.80) |
| `Heights.lean:47` `HeightLe.mul/.prod/.pow` | heights add under products | bookkeeping | n/a |
| `New/Heights/OneDeterminant.lean:129` `one_determinant` | basis x, Gram-determinant conjugates ≤ eᵅ, and at each ℓ-adic j a matrix m with \|j(det m)\| ≥ e^{−e_l}·\|j γ\|^k recombines u(θι)∘x into a j-integral set Λ; then `HeightLe (α + 2δ + k g)` of the squared volume ratio | **the upper half** for one Gram determinant: integrality of pairings (`w`) gives \|j(det Gram)\| ≤ 1 at each finite place | no |
| `OneDeterminant.lean:28` `card_mul_sum_det_le` | see the review note | DEAD for our use (review note §2) | no |
| `New/Endgame/ShortAndEnough.lean:130` `Data.IndexLe` | p-adic index of a family of rows, Σ e_l ≤ δ | index bound in height form | no |
| `New/Endgame/LongForms.lean:63` `Data.integral_forms_long` | rowDim·(h_main − 3L) ≤ … | Theorem C: the lower bound, from integrality and the product formula | no |
| `New/Main.lean:121` `star_inequality` | `D.m * D.remainder ≤ D.logB ^ 2 * D.budget` | the place where the two bounds meet | no |

### 1b. Finite group algebras and characters (question b)

| Source | Statement (abbreviated) | Meaning | Ours |
|---|---|---|---|
| `Lib/General/Groups/CentralProjections.lean:22` `IsCentralProj e` | `IsIdempotentElem e ∧ IsClassFunction e.coeff`, for e ∈ ℂ[H] | a central idempotent of the group algebra | `IsIdempotentElem`, `OrthogonalIdempotents` (`RingTheory/Idempotents.lean`); there is no class-function predicate on `MonoidAlgebra` (grep finds no `IsClassFunction`) |
| `CentralProjections.lean:12` `IsClassFunction.commute` | class-function coefficients ⇒ central | elementary | no (short) |
| `CentralProjections.lean:15` `asAlgebraHom_eq_sum` | `σ.asAlgebraHom e = ∑ s, e.coeff s • σ s` | unfolding | essentially `Representation.asAlgebraHom` plus `Finsupp.sum_fintype` |
| `CentralProjections.lean:26,32,37,41,50` `piTensorElem` and lemmas | ⊗ of group-algebra elements on ∏ G_i; it acts factorwise and kills when one factor kills | product groups | no |
| `Lib/LocalGL/Green/MackeyFormula.lean:242` `IsCentralProj.isChar` | `IsCentralProj e → IsChar (Nat.card G * e.coeff ·)` for finite G | **\|G\|·(central idempotent) is a character** (an integrality statement) | no single lemma; the ingredients are `char_orthonormal` (`RepresentationTheory/Character.lean:144`) and Maschke (`RepresentationTheory/FinGroupCharZero.lean`) |
| `Lib/General/Groups/VirtualCharacters.lean:43` `IsChar.exists_finMean_eq_natCast` | the mean of a character is a natural number | **integrality: (1/\|G\|)Σχ ∈ ℕ** | yes: `FDRep.average_char_eq_finrank_invariants` (`RepresentationTheory/Character.lean:214`); Burnside: `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group` (`GroupTheory/GroupAction/Quotient.lean:267`) |
| `Lib/General/Combinatorics/Average.lean:78,82,86,94` `classInner`, `groupAlgElem`, `IsChar`, `IsIrrChar` | ⟨f,h⟩ = mean of conj f·h; Σ f(g)g; "a character of some FDRep" | wrappers | characters are in `RepresentationTheory/Character.lean` |
| `Lib/LocalGL/Green/FrobeniusOrbits.lean:61` `labelIdem`, `LabelIdempotents.lean:66` `labelIdem_orthogonal`, l.77 `reflectionSum_mul_labelIdem`, l.112-124 `tupleIdem` | Green's irreducible characters of GL_n(𝔽_q), indexed by squarefree "labels" c, give orthogonal central idempotents e_c = (Ξ_c(1)/\|G\|)Σ conj Ξ_c(g)·g; e_c kills twisted transvection sums | **specific to GL_n(𝔽_q)** | no |
| `New/Trace/BadShare.lean:92` `bad_share_le`, l.64 `exists_labelIdem_eq_off_irreducible` | Plancherel share of non-primitive labels ≤ O(1/q) per factor | GL_n(𝔽_q) counting | no |
| `Lib/General/LinearAlgebra/PartialDerivComm.lean:99,103` `heckeFun`, `heckeCoset` | Σ over G/K of f(q)π(q); the Hecke operator of KgK | Hecke operators, **for topological/locally compact G** | Mathlib has `DoubleCoset` (`GroupTheory/DoubleCoset.lean`), with no Hecke algebra and no count \|HgK\| |
| `PartialDerivComm.lean:106,109,135` `classAut`, `DoubleCosets`, `classSum` | Γ ∩ gKg⁻¹; Γ\G/K; Σ_c f(g_c)/\|Γ∩g_cKg_c⁻¹\| | the mass-formula sum over double cosets | the pieces are in Mathlib (`Subgroup`, `MulAut.conj`, `DoubleCoset.Quotient`) |
| `PartialDerivComm.lean:123,128` `exists_eq_map_mul_rep_mul`, `eq_and_eq_one_of_doubleCoset_rep` | every g = e(γ)·r(c)·k; freeness at r(d)K forces c = d and γ = 1 | double-coset bookkeeping | `DoubleCoset.mk_out_eq_mul`, `DoubleCoset.eq` (Mathlib) |
| `Lib/GLn/Dual/ClassSum.lean:108` `smul_classSum_mem` | if every \|classAut g\| divides M, then M·classSum ∈ lattice | **integrality of the mass formula once denominators are cleared** | no, but short to prove with `HasFiniteType` dropped |
| `ClassSum.lean:112` `classSum_le_card_mul_sq` | classSum ≤ #(Γ\G/K)·M² | size half | no |
| `Lib/LocalGL/Green/InductionMean.lean:24,31`, `MackeyFormula.lean:205-305` | Frobenius reciprocity between parabolic induction and block means on GL_n(𝔽_q); Hall ring of class functions | GL_n-specific | no |
| `Lib/LocalGL/Iwahori/HeckeCounts.lean:115` `partialHecke_hyperplane_count` | Iwahori Hecke recursion over p-adic GL_N | p-adic | no |
| `New/Patching/OnePrime.lean:81` `one_prime_first_order` | transfer to a subgroup and a weighted sum mod m | first-order transfer | `MonoidHom.transfer` (Mathlib `GroupTheory/Transfer.lean`) |

**Answer to (b).** There is nothing about permutation modules ℂ[X] of a permutation group, about
multiplicities ⟨1_H^G, χ⟩, or about Hecke algebras End_G(ℂ[G/H]) of a *finite* group. The
generic pieces are:
- central idempotents and characters (`IsCentralProj`, `IsCentralProj.isChar`,
  `exists_finMean_eq_natCast`);
- tensor idempotents on product groups (`piTensorElem`);
- double-coset sums (`classSum`, `smul_classSum_mem`), written for locally compact groups under
  `HasFiniteType`.

All of these are wrappers over facts Mathlib already has (character orthonormality, Burnside,
`DoubleCoset`), or are short to restate for a finite group. The substantial theory (Green's
characters, labels, primitive polynomials, Hall ring, Shintani) is about GL_n(𝔽_q) and has no
graph content.

## 2. The abstract template

**Finite statement.** Let x be an integer and m ≥ 1.

    (upper)  |x| < m,     (integrality)  m ∣ x,     (nonvanishing)  x ≠ 0     ⟹   False.

In Mathlib this is a single lemma, `Int.eq_zero_of_abs_lt_dvd`. It is compiled as
`GrhCompactSurvey.template_contra` in the probe.

The source runs this over a number field, place by place:

- **Nonvanishing.** The quantity is a squared-volume ratio 𝔷θ/𝔷1 of Gram determinants. It is
  nonzero because the family is linearly independent
  (`det_gram_ne_zero_iff_linearIndependent`, used at `OneDeterminant.lean:136`).
- **Integrality (the divisibility side).**
  - Integral pairings are an *input*: hypothesis `w` of `one_determinant`, l.131-132.
  - They give ‖j(det)‖ ≤ 1 at each p-adic place, through `IsIntMatrix.det_mem` (l.141-142).
  - Index losses are charged as `IndexDvd`/`IndexLe`, using `IndexDvd.of_det_dvd`, `of_pairing`
    and the Hecke "types" `HasType`.
- **Size (archimedean).**
  - The Gram conjugates satisfy ‖σ det‖ ≤ eᵅ (`hα`).
  - The theta-lift covolumes are bounded by Theorems A and B (`Data.short_forms`,
    `Data.enough_forms`, `ShortAndEnough.lean:138,173`).
- **Contradiction.**
  - `HeightLe.nonneg` (product formula, `Heights.lean:65`) gives h_main ≤ (V + 2δ)/rowDim
    (`Data.integral_forms_long`).
  - Theorems A and B give (V + 2δ)/rowDim ≤ h_main − m·remainder.
  - `star_inequality` subtracts the two and bounds the remainder. Here the "contradiction" is a
    one-sided inequality, not False.

The source's whole difficulty is to *construct* integral objects whose size is controlled:
theta lifts, Hecke operators with small elementary divisors, and Green idempotents that cut out
good types. The finite template itself is trivial.

## 3. Transfer candidates (ranked; none is a checked reduction)

The ML obstacle (round 16, t4 §9, t5 §6): under H1 with [Q] ≠ 0, every card map at every vertex
moves some vertex off its τ-orbit along every Q-odd cycle (Lemma T). The cards would have to
*force one* fibre-respecting map. Counts are ruled out (walk data are blind; Lemma N).

**C1. Fixed-vertex equivariance through conjugacy of involutions.** Already known: this is
`deep/ideas/i1.md` Idea 2 (R1) in the walk_degenerate sketch directory. It is listed because it is
the only place where this slice's "torsor plus involution" mechanism lands on ML.
- *Mechanism.*
  - Take x ∈ F = Fix(τ). Then τ restricts to both cards, and Iso(G^Q − x, G − x) is a torsor
    under A = Aut(G − x).
  - The involution f ↦ τfτ acts on this torsor. A fixed point is a τ-equivariant card map, which
    preserves every τ-orbit, so ML holds at x.
  - A fixed point exists iff τ and fτf⁻¹ are conjugate in A.
- *First Lean obligation.* `GrhCompactSurvey.exists_equivariant_iff` in the probe (compiled):
  ```lean
  theorem exists_equivariant_iff {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
      (τH : Equiv.Perm V) (τG : Equiv.Perm W) (f : H ≃g G) :
      (∃ g : H ≃g G, ∀ v, g (τH v) = τG (g v)) ↔
        ∃ h : G ≃g G, ∀ w, h (f (τH (f.symm w))) = τG (h w)
  ```
  It is to be instantiated at `Recon.card` (G^Q) x and `Recon.card G x`, with τ restricted to
  `({x}ᶜ : Set (Fin n))`.
- *Integrality attempt, and why it fails.*
  - The parity form ("#fixed points ≡ |A| mod 2, so |A| odd ⇒ ML") is **vacuous**: τ|_{G−x} ∈ A
    is an involution, so |A| is always even.
  - The Sylow form needs τ to be the only A-conjugate of its class in a Sylow 2-subgroup. Nothing
    in H1 supplies this, and t5 §6 says the counterexample profile has every card map in the wrong
    double coset Λ_A τ Λ_A.
  - It also needs F ≠ ∅.
- *Tournaments and hypergraphs.*
  - Tournaments have odd-order automorphism groups, so there is no τ and the route is empty there
    (it does not break; it says nothing).
  - k-uniform hypergraphs: the lemma holds verbatim. So any closure has to come from an input
    specific to graphs.

**C2. Marks (Burnside's table) as the "nonvanishing determinant".**
- *Mechanism.*
  - Two cyclic subgroups ⟨τ⟩ and ⟨τ′⟩ of A are conjugate iff their marks |Fix_{A/K}(·)| agree
    for every subgroup K ≤ A.
  - The table of marks is triangular with nonzero diagonal |N_A(K)/K|. This is a determinant
    that does not vanish.
  - The integrality side would come from Kelly counts of τ-invariant sets (checked
    `L_kelly_fixed_point_parity`, `L_kelly_fixed_point_localization`).
- *First obligation (not drafted).* Equality of marks of τ and fτ_Qf⁻¹ on all A-sets
  {W ⊆ V∖x : G[W] ≅ X}.
- *Why it fails.*
  1. FPK gives equality **mod 2** only, and only for subsets of the whole vertex set (|W| < n),
     not A-set by A-set inside one card.
  2. The A-sets "induced copies of X" are far from all transitive A-sets A/K, so the marks
     available are a proper sub-table. Whether that sub-table separates conjugacy classes of
     involutions is not known to us (UNVERIFIED; Gassmann-type equivalences are the expected
     failure).
  3. The integer data would come from counts, and counts were proved blind to [Q] (round 16
     item 3; CFI necklaces t5 N1).
- *Tournaments.* There are no involutions, so this is vacuous.

**C3. Vertex Nash-Williams with integrality.** This is a different integrality source:
|Aut G| ∣ |Iso(G, H)|, and |Aut G| ≥ 1 is the nonvanishing.
- t4 §9.4 has the identity
  Σ_p I(D_p(G,H); −1) − Σ_p I(D_p(G,G); −1) = (−1)ⁿ(|Iso(G,H)| − |Aut G|).
- If G ≇ H, the right side is ±|Aut G| ≠ 0 and is divisible by |Aut G|.
- *Why it fails.* There is no size bound below |Aut G| on the left: it is a sum over n!
  permutations with no sign. This is the vertex analogue of Müller's 2^{m−1} > n!, which has no
  counterpart for vertex decks (Müller 1977, as cited in CLAUDE.md §3: UNVERIFIED in this repo).
  Already recorded as stopping at t4 §9.4 and §9.5.
- The identity holds verbatim for tournaments, so it cannot close by itself.

**C4. Lattice index of the H1 lattice** (`IndexDvd`, Mathlib `index_eq_natAbs_det`).
- *Mechanism.* Compare the 2-parts of [Fix(τ) ∩ ℤⁿ : 𝒰_ℤ] for G and for G^Q, where 𝒰 is spanned
  by walk vectors and degree indicators.
- *Why it fails.* Lemma N (t4) and round 16 item 3 show that walk data of G and G^Q agree, so
  every lattice built from them is the same for both. This is dead on arrival. Recorded only
  because elementary divisors are the "different integrality source" the task asked about.

**C5. mod-p FPK** (`IsPGroup.card_modEq_card_fixedPoints`, `GroupTheory/PGroup.lean:314`, used in
the probe).
- The checked parity FPK generalises from a common involution to any common p-group of
  automorphisms.
- *Why it is not proposed.* There is no consumer: ML concerns the one involution τ, and p = 2 is
  already checked. This would be an easy bridge without a downstream use, so no step is proposed.

## 4. Porting notes (gate constraints)

The source is not drop-in. Every file depends on project-wide infrastructure, and its idioms
clash with the gate:
- **Forbidden in our proof files:** `attribute [local simp] …` (ModuleIndex.lean:15,
  LabelIdempotents.lean:60), `class IsFaithfulMulChar` (FrobeniusOrbits.lean:29),
  `set_option backward.isDefEq.respectTransparency false` (LabelRigidity.lean:9), and
  `seal Finset.univ …` (CartanIntegrality.lean:8).
- **Custom term syntax.** The source uses `delta%`, `type_of%`, `simp↓` and `using!`. Whether
  these come from the source's own Lib or are core features of Lean v4.35 was not checked
  (UNVERIFIED). Avoid them.
- **Tactics.** `grw` exists in our Mathlib (`Mathlib/Tactic/GRewrite`), and `lia` appears there as
  a known tactic name. Toolchain drift from v4.35 to v4.36 is possible, so recompile everything.
- **Instance plumbing.** `@[simps]`/`@[simp]` on helper defs would need a check against the gate's
  `attribute` rule (UNVERIFIED whether the attribute-bracket form is caught). The source's
  `variable … [@HasFiniteType G _ Γ K _]` style rests on its own class.
- **What is worth porting** (only if a consumer appears):
  - the trivial template (already Mathlib);
  - `exists_equivariant_iff` (compiled; about 10 lines, gate-clean: no attributes, no quotes);
  - a finite-group `classSum` mass formula, if t4 L6's A = A_u·A_v criterion is ever built
    (Mathlib's `DoubleCoset` plus `Subgroup.card_mul_index`, `GroupTheory/Index.lean:293`).

  The GL_n(𝔽_q) character theory, heights and Hecke types should not be ported.

## 5. Bottom line

**Nothing in this slice touches ML.**
- The size-versus-integrality skeleton reduces, in finite form, to `Int.eq_zero_of_abs_lt_dvd`.
  The hard part in the source is constructing integral objects of controlled size from
  automorphic forms, and that has no graph analogue.
- The finite representation theory is Green's character theory of GL_n(𝔽_q). The generic
  remainder is central idempotents, character means in ℕ and double-coset sums, which Mathlib
  already covers or which are short.
- Re-instantiating the template with integrality from Kelly/FPK counts (C2, C3, C4) dies for the
  reasons already recorded: counts are blind to [Q] (round 16 item 3), FPK is only mod 2, and
  the vertex Nash-Williams sum has no size bound.
- The one mechanism that does land on ML (C1, equivariant card maps at a τ-fixed vertex, iff
  conjugate involutions in Aut(G − x)) is already i1 Idea 2. Its parity shortcut is vacuous
  because τ ∈ Aut(G − x).
- There is no next formal obligation from this source. Any C1 follow-up belongs to the existing
  R1 line, and its blocker is mathematical (forcing conjugacy of τ and fτ_Qf⁻¹), not a missing
  API.
