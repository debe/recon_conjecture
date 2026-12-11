# GRH-compact survey: second moments, spreading, seesaw and exchange (slice for lemma ML)

Status: **source-level survey, sketch level**. Nothing here is checked. The external source was
read only. It was not built, run or imported. Its GRH claim and its kernel-audit claims are
**UNVERIFIED** by us.

Source: lsernau/grh-lean commit 72fead1, `grh-compact/` (Lean v4.35.0, Mathlib 56a00585).
Below, `src/` means
`/tmp/recon-grh-source.vsIZl7/source/lsernau-grh-lean-72fead1/grh-compact/src/`.

Slice: `New/{Filling,Exchange,Seesaw,SiegelWeil,Weil,DiscreteSeries,RealPlace,Curve,GaloisRep}`
and `Lib/{Weil,SiegelWeil}`, about 30k lines. Two generic helpers outside the slice are
included because the slice is built on them: `New/Heights/OneDeterminant.lean` and
`Lib/General/Groups/Central*.lean`.

Target: lemma ML (`notes/rounds/16.md`, §"What the round learned" item 2; t4 §9 of the
`…walk_degenerate` step). Also the stopping points of
`notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2/t4.md` §9:
- item 4, the vertex Nash-Williams identity, which has no sign;
- item 6, Burnside counting, which is blind to |Aut H|.

**Bottom line in one sentence:** the slice contains no finite statement that touches ML. The
reusable finite content is one Gram identity, one fibre-colouring bound, one orbit-sign lemma
and coset-counting plumbing. All of it is group-theoretic, so all of it holds verbatim for
Stockmeyer's tournaments (§2, §4).

## 0. Reading guide (what the folders are)

`GUIDE.md:9-10` assigns the folders to three main theorems:
- A uses Curve, Columns, TwistedHecke, Core and Seesaw;
- B ("enough forms") uses Filling, RealPlace and DiscreteSeries;
- C uses Heights, Rows, Exchange, Trace, GaloisRep, Forms, SiegelWeil and Weil.

The folders mostly contain arithmetic machinery: unitary groups over CM fields, adelic theta
lifts, Bessel kernels and p-adic jets. The "turns across squares" pattern lives in
`Exchange/CrudeRows` and `Exchange/GridMove`. Its "squares" are seesaw squares of theta lifts,
not 4-cycles of a graph.

Skimmed only, with nothing finite found. Each file's "This file:" line was read.
- `RealPlace`: real-place Bessel kernels; `GramSection` is a unitary section of an open cell.
- `DiscreteSeries`: asymptotic expansions, for example `MinorExpansion.lean:18`.
- `Curve`: p-adic jets of theta products.
- `GaloisRep/LabelUniqueness.lean`.
- `New/SiegelWeil`: theta-tower descents.
- `New/Weil/FockCoeffDecay.lean`.

## 1. Inventory of reusable declarations

Abbreviated statements; file:line refers to `src/`.

| # | Declaration (file:line) | Statement (abbrev.) | Meaning | In our Mathlib v4.36.0? | Deps |
|---|---|---|---|---|---|
| I1 | `inner_sum_sum_eq_card_mul`, `New/Heights/OneDeterminant.lean:22-23` | `(h : ∀ a b, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) : ⟪∑ a, u a, ∑ a, v a⟫_ℂ = card G * ∑ f` (G finite group) | Gram identity for a translate family. If u = v, then `f` has positive type and `∑ f ≥ 0`. | **No** as a lemma. **Ported** in our Scratch (§3); it compiles. | `Group.mulLeft_bijective`, `sum_inner`, `inner_sum` |
| I2 | `Filling.sum_le_of_positive_type`, `New/Filling/Moments.lean:226-229` | `Θ ≥ 0`, `⟪u a, u b⟫ = Θ (a⁻¹ b)`, `Θ`-mass on each Ω ≤ `energy … Ω`, Θ supported on vector fixers ⟹ `∑ Θ ≤ (1+9b⁻⁴)·mainEnergy·b^(−6k·#A)` | Second-moment bound by induction on the set A of places. Each step calls `card_mul_sum_det_le` (dead, see the determinant review). | No. It is bound to `Filling E 𝔰`. | `energy_fixingSet_le` (l.105), `card_mul_sum_det_le` |
| I3 | `Fits.exists_translate_finrank_comap_le`, `Moments.lean:301-308` | unitary ρ, Q with `⟪ρ s Q e_y, Q e_x⟫ = c·amplitudeSum`, central projections g_i ⟹ `IsSpread (R ∘ ρ s ∘ Q) (19/2·b⁻⁴)` | Spread of translates modulo any subspace: **the Filling second-moment statement** | No. It is arithmetic-specific. | I2, I4, I5, `finrank_sub_le_re_inner_dyadSum` |
| I4 | `finrank_sub_le_re_inner_dyadSum`, `OneDeterminant.lean:67-70` | `dim U − ε − ∑‖R P e_x‖² ≤ re ⟪dyadSum b (P e_·), dyadSum b (onb A)⟫` when `P v − R P v ∈ A` on U and `∑ ‖(P*P − 1) e_x‖ ≤ ε` | Hilbert–Schmidt variance inequality. It turns a second moment into a dimension bound. | No. | trace, orthogonal projection |
| I5 | `IsCentralProj.sum_norm_conv_le`, `Lib/General/Groups/CentralConvolution.lean:22-23` | `∑ s, ‖∑ t, e(t) • f(φ t⁻¹ s)‖² ≤ ∑ s, ‖f s‖²` | Convolution by a central idempotent contracts ℓ². | No. Mathlib has no `IsCentralProj`/class-function notion (grep empty). | `IsCentralProj` (`CentralProjections.lean:22`) |
| I6 | `IsSpread` / `exists_few_translates`, `OneDeterminant.lean:90-100` | spread ⟹ some t with `#t·dim V ≤ 5·dim W·log(1+1/η)` and the images of B s, s ∈ t, span `≥ (1−4η)·dim W` | Few translates nearly span. **Dead** for ML (determinant review). | No. | well-founded maximal set |
| I7 | `Data.ramifiedColumns_fill_rows`, `New/Filling/FillingTheorem.lean:22-23` | `IsSpread (goodProjTranslate · ∘ poincare ∘ …) (b²)⁻¹` | The headline Filling theorem: translates of the columns fill the rows. | No. Arithmetic. | I3 |
| I8 | `tsum_le_of_encard_range_le`, `New/Filling/BoxPartition.lean:270-273` | colouring φ with `encard (range φ) ≤ N`, same colour ⟹ R-related, every R-clique has weight ≤ x ⟹ total ≤ N·x | Pigeonhole by fibres. | Not as one lemma. It is about 5 lines from `ENNReal.tsum_fiberwise`/`Finset.sum_fiberwise`. | `tsum_fiberwise` |
| I9 | `tsum_le_of_colouring`, `BoxPartition.lean:276-279` | same, colouring by a quotient `K'/K` of index `relIndex` | Fibres are cosets of a subgroup. | No. | I8, `relIndex` |
| I10 | `coverMultiplicity`, `coverMultiplicity_smul`, `New/Seesaw/IntegralAsCosetSum.lean:17-21` | number of cosets r(S∩A) with `r⁻¹ • t ∈ T`; invariant under `p ∈ S` | Orbit multiplicity of a finite cut, invariant along S-orbits. | No (`Set.ncard` + `QuotientGroup.mk` suffice). | `ncard_smul_set` |
| I11 | `exists_cut_coverMultiplicity_dvd`, `IntegralAsCosetSum.lean:26-32` | finite (S∩A)-stable cut T whose multiplicities divide q^j | Stabiliser index is a p-power (via `isPGroup_iff_card_dvd_pow`). | Ingredients yes: `IsPGroup`, `index_stabilizer`. | profinite levels |
| I12 | `Filling.terms_of_class_spec`, `Filling.tsum_schurIntegral_le`, `New/Filling/ThinClasses.lean:25,48` | sums over `doubleCoset γ (classUnip₀ c) (classUnip₀ c')` | Double-coset decomposition of an orbital sum. | `Mathlib/GroupTheory/DoubleCoset.lean` (`Doset.*`, `doubleCoset`, `mk_eq_of_doubleCoset_eq`, `iUnion_quotToDoubleCoset`). | adelic |
| I13 | `SquareLaw` (structure), `SquareLaw.sum_eq_nextDatum`, `New/Exchange/SquareLawFourier.lean:69-74, 111-114` | `L(kx) = χ(det k) L x`, `L'(yk) = χ(det k) L' y`, partner identity `∑ Ψ L' = c ∑ Φ L` ⟹ `|GL_a|·∑_y p(y) L'(…) = c·|GL_{n⊕b}|·∑_x p⁺(x) L(…)` | **Exchange: one double sum over GL_a × GL_{n⊕b}, evaluated two ways**, via block decomposition (`sum_eq_sum_fromRows`, l.89). | No. Finite matrices over a finite ring. | `IsPartner`, `inclMatrix` |
| I14 | `integral_integral_sum_eq`, `one_square`, `New/Exchange/OneSquare.lean:22-27, 59` | Fubini plus linearity; up-then-down lift ∝ down-then-up | The seesaw square. Analytic. | Fubini is in Mathlib. | theta integrals |
| I15 | `Data.HasRoute`, `hasRoute_succ`, `gridPeriod_climb`, `New/Exchange/CrudeRows.lean:44-47, 52, 109-114` | a route of cost k from path i to path j; cost `4j+2` for one step; composed by induction to cost `2j²` | **Invariance by local moves**: data are transported path to path across squares with multiplicative constants `d`. | Pattern only (induction + `CostsSquares.mul`, `CostOfSquares.lean:22`). | I13, I14 |
| I16 | `eq_one_of_orbits`, `Lib/Weil/Construction/GaussSumSign.lean:12-16` | X a finite abelian group, f with `f (f x) = −x`, F f-invariant with root-of-unity values, `F 0 = 1`, ∑F real, `r ≡ 1 mod 4`, `‖c‖ = 1`, `c r^a = (∑F) r^b` ⟹ `c = 1` | **A sign fixed by orbits of order 4.** X∖0 splits into 4-element orbits {x, fx, −x, −fx}; each orbit sum /4 is an algebraic integer; this gives a congruence mod 4. | No. Ingredients yes: `IsPrimitiveRoot.isIntegral`, `Finset.sum_fiberwise_of_maps_to`. | integrality |
| I17 | `matrixFourier`, `sum_addChar_trace_mul`, `matrix_gauss_sum`, `index_stabilizer_GL_vector`, `Lib/Weil/GaussSum/LocalHomUnit.lean:31,48,73,103` | finite Fourier inversion on `Matrix N a R`; matrix Gauss sum of a primitive det character; `[GL_n(F) : Stab u] = q^n − 1` | Finite harmonic analysis on matrix spaces. | Partly: `AddChar.sum_eq_zero_of_ne_one` (`NumberTheory/LegendreSymbol/AddCharacter.lean:240`), `AddChar.sum_eq_ite` (`Algebra/Group/AddChar.lean:354`). | `AddChar`, `MulChar` |
| I18 | `seesaw`, `New/Seesaw/SeesawTheorem.lean:135-136`; `exchange_theorem`, `New/Exchange/ExchangeTheorem.lean:16` | ∃ c, ∀ ϑ, ∃ good Ψ with ι(𝒫(cφ)) = B^Ψ φ; equal theta integrals over U(V), U(V′) up to L-values | The named seesaw and exchange theorems: adelic, not finite. | No. Out of scope. | whole library |
| I19 | `abs_log_mass_ratio_sub_le`, `Lib/SiegelWeil/Mass/MassRatio.lean:21` | ratio of consecutive Siegel masses Σ 1/|Aut L| | Mass formula: analytic, number-field. | No. Out of scope. | Euler products |

The finite Heisenberg and Weil files (`Lib/Weil/Construction/{FiniteHeisenberg,FiniteVacuum,
FinitePart}`, `MixedModel/NameWeilAction`) are written for adelic lattices and finite
adeles. They were skimmed by their "This file:" lines only. No graph-sized finite Heisenberg
statement was found (UNVERIFIED beyond that skim).

## 2. Transfer candidates (at most 5, ranked)

### C1. Gram / positive-type reading of the Kelly identities (I1, I2 pattern)

**Obstacle addressed:** t4 §9 item 4 has no sign. Can a positive-type function supply one?

**Mechanism:**
- Let 𝓛 be the space of functions on labelled graphs on [n]. Put U_G := Σ_{p∈S_n} e_{pG} ∈ ℂ^𝓛.
- Then ⟨U_G, U_H⟩ = n!·|Iso(G, H)| and ‖U_G‖² = n!·|Aut G|. The matrix coefficient
  `p ↦ [pG = G]` has positive type by I1.
- Let P be the orthogonal projection onto the span of the features
  χ_{W,F}(G′) = [G′[W] = F], for |W| < n.
- ⟨U_G, χ_{W,F}⟩ is determined by ind(F, G). So by the checked Kelly induced count,
  **PU_G = PU_H** for hypomorphic G, H. This is my own derivation (sketch, 4 lines).
- Then G ≅ H ⟺ (1−P)U_G = (1−P)U_H, and |Aut G| = |Aut H| ⟺ ‖(1−P)U_G‖ = ‖(1−P)U_H‖.

**Why item 4 gets no sign:**
- The vertex Nash-Williams sum is Σ_p Σ_{W independent in D_p} (−1)^{|W|}. That is a
  feature-space inner product with weights c_W satisfying |c_W|² = (−1)^{|W|}, which is
  impossible.
- With positive weights, the identity collapses to c_n(|Iso(G, H)| − |Aut G|) = (that same
  number), a tautology given Kelly.
- So **positive type cannot supply the sign**. The indefinite Möbius signs are exactly what a
  Gram argument cannot produce.

**First Lean obligation:** none recommended. A gate-shaped port of I1 compiles (§3), but it has
no downstream consumer in ML. The Kelly-side statement it would feed already exists as checked
`kelly_induced_count`.

**Strongest failure:**
- Every step uses only Kelly's lemma and group translation, and holds verbatim for digraphs and
  tournaments. Stockmeyer's pairs satisfy PU_G = PU_H with U_G ≠ U_H.
- So no positivity argument on this Hilbert space alone can prove ML or the conjecture. It can
  only restate the gap as "the (1−P)-components agree".

### C2. Orbit-sign congruence: FPK for a common p-group (I16, I11 pattern)

**Obstacle addressed:** t4 §9 item 6 (Burnside is blind) and the FPK rigidity gap
(`notes/rounds/16.md` item 4).

**Mechanism:**
- I16 fixes a sign from orbits of order 4. I11 uses p-power stabiliser indices.
- The graph analogue is the standard congruence |X| ≡ |X^P| (mod p) for a p-group P acting on
  X = {W : G[W] ≅ F}, combined with checked Kelly (|X_G| = |X_H|).
- This generalises the checked `kelly_fixed_point_parity` (P = ⟨τ⟩, p = 2) to any common
  p-group of automorphisms. Mathlib has `IsPGroup.card_modEq_card_fixedPoints`
  (`Mathlib/GroupTheory/PGroup.lean:314`).

**First Lean obligation:** `PGroupFPK` in `lean/Recon/Scratch/grh_compact_survey/moments_probe.lean`.
Its statement elaborates; it is **not proved**.

```lean
∀ n, ∀ G H : SimpleGraph (Fin n), Recon.Hypomorphic G H → ∀ p, p.Prime →
∀ P : Subgroup (Equiv.Perm (Fin n)), IsPGroup p P →
(∀ σ ∈ P, ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) → (∀ σ ∈ P, ∀ x y, H.Adj (σ x) (σ y) ↔ H.Adj x y) →
∀ k, k < n → ∀ F : SimpleGraph (Fin k),
  {S : Finset (Fin n) | (∀ σ ∈ P, S.map σ.toEmbedding = S) ∧ Nonempty (G.induce ↑S ≃g F)}.ncard % p =
  {S : Finset (Fin n) | (∀ σ ∈ P, S.map σ.toEmbedding = S) ∧ Nonempty (H.induce ↑S ≃g F)}.ncard % p
```

Estimate: about 150–250 lines, mostly Finset/action plumbing, mirroring the FPK proof.

**Strongest failure:**
- Under H1 the ML counterexample profile has an asymmetric base (`notes/rounds/16.md` item 5).
  The common automorphism group of G and G^Q is then essentially ⟨τ⟩, so p > 2 or larger
  2-groups add nothing.
- The congruence also holds for tournaments (odd p) and for hypergraphs, so it cannot alone
  prove ML.
- The mod-4 refinement in I16 needs σ with σ² = τ acting on both graphs. H1 does not supply
  one.
- Recommendation: do **not** propose this. It is a generalisation with no consumer.

### C3. Exchange identity as double counting over a pair of actions (I13)

**Obstacle addressed:** the gluing by double cosets in t4 §6 (L6, A_u \ A / A_v).

**Mechanism:**
- `SquareLaw.sum_eq_nextDatum` evaluates Σ over GL_a × GL_{n⊕b} in two block orders. Its
  constant `c` comes from an external partner identity.
- The graph analogue is the double count of (card-map pair, automorphism). That is already
  L6 / Burnside, and it is in Mathlib: `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`
  (`Mathlib/GroupTheory/GroupAction/Quotient.lean:267`) and `Doset`
  (`Mathlib/GroupTheory/DoubleCoset.lean`).

**First Lean obligation:** none. The double-coset gluing `unique_copy_gluing` is already
checked (`lean/Recon/Checked/L_conj_kelly_ulam__connected_dominating_or_diam2__unique_copy_gluing.lean`).

**Strongest failure:**
- The nontrivial input in I13 is the partner identity (`SquareLaw.partners`, l.74). It comes
  from the Weil representation, a phase information with no counterpart in graph cards.
- The remaining combinatorics is sign-free. It is blind to |Aut H|, exactly as in t4 §9
  item 6.

### C4. Invariance by local moves (I15: routes across squares)

**Obstacle addressed:** ML asks for one Q-odd cycle Z on which a card map is fibre-respecting.

**Mechanism:**
- `HasRoute` transports a property from path j to path j+1 at multiplicative cost, then
  composes the steps.
- The graph analogue: if the ML conclusion holds for Z and Z′ differs from Z across a Q-even
  4-cycle of M_τ, try to show it holds for Z′.

**Strongest failure:**
- ML is existential: one Z suffices. A transport lemma only moves a solution and never creates
  the first one.
- Lemma T (t4 §4.2) already says the moved set meets *every* lifted Q-odd cycle. So transport
  between cycles is not the bottleneck.
- No obligation proposed.

### C5. Filling spread (I3, I6, I7) for permutation actions: vacuity check, as requested

Take a permutation representation of A ≤ Sym(X), for example A = Aut(card), on W = ℂ^X, with
Q : V ↪ W.

- **Invariant subspaces force failure.** Suppose the A-submodule generated by Q(V) is a proper
  invariant F with dim F < (1−2η)·dim W. Then comap(ρ(s)Q, F) = V for every s, and
  `IsSpread` fails. A permutation module splits into at least #orbits invariant pieces (one
  trivial line per orbit). So spread forces Q(V) to generate almost all of ℂ^X as an
  A-module.
- **Coordinate subspaces.** For Q(V) = ℂ^Y, Y ⊆ X, the conclusion of I6 reads: few
  translates sY cover (1−4η)|X|. That is the elementary Stein–Lovász set-cover bound.
- **Second moment.** The hypothesis I2 needs is mean_s ‖P*ρ(s)P‖²_HS = Σ_{orbits O} |Y∩O|²/|O|
  ≲ |Y|²/|X|. For the trivial group (asymmetric base, the ML profile) the left side is |Y|.
  So the bound fails by a factor |X|/|Y| and the statement is unavailable, not just weak.
- **Non-coordinate Q.** For Q spanned by pair differences ε_j, this is exactly the
  configuration ruled out in `notes/literature/grh_compact_determinant_review.md`.
- **Verdict.** Filling's spread is either elementary (a covering statement) or unavailable for
  the groups ML meets. It never yields a single fibre-respecting map. **Do not recommend.**

## 3. Porting notes

Probe: `lean/Recon/Scratch/grh_compact_survey/moments_probe.lean`. It compiles with
`cd lean && lake env lean Recon/Scratch/grh_compact_survey/moments_probe.lean`: exit 0, no
output.

What the probe contains:
- `inner_sum_sum_eq_card_mul` (I1) and `re_sum_nonneg_of_positive_type`, both fully proved, in
  about 25 lines;
- `PGroupFPK` (C2) as a `def … : Prop`, which elaborates only and is not proved.

The source style collides with our gate in these places:
- **`attribute [local simp]`** (`SquareLawFourier.lean:22,100,197`) is forbidden. Pass the lemmas
  to `simp [...]` explicitly.
- **`structure`** (`SquareLaw`, `IsTidy`, `GradeZeroPart`, `Grading.IsAdaptedBasis`) is
  forbidden. Use an `∧`-conjunction in the hypothesis, or a `def … : Prop` inside the proof
  namespace.
- **Section `variable`s with auto-bound implicits** (for example `{u v : G → H}` used in I1) are
  allowed, but the gate's last-line shape needs explicit binders. Restate them as in the probe.
- **`omit … in`** (`SquareLawFourier.lean:88,92,96,105,141`) is a command, not `#`-prefixed. Its
  status under `ci_policy`/the gate is UNVERIFIED. Avoid it by stating helpers with minimal
  binders.
- **Heavy `grind`/`grw`/`bound` automation and `erw`** with arithmetic simp sets are
  version-sensitive (source pinned to Mathlib 56a00585 against our v4.36.0). The I1 port needed
  one `Finset.sum_comm` that the source's `simp` did without.
- **Notation.** `⟪·,·⟫_ℂ` and `ℂ[G]` come from opened scopes. In gate files write
  `inner ℂ x y` and `MonoidAlgebra ℂ G`. `open … in` is fine, but `scoped` and `notation` are
  forbidden.
- **No double quotes:** none of the surveyed finite lemmas need strings.

## 4. Bottom line

- **Nothing in this slice touches ML.** The slice's "second moment / spread / seesaw /
  exchange" theorems are adelic statements about theta lifts (I3, I7, I14, I18, I19). Their
  finite cores are:
  - a Gram identity (I1);
  - a Hilbert–Schmidt variance bound (I4);
  - an ℓ²-contraction (I5);
  - fibre pigeonholes (I8, I9);
  - coset multiplicities (I10, I11);
  - one finite-ring two-way sum whose content is an external partner identity (I13);
  - an orbit-of-order-4 sign lemma (I16).
- Each is purely group-theoretic or linear-algebraic and holds verbatim for tournaments, so
  none can by itself produce the fibre-respecting card map ML needs.
- **The requested "sign or positivity where §9 has none" does not exist here.** Positive type
  gives Σ_p Θ(p) ≥ 0 only for Gram-type Θ. The Nash-Williams weights (−1)^{|W|} are not of that
  type (C1). With positive weights the identity reduces to Kelly. In the U_G picture, Kelly is
  PU_G = PU_H, and the conjecture is the statement about the orthogonal (1−P) component.
  Positivity controls only norms there, which is the |Aut| gap of §9 item 6 again.
- **Filling spread** is vacuous or elementary for permutation actions (C5), like the already
  dead OneDeterminant route.
- **Smallest honest artifact:** the compiled I1 port and the elaborated `PGroupFPK`, both in
  Scratch. Neither has a downstream consumer, and neither is recommended for `desk.py propose`.
