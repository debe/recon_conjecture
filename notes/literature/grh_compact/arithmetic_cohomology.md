# GRH-compact survey: arithmetic and cohomological machinery vs lemma ML

Status: **literature/API scout, sketch level.** Nothing here is checked, refuted or reduced.
The external source's GRH claim and its kernel-audit claim are **UNVERIFIED** by us: the source
was only read. It was not built, imported or executed, and none of its scripts were run.

Source: `lsernau/grh-lean`, commit 72fead1 (taken from the task; the copy has no `.git`),
`grh-compact/`, Lean v4.35.0 + Mathlib 56a00585. All paths below are relative to
`/tmp/recon-grh-source.vsIZl7/source/lsernau-grh-lean-72fead1/grh-compact/src/`. GUIDE.md:1-24
describes it as a compact rewriting of Alpöge's Lean proof (https://alpo.ge/remark.pdf).

Slice surveyed in detail:
- `New/Selmer` (32 files, 4104 lines);
- `Lib/Cohomology` (45 files, 7124 lines), `Lib/ClassField` (55 files, 6713 lines);
- `Lib/Cyclotomic` (5 files), `Lib/Analytic` (5 files), `Lib/GaloisRep` (32 files), `Lib/CM` (11 files).

Triage only: `Lib/{Adelic,Shimura,PadicHodge,PadicComparison,DiscreteSeries}`, about 31k lines.

Our probe: `lean/Recon/Scratch/grh_compact_survey/probe_cohomology_api.lean` compiles with
`cd lean && lake env lean Recon/Scratch/grh_compact_survey/probe_cohomology_api.lean`, with no
output and exit 0. It is not a result. Its items 5 and 6 are `def … : Prop` statements, which
test elaboration only.

## 0. What the repository already has on this analogy (read before anything below)

The twists-as-H¹ idea is not new in this repository. Most of its finite-group content has
already been mined:
- `notes/literature/fields_menu.md` §7.1(c) contains the paper claim "abelian Ш vanishes": the
  kernel of H¹(M; ℤ₂) → Π_i H¹(M − i; ℤ₂) is zero unless every Q-odd cycle is Hamiltonian. So
  all of ML is the *non-abelian* Ш, twisted by Aut(D̄ − v).
- t4 (walk_degenerate) §4.2, Lemma T, is literally a cocycle argument. A fibre-preserving card
  map on Z̃ defines a 0-cochain S (the swapped pairs) with Q|_Z = δS. So the localisation of
  [Q] at **any single** card is injective *for fibre-preserving maps*.
- `deep/ideas/i5.md` §0, Lemma S, is a Sylow/fixed-point transfer: an equivariant card map
  exists when CO holds. It is **checked** as `found_orbitwise_involution_rigidity`.
- FPK (the Tate-Ĥ⁰ / Smith congruence |X| ≡ |X^τ| mod 2) is **checked** as
  `kelly_fixed_point_parity` and `kelly_fixed_point_localization`.
- The "cuts give isomorphisms" direction is **checked** as `found_matching_twist_iso_cut`.
- `fields_menu.md` §6.1 contains the 𝔽₂ chain-level gluing identity (f2_chain_gluing).

Ledger statuses were read with `desk.py status` / `desk.py list` on the local main checkout.

## 1. Inventory of finite-group / finite-module declarations in the slice

The source's cohomology is **continuous cohomology of topological (profinite) groups with
abelian coefficients, in degrees ≤ 2**. It has no non-abelian H¹ and no torsor API: grep for
`Torsor|torsor|nonabelian|Nonabelian` over the slice returns 0 files. Nothing in the slice
mentions `SimpleGraph`.

| # | file:line | declaration (abbreviated) | meaning | in our Mathlib? | deps / portability |
|---|---|---|---|---|---|
| 1 | `Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean:21` | `def Z1 := … {f \| Continuous f ∧ ∀ g h, f (g*h) = f g + ρ g (f h)}` | continuous 1-cocycles of a representation ρ | discrete/finite case: yes, `groupCohomology.cocycles₁` and `IsCocycle₁` (`RepresentationTheory/Homological/GroupCohomology/LowDegree.lean:276, 496`) | file opens with a global `instance (priority := 100)` (l.17) |
| 2 | same file, l.25, 29, 35, 47, 52 | `d0`, `Z2`, `B2`, `pairMapZ1`, `pairMapH2` | 2-cocycles and coboundaries; functoriality in compatible pairs (φ, u) | yes for discrete groups: `cocycles₂`, `coboundaries₂` (LowDegree.lean:419ff), `Functoriality.lean` | — |
| 3 | `…/DiscreteUnits.lean:23` | `exists_primitive_relation (p : Y →+ ι → ZMod (ℓ^r)) (t : Fin k → ι) (hr : 0<r) (h : card (torsionBy ℕ Y ℓ) * ℓ^(k+1) ≤ ℓ^card ι) : Finite Y → ∃ n, (∀ x, p x ⬝ᵥ n = 0) ∧ (∀ j, n (t j) = 0) ∧ ∃ i, IsUnit (n i)` | dimension count: a vector orthogonal to a small image that vanishes at k prescribed coordinates and has a unit entry | not as such. For ℓ = 2, r = 1 it is a standard `finrank` / dual-annihilator count (`Subspace.dualAnnihilator`) | pure finite algebra, about 20 lines of dense term proof, portable after removing `erw` fragility |
| 4 | `…/DiscreteUnits.lean:44` | `structure DiscreteModule` | discrete Γ-module | `Rep k G` | `structure` is forbidden in our proof files |
| 5 | `…/CupProduct.lean:34, 43` | `pairingAnnihilator`; `card_pairingAnnihilator_mul_card (e : QZ ≃+ C) L : card L^⊥ * card L = card B * Nat.card (b.ker ⊓ L)` | annihilator count for a biadditive pairing into ℚ/ℤ | 𝔽₂ case: via `Module.finrank` of dual annihilators; no ℚ/ℤ-pairing form | needs `QZ` (`CyclicClass.lean:12`, a `def … deriving`) and global `instance`s (l.24, 26, 37, 39) |
| 6 | `…/CupProduct.lean:58, 66` | `cupProduct`, `cupProduct_flip` | Z¹ × Z¹ → H², anticommutative | no cup products in Mathlib's group cohomology (UNVERIFIED negative; grep found none) | continuous setting |
| 7 | `…/SylowReduction.lean:34, 39, 56, 60, 71` | `shapiroZ1`, `shapiroH2`, `shapiro_H0`, `shapiro_H1`, `shapiroH2_injective` | Shapiro maps for an open subgroup U, Fun(Γ/U, M) → M | yes, as a categorical iso: `groupCohomology.coindIso` (`…/GroupCohomology/Shapiro.lean:58`) | — |
| 8 | `…/SylowReduction.lean:96` | `index_smul_eq_zero_of_resH2 : M.resH2 U x = 0 → U.index • x = 0` | restriction–corestriction: the kernel of res is killed by the index | no H²-level res/cores lemma found in Mathlib (UNVERIFIED negative) | abelian, H² |
| 9 | `…/SylowReduction.lean:124`; `Lib/GaloisRep/Hilbert90/TameDescent.lean:120, 161`; `…/UnitaryHilbert90.lean:88` | `hilbert90_unitsRep`, `hilbert90_gl`, `hilbert90_unit`, `unitary_hilbert90_at_level` | Hilbert 90 (units, GLₙ, unitary) | units: yes, `…/GroupCohomology/Hilbert90.lean:83`; GLₙ: no | field/ring theoretic; no graph content |
| 10 | `…/CyclicNorm.lean:79` | `tate_index_formula_norm` | Herbrand-quotient index formula for a prime-degree extension | `FiniteCyclic.lean` has the cyclic periodic complex | field theoretic |
| 11 | `…/TameCocycles.lean:32, 36` | `affineAction := g ↦ addLeft (c g) * toPerm (ρ g)`; `cocycle_apply_inv` | a 1-cocycle defines an affine permutation action | trivial to restate | the only "cocycle as twist of an action" construction in the slice |
| 12 | `Lib/ClassField/GreenbergWiles/ProjectiveCount.lean:16` | `SplitPlaces.card_trivialised_of_isHigmanProjective … : … Nat.card (trivialisedCocycles …) = card V ^ (card ι + 1)` | Euler-characteristic-type count of trivialised cocycles | no | entangled with S-units, Frobenii and the cyclotomic character |
| 13 | `…/GreenbergWiles/SelmerBasic.lean:52, 58`; `Lib/ClassField/Places/SelmerDefs.lean:76, 96` | `selmerZ1`, `selmerZ1.finite_unramified_cocycles`, `selmerModule`, `shaOdd` | Selmer sets: cocycles with local conditions at places | Mathlib has only `RingTheory/DedekindDomain/SelmerGroup.lean` (K^×/n Selmer group) | number fields only |
| 14 | `New/Selmer/BlocksAndCocycles.lean:16, 22` | `obeyingCocycles`, `exists_graph_subrepresentation` | cocycles mod a obeying linear relations; Artin–Rees | no | Noetherian rings |
| 15 | `New/Selmer/TwistTheorem.lean:3-12` (doc) | "tied conditions at new primes shrink Selmer groups" | Chebotarev primes cut Selmer groups down | no | needs Chebotarev; no finite analogue |
| 16 | `Lib/Adelic/Hecke/ClassMean.lean:62, 78, 106`, with `classAut`, `DoubleCosets`, `classSum` at `Lib/General/LinearAlgebra/PartialDerivComm.lean:106, 109, 135` | `exists_transporter`; `card_classAut_out`; `card_classes_eq_classSum (free) : Nat.card (DoubleCosets Γ K) = classSum Γ K 1` | double cosets Γ\G/K and stabiliser-weighted class sums Σ_c 1/\|Γ ∩ g_cKg_c⁻¹\| | `DoubleCoset.Quotient` exists (`GroupTheory/DoubleCoset.lean:79`). **No cardinality lemma** in that file (28 lemmas, none about card). Finiteness is not an instance; probe item 3 derives it | `class HasFiniteType` (l.36) and `scoped … attribute [instance]` (l.42, 45), both forbidden; topological hypotheses throughout |
| 17 | `Lib/GaloisRep/BaseChange/OrbitClassSum.lean:123` | `classSum_card_orbit` | class sum of orbit counts = class sum of 1 for the stabiliser pair | no | `HasFiniteType`, topology |
| 18 | `Lib/Analytic/PolyaVinogradov/PolyaVinogradov.lean:22, 30` | `norm_gaussSum_of_isPrimitive : ‖gaussSum χ stdAddChar‖ = √q`; `polya_vinogradov (h : χ ≠ 1) X : ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2*√q*(1+log q)` | Gauss sums and the Pólya–Vinogradov inequality | Gauss sums: yes (`NumberTheory/GaussSum`); Pólya–Vinogradov: not found | global `attribute [simp]` at l.14 is forbidden for us; content is about Dirichlet characters, not graphs |
| 19 | `Lib/DiscreteSeries/FlenstedJensen/RepresentationDefs.lean:138`; `Lib/DiscreteSeries/Rigidity/CasimirBound.lean:114` | `exists_equiv_of_card_neg` (sign vectors with equal counts of −1 are related by a bijection); `card_lt_add_card_gt_add_one` | small finite bookkeeping | yes (`Equiv.ofFiberEquiv`; our checked fibre-matching helper) | nothing new |

Not in the slice:
- `Parameters.IsSparse` does not occur anywhere in the source; grep for `IsSparse` returns nothing.
- Behrend sets are used only in `New/Data/DataExist.lean:6-14`, outside this slice, through
  Mathlib's `Behrend` namespace (citing Shapira, Acta Arith. 2006; Behrend, PNAS 32, 1946;
  REFERENCES.md:33, 183).
- No pigeonhole or zero-density counting lemma with finite combinatorial content was found:
  grep for `pigeonhole|exists_ne_map_eq_of_card_lt` returns 0 hits.

Triage of Adelic, Shimura, PadicHodge, PadicComparison and DiscreteSeries: a grep for
statement lines with `card` gives Minkowski/lattice-point `encard` bounds (`Lib/Adelic/Reduction/*`),
torsion of theta groups (`Lib/Shimura/*`), and the double-coset mass material of row 16.
Apart from rows 16, 17 and 19, there is **no finite combinatorics that is not tied to
number-field, measure or analytic types.**

## 2. The twists-as-H¹ / deck-as-Selmer dictionary, and where it breaks

| arithmetic | reconstruction (signed-cover setting of t4/t5, H1) |
|---|---|
| object X over K, Galois group Γ | G on Fin n, with involution τ, decorated quotient D̄ = M_τ |
| twisted forms of X ↔ H¹(Γ, Aut X) | aligned hypomorphs G^Q ↔ [Q] ∈ H¹(M_τ; ℤ₂) (t2 §5.1; `found_matching_twist_normal_form`) |
| trivial class ⇒ X' ≅ X | [Q] = 0 ⇒ G^Q ≅ G (`found_matching_twist_iso_cut`, checked) |
| places v, localisation res_v | cards x, restriction to M_τ − (pair of x) |
| Selmer set = global classes with res_v ∈ L_v for all v | {[Q] : G^Q − x ≅ G − x for all x} |
| Ш = ker(H¹ → Π_v H¹_v) | SCL asks: is this set {0}? |
| two-set Čech H¹ = Aut(U₁)\Aut(U₁∩U₂)/Aut(U₂) | t4 L6: twists of an anchored pair = A_u\A/A_v |
| Ĥ⁰(ℤ/2, X), Smith/Herbrand | FPK: \|X\| ≡ \|X^τ\| mod 2 (checked) |
| restriction to a Sylow subgroup (row 8) | Lemma S: an odd index makes the card map equivariant (checked) |

**What it buys, and it is already bought.** The abelian part of the analogy is complete:
- Lemma T says the localisation at one card is injective for fibre-preserving local data;
- abelian Ш vanishes (fields_menu §7.1(c); probe item 6, `AbelianShaHamiltonian`, elaborates as a
  statement; it is immediate from the cut hypothesis on the deleted graph containing the cycle);
- L6 is exactly two-set Čech H¹.

**The exact break.** In descent theory the local condition at v is "X' ≅ X over K_v **as a
form**", that is, by an isomorphism compatible with the structure being twisted. In
reconstruction the local condition is "G^Q − x ≅ G − x **as bare graphs**". A card map need not
respect the cover structure: it need not map τ-orbits to τ-orbits, nor induce the identity on
M_τ. ML is precisely the statement that the cards force one fibre-respecting map. The "local
class" of a card is therefore not an element of H¹(M_τ − i; ℤ₂). It lives in the non-abelian
set Iso(G^Q − x, G − x) modulo Aut(G − x), which is unrelated to H¹(M_τ − i; ℤ₂) unless CO holds
(Lemma S). Three structural failures follow, each fatal to a Selmer-style counting argument:
1. **There is no presheaf of automorphisms.** An automorphism of G − x restricts to G − x − y
   only if it fixes y. Aut is functorial only on stabilisers. So there are no Čech cocycles for
   covers by more than two cards: the triple-overlap condition is undefined. In the t4 anchoring
   language, f_w(V∖{w,w'}) = V(H)∖{σw,σw'} fails in general.
2. **The twist set is a pointed set, not a group.** Double cosets Λ\A/Λ (t5 Prop DC) carry no
   group law, no exact sequences and no duality pairing. Every counting tool in the slice needs
   abelian coefficients and a perfect pairing into ℚ/ℤ: Greenberg–Wiles (row 12), annihilator
   counts (row 5), Herbrand quotients (row 10). None applies.
3. **There is no descent datum.** A hypomorphism is a family of card isomorphisms with no
   compatibility on overlaps. If compatibility on 2-deleted overlaps held, then for n ≥ 3 the
   cards would determine G trivially, since edges are seen at level 2. The whole conjecture sits
   in the incompatibility, which is exactly what H¹ formalism assumes away.

**Warning test.**
- *Tournaments.* L5/L6 and the double-coset gluing hold verbatim (t4 §10). Stockmeyer's
  hypomorphic, non-isomorphic tournaments (1977) therefore show that no argument using only
  "twists = double cosets + local isomorphism counts" can force triviality. The τ-based ℤ₂ layer
  is vacuous for tournaments, because their automorphism groups have odd order: it neither
  helps nor breaks there.
- *k-uniform hypergraphs, k ≥ 3 (Kocay 1987).* The twist sits in a vertex link. The coefficient
  object is a (k−1)-graph, not ℤ₂ on edges, so the "1-dimensional cochain" structure behind
  Lemma T is missing.
- *Infinite graphs (Fisher 1969; Bowler–Erde–Heinig–Lehner–Pitz 2017, locally finite trees).*
  H¹(M; ℤ₂) is infinite-dimensional and FPK-type parity counts are meaningless.

These failures are consistent with an argument that must use the symmetry of graph adjacency
and finiteness. They are not evidence for or against ML. The literature facts are as cited in
CLAUDE.md §3; their primary sources were not re-checked here (UNVERIFIED in this note).

## 3. Transfer candidates (ranked; none addresses ML directly)

1. **Finite double-coset size/mass formula.** Mathlib gap; the source's row 16 is a topological
   relative.
   - *Obstacle addressed:* t5 §6 profile ("every deletion creates a fibre-breaking isomorphism
     in the wrong double coset Λ_A τ Λ_A") and t4 L6's mass criterion A = A_uA_v ⇔
     \|A\|·\|A_u∩A_v\| = \|A_u\|·\|A_v\|.
   - *Mechanism:* count wrong-coset isomorphisms per card with stabiliser weights, then sum over
     cards (FPK style).
   - *First obligation* (elaborates; probe item 5, `DoubleCosetCardFormula`):
     `∀ (A : Type) [Group A] [Finite A] (H K : Subgroup A) (g : A), Nat.card (DoubleCoset.doubleCoset g (H : Set A) K) * Nat.card (H ⊓ K.map (MulAut.conj g).toMonoidHom : Subgroup A) = Nat.card H * Nat.card K`.
   - *Strongest failure reason:* no consumer.
     - `unique_copy_gluing` is already checked in its explicit factorization form.
     - A count constrains how many cosets there are, not which coset a given card map lands in.
     - Tournaments share the identical double-coset structure, so it cannot decide hypomorphism
       by itself.
2. **𝔽₂ dimension count for a defect-avoiding Q-odd cycle.** Source analogue: row 3
   (`exists_primitive_relation`) and row 5; use Mathlib `finrank`/`dualAnnihilator` instead.
   - *Obstacle addressed:* the f2_chain_gluing identity Q(Z) = Σ_x σ(defect of f_x on Z̃)
     (fields_menu §6.1). ML follows if some Q-odd Z has every defect term zero.
   - *First obligation:* for M on Fin m, an edge set D and Q: if Q restricted to M.deleteEdges D
     is not a cut, then some cycle of M.deleteEdges D is Q-odd. The two other options are a
     rank bound or the plain M.deleteEdges D form; it is the same statement shape as
     `AbelianShaHamiltonian`.
   - *Strongest failure reason:* Lemma T says each card's moved set meets **every** lifted Q-odd
     cycle, so the defect supports are never small. A dimension count needs smallness, which the
     residual explicitly lacks.
3. **Restriction–corestriction / inflation–restriction at the quotient.** Source: row 8, abelian
   H² only.
   - *Obstacle addressed:* after Lemma S the kernel sits in the extension
     1 → E → C_{Aut(G−x)}(τ) → Aut(D̄ − x, [σ]) → 1. Cameron 1977 (fields_menu §5) frames the
     lifting obstruction cohomologically.
   - *First obligation (not drafted):* an automorphism ρ̄ of the unsigned decorated quotient of
     G − x lifts to a τ-commuting automorphism of G − x iff ρ̄*σ − σ is a cut. This generalises
     `found_matching_twist_iso_cut` from ρ̄ = id.
   - *Strongest failure reason:* even a perfect lifting criterion only restates ML on the
     quotient, where FP2/pinned classes (`found_pinned_*`, checked) already live. It does not
     produce the needed ρ̄, and it is non-abelian at exactly the point where the source has only
     abelian tools.
   - Before drafting, check that the checked `found_pinned_normal_form` and
     `found_pair_deletion_descent` do not already contain it. Only their titles were read here.

There are no candidates 4–5 worth listing:
- Pólya–Vinogradov and Gauss sums (row 18): graphs carry no multiplicative character structure.
  The nearest object, Hadamard signatures on K₄,₄, is already a recorded walk-blind dead end
  (round 16 item 3).
- Behrend sparse sets: no role. The deck gives exact counts, not density statements.
- Hilbert 90, Greenberg–Wiles and the Chebotarev-driven Selmer shrinking (rows 9, 12, 15): no
  finite-graph analogue of Chebotarev, that is, no supply of "auxiliary places" with prescribed
  local behaviour. Our places are exactly the n cards.

## 4. Porting notes (gate: no `attribute`, global `instance`, `structure`, `class`, `notation`, most `set_option`, `#`, double quotes)

Blockers in the source:
- global `attribute [simp]` (`PolyaVinogradov.lean:14`) and `attribute [local simp]`
  (`CupProduct.lean:30`, `TameCocycles.lean:28`, `ProjectiveCount.lean:10`);
- global `instance` (`ContinuousCocycles.lean:17`, `CupProduct.lean:24-39`,
  `CyclicClass.lean:14-16`);
- `structure DiscreteModule` (`DiscreteUnits.lean:44`) and `structure SplitPlaces`
  (`SelmerBasic.lean:94`), plus global `instance`s at `SelmerBasic.lean:36, 39`;
- `class HasFiniteType` with `scoped … attribute [instance]` (`ClassMean.lean:36-45`);
- `def QZ … deriving` (`CyclicClass.lean:12`);
- `seal` (`FitTwists.lean:14`);
- `include`/`omit` (allowed, but they need section variables).

Proof style: dense `grind`/`erw`/`aesop` terms tuned to Mathlib 56a00585 (v4.35.0). They are
likely to break on our v4.36.0 pin. Expect to re-prove, not copy.

Workable pattern: inline everything as `Subgroup`/`Finset`/`Nat.card` statements, pass
`Finite` instances explicitly (probe item 3: `Finite.of_surjective (DoubleCoset.mk H K) …`), and
use `open Classical in` for decidability. Do not use `local attribute`.

Mathlib anchors that already work in our toolchain (probe items 1, 3, 4):
- `groupCohomology.IsMulCocycle₁`, which needs `[CommGroup M]`; a non-abelian M fails with
  `failed to synthesize CommGroup (Equiv.Perm (Fin 3))`;
- `DoubleCoset.mk` and `DoubleCoset.Quotient`;
- `IsPGroup.card_modEq_card_fixedPoints` applied to `Subgroup.zpowers τ` with τ² = 1.

## 5. Bottom line

**Nothing in this slice touches ML.**
- The source's cohomology is abelian, continuous and number-theoretic.
- Its Selmer machinery is driven by Chebotarev primes and Poitou–Tate-style duality, neither of
  which has a finite-graph counterpart.
- Its only finite group-theoretic pieces (double-coset class sums, Shapiro, res–cores, an 𝔽₂-type
  dimension count) either exist in Mathlib or are short to state directly, and none has a
  downstream consumer on the ML path.

The twists-as-H¹ / deck-as-Selmer analogy is exact for the abelian layer, and that layer is
already exhausted in this repository: Lemma T, FPK (checked), Lemma S (checked), the cut
direction (checked), and the paper claim that abelian Ш vanishes. It breaks exactly where ML
lives. Card maps are bare-graph isomorphisms, not isomorphisms of forms, so the local classes are
non-abelian, carry no restriction maps and no group law, and Selmer-style counting has nothing to
act on. Tournaments (Stockmeyer) confirm that the double-coset layer alone cannot decide
hypomorphism.

Recommendation: do not spend builder time porting any of the slice. If any candidate is wanted,
take #3, a quotient lifting criterion generalising `found_matching_twist_iso_cut`, and only after
checking it is not already inside the checked `found_pinned_*` steps. Even then it restates ML
rather than proving it.
