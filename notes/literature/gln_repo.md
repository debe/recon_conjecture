# constantterm/gln (Lean, GL_n Langlands): no candidate for the core found

2026-12-31. Source: https://github.com/constantterm/gln at 9924a353b (129,503 files, Lean v4.34.1, anonymous, two commits).
Not built, not audited; its headline claims (Riemann hypothesis, Langlands reciprocity, more) are UNVERIFIED here.
Nothing below is a result. Read by Opus agents; nobody re-checked their individual verdicts.

## Coverage
- Script index of 1,196,364 theorem/lemma statements (Challenge.lean excluded). Automatic filters: no number-theory or
  topology vocabulary (196,553), only Mathlib identifiers and no duplicates (31,096), finite objects without analysis or ring
  theory (17,380). Those 17,380 were read line by line, long ones cut at about 400 characters.
- Two agents traced proof strategies in the main files.
- **Not judged:** statements removed by the filters, in particular any phrased in the repo's own definitions; most of
  ArtinConjecture; ZilberPink; the internals of PCurvature; parts of SteinbergForms, FineMarks, Reciprocity,
  GrothendieckTeichmuller and DiagonalArgument.

## Verdict: no survivor
Gluing steps are paid for by a global map, group or labelling as input, by infinitely many independent copies, by orders prime
to 2, or by approximation. The card maps f_z supply none of these. Same wall as fields_menu.md: transport, not separation.

| Nearest miss | Why it fails |
|---|---|
| ArtinConjecture/SolubleLayers/TwistPolynomials/Minors.lean:63 hartfiel_loewy: equal labelled principal minors give equality up to diagonal gauge or transpose | needs one labelling; already in r57/signedspec/literature.md section 1 |
| .../TwistPolynomials/Gauge/RelativeGauge.lean: a gauge changing H by bounded rank is constant off few indices | right shape (relative card maps change A_G by low rank), but needs algebraically independent entries, false for 0/1 matrices |
| AnabelianGeometry/AbsoluteGrothendieckConjecture/GenusZeroGluing/MarkedExtensions/Devissage.lean:46: unrelated local conjugators made equal level by level | two global homs as input; the weights are trivial at the prime 2 |
| ArtinConjecture/SolubleLayers/Algebra/PluckerCharts/Rado.lean:51 hall_of_stable: Hall condition with a different permutation per index | needs one common function every permutation respects exactly; output is an inequality |
| Functoriality/Statements/PadicGroups/LocalLanglands/GaloisUniqueness.lean:152 comb: counts of proper sub-chains determine a multiset of chains | the exception is one indecomposable piece of full size, i.e. the connected case |
| AbcConjecture/Foundations/DiagonalArgument/Rearrangement/ClosStages/MatchingTwoColoring.lean:63: two free involutions share a flipped 2-colouring | exact and works at 2, but never uses edges and needs no fixed points |
| AnabelianGeometry/TeichmullerForms/LGroup/Birman.lean eq_conj_of_fill_eq: filling a puncture | one global automorphism as input |

## Lemmas that may serve our library (re-prove from Mathlib; overlap with Mathlib mostly unchecked)
- Trees: an automorphism of a finite tree fixing all leaves is the identity
  (AutomorphicForms/GeneralLinear/NumberFields/LieTheory/CompactLieGroups/DynkinAutomorphisms.lean:17).
- A matrix zero off the rows and columns of E has rank at most 2|E|
  (AbelianVarieties/PadicPeriodBound/JetModuleSystems/SubstitutionMatrices/JetsToModules.lean:67).
- Equal Gram data gives an orthogonal map (ForMathlib/LinearAlgebra/UnitaryFactors/Gram.lean:38).
- Jacobi's complementary minors (ArtinConjecture/AllFields/EveryField/BlockStep/Sheet/Dual.lean:9).
- Equal power traces give equal characteristic polynomials
  (AnabelianGeometry/ReciprocityLaw/GaloisRepresentations/InductionTraces.lean:95).
