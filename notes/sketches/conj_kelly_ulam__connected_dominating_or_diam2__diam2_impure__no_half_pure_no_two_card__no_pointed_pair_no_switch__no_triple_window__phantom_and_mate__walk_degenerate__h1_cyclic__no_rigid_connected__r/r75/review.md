# r75 red-team review: closure chain of r74 (pc, tw, forest) and r75 (det, rigid)

Nothing here is checked. These are local compiles and script evidence. No gate run, no desk
write, no git, no borg. Files: `r75/rev/` (`rev_check.py` + log, `redteam_tame.py` + logs,
`r75rev_probe_tail.lean.txt` + compile log). Probe source:
`lean/Recon/Scratch/<R>/r75rev_probe.lean`. It concatenates r74_forest, r75_rigid and r75_det,
each in its own section, and adds the composed theorems. It compiles with exit 0, no sorry and
standard axioms.

## Verdict summary

The soundness of the closure chain holds up. I found no Lean mismatch and no circularity.
There are two framing flaws (F1, F2) and one scope gap (F3).

## 1. leaf_core22_D and the redundancies: no flaw

- I recompiled r74_forest, r75_rigid and r75_det: exit 0, 0 errors, axioms all within
  {propext, Classical.choice, Quot.sound}.
- `leaf_core_D` uses `⟨_, rfl, …⟩` against the real D-leaf statement module. I split the
  `desk.py status` text into its 26 conjuncts. CoreD's position 13 is C16 and position 21 is
  C24, so `coreD_iff_22` drops the correct conjunct.
- `c16_of_c24` is correct. If an H1 involution τ had an acyclic matching graph, every
  Q ⊆ E(MG) would be a cut (`forest_cut`). So τ would witness the existential that C24
  negates, and the tie and fractional hypotheses go unused.
- C3, C6 and C13 come from C5, C15 and C16 inside the kernel-checked ↔ of `leaf_core_D`.
  C24 is a conjunct of CoreD22, so there is no cycle.

## 2. PCat and C11: no soundness flaw

- `PCat` matches C11 string for string. C11 is the verbatim `¬ (…)` of the checked
  `…__slice_determined` class body (text compare). C7 and C10 are the verbatim negations of
  the checked `pointed_pair_asymmetric` and `pointed_triple_window` bodies.
- `c11_of_coreD` is a kernel projection. `pcat_of_det` and `pcat_of_detP` use no H1.
- The probe's `leafD_of_orbP` compiles. It derives the frozen D-leaf statement from the
  r75 residual.
- **F1 (framing).** As typed, with `CoreD` as hypothesis, the residual is *equivalent to
  CoreD = ∅*. This is [local] `det_residual_iff_empty`, and the reason is that C11 already
  excludes every TwoCardOrbP pair. So the content of TwoCardOrbP cannot affect whether the
  residual is true.
- The r74 residual (TwoCardDet) and the r75 residual (TwoCardOrbP) are the same proposition
  ([local] `det_residual_iff_orbP_residual`). The det handoff §0.2 says "strictly weaker
  residual". That is wrong at the residual level: OrbP is weaker only as a pair predicate.
- The obligation is a restatement of emptiness, not a reduction. The informative form would
  be "positive conjuncts ⇒ ∃ OrbP pair", and it is not typed.

## 3. W3, TameTriple and C10: no flaw, with a scope gap

- `W3` is rfl-equal to the trusted `pointed_triple_window` class body, and that step is
  checked. C10 is `¬ W3` (text), so the polarity is correct.
- `TameTriple` is the W3 automorphism clause verbatim, plus T1 = ∅, which implies
  |T1| < |T2| because (u, v, w) ∈ T2.
- The probe's `leafD_of_tame` compiles: ResidualTameTriple ⇒ the frozen D-leaf statement. It
  uses C0, C1, C2, C15, C16 and C10 of CoreD by defeq. The same holds for `leafD_of_rigid`.
- **F3 (scope).** ResidualTameTriple covers the D leaf only, because it assumes D2. Nothing
  covers the E leaf (dominating edge).
- **F2 (caveat to the handoff line "any of the 22 Core conjuncts may be added without
  loss").** Adding C10 (or C11 to an OrbP form) makes the residual trivially equivalent to
  emptiness again (`tame_with_c10_trivial`).

## 4. Witnesses: all reproduced, scripts and an independent checker

I reran `verify_tw4.py`, `chain.py hz 4 8`, `chain.py half 6` and `k10_pair.py`, and got
identical output. `rev_check.py` is my own transcription from the Lean texts. It does not
import the r44 evaluator or any r74/r75 script. It enumerates all automorphisms, so C16 is
checked over every H1 involution, the identity included.

| Graph | Positive conjuncts | Other claims checked |
|---|---|---|
| TW4 (n = 17, \|Aut\| = 32) | all hold; exactly one H1 involution; cyclic MG | twins (8,9), (10,11), (12,13), (14,15); TameTriple at (0,1,8): \|T1\| = 0, \|T2\| = 4, automorphism clause holds |
| hz(4,8) | all hold (D line) | no T+ witness over all ordered pairs |
| half(6) | all hold on the E line (dominating edge); D2 fails (diameter 3) | outside T+ |
| K10 | all hold | at (12,14): S2 = {(12,14)}, S1 = {(13,15),(15,13)}, τ fixes 12–15 |

More K10 detail:
- TwoCardDetP fails at (13,14) for exactly one N = {6,7,10,11,14}. I enumerated all N, with
  no triple machinery.
- K10 has a T+ witness at (0,4) and a TameTriple at (0,1,12).

ResidualRigidTriple:
- [local] `not_rigidTriple_of_four_twins` applies to TW4, so ResidualRigidTriple is false,
  provided TW4 satisfies its hypotheses.
- Those hypotheses, H1 in particular, are verified only in Python with exact rationals. There
  is no Lean certificate.
- Wording: say "contradicted by evidence", not "false". It is a candidate Prop, not a ledger
  step.

## 5. Residuals: weaker than the leaf, or a restatement?

- **The OrbP / Det residuals** are a restatement of CoreD = ∅ (F1). That is strictly
  stronger than S_leaf, which only needs reconstructibility.
- **ResidualTameTriple** is a genuine positive-conjunct claim, strictly stronger than D-leaf
  emptiness. It is not circular:
  - its consumers use no H1 and no residual;
  - `CardIsoWalkEq` is proved (`cardIsoWalkEq`), not assumed;
  - the axioms are clean.
- **Risk shared by both routes.** Emptiness is stronger than S_leaf. If the core has a
  reconstructible member, every residual of this type is false while S_leaf may still be
  true.
- **Search, claim "positives ⇒ TameTriple"** (`r75/rev/redteam_tame.py`, Lean-faithful
  transcription):
  - `small_graphs.py counterexample --n-max 7 --random 2000 --random-n 8 9 10`: NO WITNESS,
    but vacuous. There are 0 positive-conjunct graphs at n ≤ 7, and random graphs are
    asymmetric.
  - Random τ-invariant graphs, n = 8–14, 400 seeds each: 181 positive-conjunct graphs, and
    every one has a tame triple. No witness.
