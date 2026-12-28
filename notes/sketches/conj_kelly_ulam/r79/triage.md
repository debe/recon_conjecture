# Round 79 triage of the cross-field ideas (red team)

2026-12-28. **Nothing here is checked.** Tags: [compiled] = local `lake env lean`, exit 0, axioms
`propext`, `Classical.choice`, `Quot.sound`; [script]; [derived] = paper only.

**Recommendation: fund none.** Six field notes, two ideas (both from `arithgeom.md`). Both lemmas
are true. In both, the missing hypothesis is equivalent to the conclusion it is meant to weaken.

Artifact: `lean/Recon/Scratch/r79_triage/frame_restatement.lean`
(`cd lean && borg schedule run --label r79triage -- lake env lean Recon/Scratch/r79_triage/frame_restatement.lean`,
job J2093, status 0). Not gate-shaped.

| Idea | Verdict | Reason in one line |
|---|---|---|
| Frame continuation (FC) | restatement | lemma true and now proved locally; its trigger forces `comp f z w = 1` (r77) |
| Orbit frame (OF) | restatement | lemma true; the frame form of `CardOrbitwiseOn` is equivalent to `CardOrbitwiseOn`, hence to the leaf |

## 1. FC

- **The lemma holds.** `frameContinuation` [compiled], with the statement copied from `frame.lean`.
  The "about 150 lines" next obligation is therefore done and should not be funded.
- **Flaw: the trigger is the conclusion.** `FrameAgree G K` := there are z ≠ w, card maps f_z, f_w
  and a separating frame B on which they agree. `frameAgree_iff` [compiled]: if G has one pair of
  non-twins and e(G) = e(K), then `FrameAgree G K ↔ Nonempty (G ≃g K)`. The converse takes
  B = V∖{z, w} for a non-twin pair. (No non-twin pair means G is empty or complete.)
- **It is already on record.** The proof shows more than G ≅ K: the two maps, extended by
  hole ↦ hole, are equal everywhere, i.e. `comp f z w = 1`. That is the right side of
  `iso_iff_comp_one` (r77, compiled), listed as dead in the brief. The note's filter-3 defence
  covers the implication FC, not the hypothesis somebody would have to supply.
- **"Weaker hypothesis" is weaker for one given pair of maps only.** As an existence statement
  over maps and frames it is not weaker. The contrapositive (Fix(g_zw) never separates) is a true
  necessary condition on a counterexample with no consumer.
- **The kill test never exercised the hypothesis.** `fc_kill.py`, rerun for n = 3, 4, 5: `hyp = 0`.
  The script skips S = N(z), and the lemma forces exactly that case. So "0 violations" is
  0 violations out of 0 hits. It is consistent with the stronger labelled conclusion, but the
  idea entry should have said so. The n = 6 row was not rerun.
- **Filter 1 passes, but only in the last step.** Continuation holds for any binary relation; the
  edge count then fixes the pair {z, w}. Tournaments fail there (one arc, no count), 3-uniform
  hypergraphs at the n − 2 triples through z and w, infinite graphs at the count. At n = 2 the
  lemma is vacuous (B = ∅ does not separate two vertices).
- **Lean text against prose:** matches. `RareFrame` is a side class, correctly not proposed.

## 2. OF

- **The lemma holds.** `orbitFrame` recompiled (J2090, status 0).
- **The untyped bridge also holds.** `twist_qtrace` [compiled]: with the binders of
  `CardOrbitwiseOn` (r41), every twist by Q ⊆ E(M) keeps all quotient traces. It needs only that τ
  is an involutive automorphism.
- **Flaw: the frame form is equivalent to the blocker.** Take B = V∖{x, τx}. It is τ-closed, avoids
  x, and its separation clause is void for every graph, since only x and τx lie outside.
  `frame_exists` and `frame_iff` [compiled]: for each twist,
  "some card map is orbitwise on some frame" ↔ "some card map is orbitwise".
  So `CardOrbitwiseOnFrame C ↔ CardOrbitwiseOn C`, and the latter is equivalent to the leaf
  (`statement_iff_cardOrbitwise_plain`, r41, compiled there). The two halves are compiled; the
  one-line composition with the r41 file was not typed.
- **What would not be a restatement:** a frame fixed in advance and forced by the deck. The note's
  only source is orbits nameable by degree (degree d on one orbit, none at d ± 1).
  - On C19^5 − v, a graph in the plain class D2H1 (r44; not a leaf member), the degrees are 9 on ten
    vertices and 10 on eight [script], so no orbit is nameable this way.
  - In general "G has a nameable separating frame" is a class `leaf ∧ S` whose negation nothing
    consumes: dead by the brief's rule.
  - Names finer than degree are card refinement, whose residual r68 (`r68/review.md` §5) already
    reduced to the same wall.
- **Filter 1:** no step of the lemma breaks for tournaments; the author says so.
- **Lean text against prose:** matches. The prose omits that the frame always exists.

## 3. Citations

Read: `Open-Homomorphisms…/identification.tex` (proof of `prop:identify-normalized`) and the
outline in `Universal-cover-splitting…/intro.tex`; openai/math manuscripts, UNVERIFIED.
- Uchida: the technique is there (one conjugator for infinitely many primes by finiteness, then
  character detection gives equal pullbacks). There, the infinite supply of places pays for the
  agreement. That is the part with no analogue here, as the note says.
- Universal cover: Hartogs filling, grids of boxes and monodromy are there. Only the
  outline was read, not the proofs.

## 4. The five empty notes

I read the near-miss sections of `algebra`, `combconvex`, `cslogic` and `probphys`, and the gluing
and verdict parts of `analysis`; I did not redo their manuscript reading. I found no idea wrongly
discarded. `SpliceCriterion` (cslogic S1), `pairCover_iso` (analysis) and FC share one shape: a
correct gluing lemma whose trigger is equivalent to G ≅ K.

## 5. What this teaches

- **Test for the next gluing idea, before writing it up:** restrict a global isomorphism to the
  cards. If it satisfies the trigger for some choice of the existential data, "the trigger occurs"
  is a restatement. Only a trigger whose data (z, w, frame) are fixed by G, or named by the deck,
  can be a weaker obligation.
- No fourth weakening of the gluing hypothesis is worth funding. The missing input is a source of
  agreement between two card maps, and none of the six notes has one.
- No dead end was logged and nothing was submitted; that is the coordinator's call.
