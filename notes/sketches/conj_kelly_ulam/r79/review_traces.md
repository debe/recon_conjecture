# Red-team review of r79/traces.md and ColRC.lean

Nothing here is checked. Tags: [lean] compiles locally, [script], [paper] my argument, unrefereed.

**Verdict.** No flaw in the Lean file. Three defects in the prose: the idea is not new (round 14),
claim 4 is wrong as worded, and several history claims in sections 2-3 are false.
**Do not submit the reduction**: the gate rejects it, and it enlarges the open surface without a
consumer.

## 1. Definitions: faithful
- `ColHypo`, `ColIso`, `ColRC` say what the English says. Colours are fixed names; the bijection
  keeps colours; card maps keep colours. The clause d(σx) = c x is real content (the deleted colour
  is given), and is the usual convention. The constant-colour link to `Hypomorphic` is an iff [lean].
- No cheap failure. **`ColRC 3` holds** [lean, `colRC_three`]: a card of order 3 is a single pair,
  so σ itself is a coloured isomorphism. It should no longer be listed as open.
- Rerun of `colrc.py 6`: same counts, only the two violations at n = 2. Independent rewrite
  (`scripts/colrc_review.py`, brute-force canonical forms, named colours not normalised, n ≤ 5;
  at n = 5 only four colour names): no violation for 3 ≤ n ≤ 5, three at n = 2 [script].
- **The truth worry in 4.3 can be settled** [paper]. RC (all n ≥ 3) implies ColRC (all n ≥ 3).
  Let the k classes be numbered. For i < k add m_i pairwise non-adjacent new vertices joined
  exactly to class i, giving G_m and K_m. Induct on Σ m_i that G_m and K_m are isomorphic: Σ = 0 is
  RC; deleting a pad gives the previous case; deleting an old vertex uses the coloured card map. So
  they are hypomorphic, and RC applies. Take m_i = i(n + 1), n the original order. The false-twin
  class of the i-th pads then has size in [m_i, m_i + n]; these intervals are disjoint and every
  class without a pad has size ≤ n. Hence an isomorphism matches the i-th pad classes, and after
  permuting twins it sends pads to pads, so it restricts to a coloured isomorphism G → K.
  The author's obstacle ("the conclusion must match the cards at pad vertices") is the induction
  on the number of pads. Round 36 compiled this device for two marked sets on one graph
  (`r36_cs_of_rc.lean`: `pad_hypomorphic`, `achiral_of_pad_iso`). The general form is not compiled.
  It uses RC at orders above n, so it gives nothing order by order.

## 2. `pointStep`, `colHypo_del`, skeleton: no gap
- `colHypo_del` takes the named vertex and the adjacency match as explicit hypotheses; both are
  discharged in `point_step_type` (singleton colour; `adj_named_iff`). Nothing is hidden.
- For order n + 1 only `ColRC n` is used, at one pair of cards. The degree count needs two vertices
  besides z, so n ≥ 2. `PointStep 2` is vacuous (`ColRC 2` is false). The skeleton calls it with
  n ≥ 3 only; `CoreStep 4` receives `ColRC 3`.
- Recompiled, exit 0, standard axioms. With `colRC_three`: `rc_of_core :
  (∀ n, 4 ≤ n → CoreStep n) → ReconstructionConjecture` [lean].

## 3. `CoreStep`
- At one n it is formally weaker than `ColRC n`. As a family it is not: with `ColRC 3` true,
  (∀ n ≥ 4, CoreStep n) ⟺ (∀ n ≥ 3, ColRC n) (→ is `colRC_of_steps` [lean]; ← is trivial), and
  ⟺ RC by section 1 [paper].
- Every monochrome instance is a core instance. The only known consumer of the hypothesis is a
  vertex (or a set, round 14 Theorem A) named by the cards, and that condition is itself equivalent
  to G ≅ K (section 4). So the hypothesis has no known use on the hard cases. I do not claim that
  no other use exists.
- **Against the four leaves.** Those are together equivalent to RC (round 42, local compile). So is
  the new pair of children. The monochrome child is RC plus a hypothesis: not harder, but without a
  consumer. The multi-coloured child is new, and the skeleton cannot drop it: a minimal coloured
  counterexample may be multi-coloured. None of the checked classes covers it, since they are all
  plain. Open surface: **larger**.
- **It cannot be submitted.** `tools/gate.py:363` rejects a parent that is not `frozen`, and
  `conj_kelly_ulam` is `reduced`. Hanging {monochrome, multi-coloured} under a leaf would pass the
  kernel but replaces one class by the whole conjecture. Adding the hypothesis to a leaf is not
  possible either: the leaf does not supply `ColRC` below n.
- **Recommendation: no submission.** Keep the file as a conditional tool. Reopen it only when an
  argument names a vertex or a set by non-degree data.

## 4. "Some vertex named by all card maps is equivalent to G ≅ K"
- Right if σ and all card maps are chosen together with z: `named_iff` [lean], order n + 1, n ≥ 2,
  given `ColRC n` (so useful from order 4).
- Wrong for a given σ. G = K = C5, σ(i) = 2i: every card pair is isomorphic (P4), yet no z is
  named by any choice of card maps [script]. "Every card map" in 4.3 and 4.4 must read "some choice
  of σ and of one card map per vertex".

## 5. The critique in sections 2-3 of traces.md
1. **"We never induct ... not looking for the marked statement": false.** Round 14 (`t1.md` of the
   `phantom_and_mate` step, 3.3) has Theorem A (anchor descent, for any anchor set Z) and
   Corollary A with cRC(m), including "no class is a singleton". `pointStep` is essentially its case
   Z = {z}, compiled. That sketch left "strengthen the induction framework to coloured graphs" as a
   human decision; `notes/literature/undeepened_lines.md` #18 lists it as "generic; nothing specific
   to ML". Round 30 compiled `exterior_induction_step` with the plain hypothesis. The round-37
   quotation is about that round's open-orbit descent, not all plain induction. True part: no open
   leaf carries an induction hypothesis.
2. **"We look for a row; a column is enough": half right.** The column form is in round 14
   verbatim ("column z of U is empty"). `TwoCardDet` is not a row statement: it says two
   degree-associated cards determine G. `CardOrbitwiseOn` is a row, only up to τ-orbits. A column
   costs the coloured hypothesis; `CardOrbitwiseOn` does not. Omitted: round 30's Latin case, where
   no two filled maps agree at any vertex, closes with no hypothesis (local compile). So both
   extremes are handled and the open part lies between them.
3. **"No averaged residual has ever been typed": false as worded.** Round 65 compiled
   `cycle_even_of_avg` and `datum_of_avg`; the uniform average fails on T8 by script. An average
   over pairs {u, v} for PC+ specifically: I found none.
4. **Splitting:** fair; rounds 41-42 say it themselves.
5. **H1 as a resource:** already used so since round 41 (`cut_of_orbitwise_card`). "One τ-orbit kept
   by every card map" is a different target, but its consumer needs `GColRC (n − 2)`, which is
   neither compiled nor derived from RC. The padding of section 1 does not transfer directly,
   because deleting one pad breaks the swap symmetry.
6. **Neutral prior:** fair as a remark; no content to attack.

Filter 1 is reported honestly: the frame has no graph-specific step.

## Reproduce
- `cd lean && lake env lean Recon/Scratch/r79_traces/ColRC_rev.lean` (exit 0, standard axioms;
  copy in `r79/ColRC_rev.lean.txt`): `colRC_three`, `rc_of_core`, `named_iff`.
- `python3 notes/sketches/conj_kelly_ulam/r79/scripts/colrc_review.py` (about 4 s).
