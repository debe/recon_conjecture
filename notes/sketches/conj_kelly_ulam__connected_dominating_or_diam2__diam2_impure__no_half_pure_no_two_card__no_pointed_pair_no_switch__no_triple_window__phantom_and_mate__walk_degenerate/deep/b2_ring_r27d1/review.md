# Red-team review of r27d1 (`namespace B2Ring`, source.lean lines 2293–2915)

Nothing here is checked. This review covers a local Scratch draft. Finding no flaw only hands the
work on for development; it does not accept the mathematics.

## Reproduction

- `source.lean` and `lean/Recon/Scratch/<s>/b2_ring_r27d1.lean` are byte-identical (SHA-256
  `c197b2d2…`).
- The probe `review_probe.lean` is the source with its `#print axioms` lines dropped, plus a review
  block at the end. Compiled with `lake env lean`: exit 0, 0 errors, standard axioms only (see
  `review_compile.log`). This also reproduces the whole source.
- The probe checks:
  - R1 (by `rfl`): `Recon.ReconstructionConjecture` and `Recon.Reconstructible` unfold to the
    `Basic.lean` definitions. The source declares no `Recon` namespace, so there is no local
    look-alike.
  - R2 (by `rfl`): `B2Window.twist G τ Q`, as used in `ring_not_iso`, is definitionally equal to
    the setting's let-bound `twist Q`.
  - R3 (`review_agreement_is_negated_separation`, compiled): see section 2.

## 1. `ring_not_iso` / `ring_not_reconstructible` / `ring_empty_of_conjecture` (l.2431–2456)

**Lean faithfulness: no flaw found.**

- **Hypomorphism.** `ring_not_reconstructible` (l.2448) applies `hR (twist G τ Q) ⟨Equiv.refl _, hc⟩`.
  `hc` is the setting's card binder `∀ v, Nonempty (card G v ≃g card (twist Q) v)`. With
  `σ = refl` this is literally `Recon.Hypomorphic`.
- **Non-isomorphism.** `ring_not_iso` uses `iso_twist_cut` and `hnc` (non-cut) and nothing else.
  The ring data (A, C, E, F, `hodd`, `hmin`, `hexh`) are unused, as the "every `P`" claim says.
- **`iso_fiber` (l.2339).**
  - Walk rows of the twist equal those of `G` (`walkRow_twist`, from r26d2).
  - Walk rows are isomorphism invariants (`walkRow_iso`, induction on `walkRow_succ`).
  - Distinct lower representatives are separated by a walk row or by the degree (`h1_split`,
    from integral H1).
  - Hence `min (φ x) (τ (φ x)) = min x (τ x)`.
- **`iso_twist_cut` (l.2366).** `S = {i | φ i = τ i}`. For an `M`-edge `{i, j}`, the four
  orbit-preserving cases of `(φ i, φ j)` give `s(i,j) ∈ Q ↔ i, j on different sides of S`. The
  conclusion is the setting's `cut S` verbatim. It does not need `hc`.
- **Is it suspicious that this is so strong? No.**
  - The setting contains an identity-aligned hypomorph (`hc`) and a non-cut `Q` (`hnc`).
  - "iso ⇒ cut" turns any instance into a pair that is hypomorphic but not isomorphic.
  - The conclusion is strong only because the hypotheses are already a counterexample shape.
- **Is it new? Not as mathematics.** It was already stated in earlier notes:
  - `deep/product_pattern_ring/review_r25d_1.md:31`: "The checked iso_cut makes every instance a
    counterexample to the conjecture."
  - `deep/ideas/r25/i4.md:14–22`: "No counterexample is possible short of a counterexample to
    RC". That note flags the remaining real-vs-integral H1 fidelity gap (O1).
- **What is new is the Lean bridge.**
  - `iso_fiber` and `iso_twist_cut` close i4's O1 gap locally, in the setting's integral-H1 form.
    The checked `S_found_matching_twist_iso_cut` states H1 as "τ-even ℝ-functions lie in the
    span". Mathematically the two forms are equivalent: the constraints are rational and
    orthogonal complements are dual. They differ in Lean.
  - The bridge drops the partial-swap formula for `φ`. The checked statement has it; it is not
    needed here.
  - This bridge is the most reusable artifact of the round. It could be proposed as a `found`
    root (ISO under integral H1), independent of the ring.
- **The r26d2 review's suggestion is closed.** Its "Toward inhabitedness: construct a single
  explicit instance" (`../b2_leading_r26d2/review.md:156`) should not have been offered. The r25
  notes above already ruled it out, and r27d1 now formalizes why.
- **`ring_empty_of_conjecture`** is `RC → (setting → False)`. It is correct and harmless, and it
  is circular as a route, as the handoff says.

## 2. `RingTwinAgreement` / `agreement_iff_empty` (l.2882–2908)

- **Both directions compile.**
  - (→) The agreement for all `k < n/2` is fed into `walk_krylov`, which contradicts the
    separator `hpn` from `ring_twin_budget`.
  - (←) Ex falso, because both sides are guarded by `0 < e → 0 < f`.
- **No hidden vacuity on the binders.**
  - `xt` and `xf` are pinned by `(RA s)[1]? = some _`.
  - `RA = fun s => (A s).support` and length 2 force index 1 to be the middle vertex
    (`winding_data`, `hsA`).
- **Finding V2 (framing, not a Lean flaw).** `RingTwinAgreement` is the negation of a compiled
  consequence of the setting, restated as a positive Prop.
  - Compiled in the probe as `review_agreement_is_negated_separation`.
  - It is equivalent to: in the setting, there is no `k` with `2(k+1) ≤ n` and
    `walkRow G k xt ≠ walkRow G k xf`.
  - `ring_structure` item 3 asserts exactly such a `k` in every instance.
  - So the "next blocker" says "the compiled separator does not exist". This is the same pattern
    as finding V1 of the r26d2 review (`RingSeparationBudget` ⇔ emptiness). Its being one-sided
    and free of existentials hides no reduction in difficulty.
- **"As strong as the conjecture for ring-type twists": acceptable with one qualification.**
  - It is equivalent to the non-existence of counterexamples of this exact ring shape: p = q = 2,
    e, f > 0, with the minimality data `hmin`/`hexh`.
  - It is implied by RC (`ring_empty_of_conjecture`), and it does not imply RC.
- **Prose error.** Handoff line "the only asymmetric input is integral H1" is wrong. H1 is a
  hypothesis on `(G, τ)` alone and does not mention the A-routes, so it is symmetric under
  `A true ↔ A false`. The setting is fully symmetric under that exchange, and so is the
  conclusion of `RingTwinAgreement`.

## 3. Bounds and indexing

All the checks below are correct. No off-by-one was found.

- **`ring_order_bound` (l.2532).**
  - `W true true` is a cycle of length `L = e + f + 4` (from `hl`, using `hA2`/`hC2`).
  - Every vertex of `M` is a lower vertex (`hLow`).
  - `pA false` and `pC false` are distinct (`hne false false`) and lie off the cycle
    (`hnot true true`).
  - `cycle_plus_two` then gives `L + 2 ≤ |Low τ| = n/2` (`card_low`), so `2(e+f+6) ≤ n`.
  - It holds for e = 0 or f = 0 too, as claimed. `e` and `f` are the connector walk lengths
    `E.length` and `F.length`, not route lengths.
- **`walk_krylov` (l.2615).**
  - `quotMat` has size `N = n/2`. `krylov_closure` needs `k < N`, i.e. `2(k+1) ≤ n`. This matches.
  - `walkRow_quot` is the correct quotient identity for the τ-invariant all-ones vector.
  - The `k = 0` case is supplied in callers by `hzero`.
- **`ring_structure` item 5 (l.2682).**
  - Suppose the A-twins differ at `k`. With the C-separator `q`, where `2(q+1) ≤ n`, the budget
    gives `n ≤ L + k + q`.
  - With `2(k+L) ≤ n` this yields `2n ≤ 2n − 2`, a contradiction.
  - The case k = 1 needs `2(L+1) ≤ n`, which is weaker than item 2. Degrees use `walkRow_one`.
    Correct.
- **Derived paper bounds.**
  - `n/2 − L + 1 ≤ p*, q* ≤ n/2 − 1` and `p* + q* ≥ n − L` follow from items 3–5, since n is
    even.
  - The count of missing lengths, `L − 1 = e + f + 3`, is correct.
  - The r26d2 tight case is correctly excluded, because `n ≥ 2L + 4` and the degrees agree.
- **`twin_moment_closure` (l.2778).**
  - The closure part is `even_moment_closure`. It is generic in τ-even `u, w` and does not use
    the ring.
  - The `2(e+f+6) ≤ n` conjunct is `ring_order_bound` bundled in.
  - It is correct, and it carries no ring content beyond that bound.
- **`closure_threshold_cost` (l.2831).**
  - The proof: the all-ones functional (`ones_twin_moment`) and the closure hypothesis give a
    C-separator `q < d`. With `p ≤ n/2 − 1` and the budget, `n + 4 ≤ 2(L + d)`.
  - For `d = e + f + 3`: `n ≤ 4(e+f) + 10`. The arithmetic is checked.
  - **Caveat (reductio context).** This bound is compatible with `n ≥ 2(e+f) + 12` whenever
    `e + f ≥ 1`. So it neither refutes the dimension bound nor helps derive `False`. The phrase
    "not a consequence of anything compiled" describes current knowledge only.

## 4. Statement-level fidelity

- No Prop is labelled as a theorem. `RingTwinAgreement` is a `def … : Prop`, and the docstring
  says so.
- **Unused hypotheses.**
  - `ring_not_iso` ignores all ring data. This is intended and stated.
  - The `RingSettingFEmpty P` uses are honest: each theorem's `K` sees only `n, G, τ, Q, RA, RC,
    e, f`.
- **Original vertices vs `Low τ`.**
  - Each `xt : Fin n` is identified with `↑(pA true)` by `subst`.
  - `walkRow` is τ-invariant (`walkRow_invariant`), so using representatives does not lose
    generality.
  - `iso_fiber` works with `min x (τ x)` throughout, which is consistent with `rep` in the setting.

## Summary

- **Concrete flaws in compiled declarations:** none.
- **Corrections to the handoff:**
  - (V2) `RingTwinAgreement` is the negated compiled separator (probe R3). It is not a smaller
    blocker.
  - (P1) The "asymmetric input" sentence is wrong.
  - (P2) The reductio framing is sound but not new: r25 i4 and review_r25d_1 already state it. Only
    the integral-H1 Lean bridge is new.
- **Most useful next obligation** (judged by whether it attacks the core rather than restating
  it):
  - Every compiled constraint so far traces back to one Kelly vertex budget, `n ≤ L + p + q`, from
    `opened_weight_zero`. The A- and C-separators provably live beyond that budget.
  - The core is therefore deck information about structures on ≥ n vertices.
  - The obligation is to extend `opened_weight_zero` to the spanning boundary `L + p + q = n` (and
    beyond), using a Kocay-type covering identity for spanning subgraph counts (literature fact,
    UNVERIFIED here).
  - Lean target: the same opened-weight vanishing with the hypothesis `e+f+4+p+q < n` weakened to
    `≤ n`.
  - Fallback (constraint only, not core): compile the true-Krylov-dimension bound
    `p*, q* ≤ r − 1`, so that `r ≥ n/2 − L/2 + 1` main eigenvalues are forced.
