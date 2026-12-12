# Red-team review: b2_leading_r26d2

Reviewer: independent red team (did not write the artifacts). Time box: 20 minutes. No graph
enumeration or sampling. Nothing below is checked. Local compilation is not a result. This review
found **no flaw that makes a compiled declaration wrong or mis-stated**. It is a development
handoff, not acceptance.

## Reproduction

- `source.lean` SHA-256 is `1e25bdb1…6e19`, byte-identical to the Scratch draft.
- `cd lean && lake env lean <source.lean>` gives exit 0, 0 errors and 51 axiom reports, all
  `[propext, Classical.choice, Quot.sound]`. No `sorry` occurs.
- There are two reviewer probes in this directory. Their logs are in `review_compile.log`, and
  both give exit 0, 0 errors and the standard three axioms.
  - `review_probe_noncut.lean` contains lines 1–70 of `source.lean` verbatim, plus about 90 new
    lines.
  - `review_probe_budget.lean` contains `source.lean` without its `#print` lines, plus one
    theorem.

## 1. The equivalences use the canonical definitions unchanged

- Lines 17–98 (`RingSettingFEmpty`, `twinDiff`, `RingJointMoments`, `evenE`, `oddE`, `sector`,
  `matching`, `mask`, `twist`) match `b2_window_r25d2/source.lean:17–98` exactly, by `diff`.
  They also match the r25d3 `source.lean`/probe copies.
- `LeadingSectorVanishing` (l.101) first appears in r26d1. Its arms are `a = e+2`, `b = f+2`
  and its range is `max(a,b) < m ≤ a+b−2`. That is the same object and the same range as
  `B2Window.long_iff_leading` in the r25d3 reviewer probe.
- `TwinMomentWindow` (l.2245) is `RingJointMoments (fun e f => e+f+2)` with `m` further
  restricted by `e+2<m`, `f+2<m`, using the same `twinDiff` and `adjMatrix ^ m`. Only the
  direction `window_of_B2` is claimed, which is correct.
- **`(RA true)[1]?` is the middle vertex.** In `RingSettingFEmpty` (l.51) the conclusion
  receives `RA = fun s => (A s).support`, where `A s : M.Walk a b` has length 2. `winding_data`
  (l.1215) yields `(A s).support = [a, pA s, b]`, so `[1]? = some (pA s)`.
  - `pA s : Low τ` is an M-neighbour, and M only joins vertices `x` with `x < τ x`
    (`hLow`). So the original vertex is its own lower representative.
  - `twinDiff`'s `min x (τ x) = mid` test therefore picks out exactly the τ-orbit of `mid`.
  - There is no silent normalization between original vertices and `Low τ` representatives.
- `ring_extract`, `ring_packet` and the `sideMass` / `chordMass` / `mass` layers all
  instantiate `matching G τ` with the let-bound `M`, which is definitionally equal to it. This
  compiles.

**Verdict on claim 1:** no mismatch found. `leading_iff_twin`, `mass_iff_twin`,
`twin_iff_moment` and `leading_iff_moment` compile and say what the handoff says.

## 2. Vacuity

**Finding V1 (compiled probe): `RingSeparationBudget` is literally equivalent to emptiness.**
`BudgetProbe.budget_iff_empty` (in `review_probe_budget.lean`) states:

```lean
RingSeparationBudget ↔ RingSettingFEmpty (p=2 ∧ q=2) (fun … e f => 0 < e → 0 < f → False)
```

- The forward direction is `ring_empty_of_budget`.
- The converse holds by ex falso, because the budget's conclusion is guarded by the same
  `0<e → 0<f`.

So `RingSeparationBudget` is not a weaker budget input. It is the non-existence of the
positive-connector configuration, restated. `window_of_budget` is the trivial
"empty ⇒ anything" route.

What is and is not established:

- **Not established: the setting is inhabited.** No artifact (r25d2, r25d3, r26d1, r26d2)
  exhibits `n, G, τ, Q, A, C, E, F` satisfying the hypotheses of
  `RingSettingFEmpty (p=2 ∧ q=2)` with `E.length, F.length > 0`.
- **Not established: the setting is empty.** No compiled step derives `False`.
- **Constraints that are established** (compiled, `ring_twin_budget` with
  `ring_walk_twin` / `h1_split`):
  - Let `L = e+f+4`.
  - Each twin pair has a separating walk length `≥ 1`.
  - Every pair of separating lengths satisfies `n ≤ L + p + q`.
  - So the minimal separating lengths satisfy `p* + q* ≥ n − L`.
- **Paper bounds (UNVERIFIED in Lean, elementary):**
  - The bound `2L ≤ n` (`twice_cycle_length_le`) exists in the r25d3 probe, not in this source.
  - Walk vectors `A^k 1` are τ-invariant, so their Krylov dimension `r` is at most `n/2`.
  - A difference sequence `w_k(x) − w_k(x')` vanishing for `k < r` vanishes identically. Hence
    `p*, q* ≤ r − 1 ≤ n/2 − 1`.
  - Together: `n − L ≤ p* + q* ≤ n − 2`, which is consistent since `L ≥ 6`. No contradiction
    follows.
  - The tightest case is when `deg xt ≠ deg xf`, so `p* = 1`. Then `q* ≥ n − L − 1` and
    `q* ≤ n/2 − 1` force `n = 2L` and `q* = r − 1 = n/2 − 1` (paper only). This is very rigid,
    but not empty.
- **Consequence for the equivalences.** They are not vacuous as implications: each side quantifies
  over the same setting, and neither side is `True` by construction. If the positive-connector
  setting is empty, all four Props (and B2's window) hold trivially. If it is inhabited, the
  equivalences carry content. Which case holds is open.

## 3. `ring_extract` (l.1768)

- The hypotheses are exactly the setting plus `0 < e`, `0 < f`. These are explicit and needed by
  `twin_slot` (via `walk_word`).
- In the window both are implied by the `m` bounds (`leading_window_nonempty`; the callers use
  `by omega`). So nothing is lost there.
- **Range of m:** the statement is `∀ m, ∃ c, c ≠ 0 ∧ …`. It holds for every `m`, with no
  window restriction, through `ring_packet.2.2` and `four_extract`.
- **The constant:** `c = signSet(W tt) · (slot(pA t, pC t) + slot(pC t, pA t))`.
  - It does not depend on `m`, although the statement only asserts existence per `m`, which is
    harmless.
  - `c ≠ 0` comes from `signSet = ±1` and `slot(pA t, pC t) > 0` (`twin_slot`).
- **No hidden hypotheses:** `ring_packet` uses `hmin`, `hexh`, `hc` and `hodd`, all of which are
  binders of the setting.

## 4. `four_signs` (l.1548) and `ring_sign_census` (l.1728)

- `hbal` is `∀ x : Low τ`, from `rooted_slot_balance`, which holds at every lower vertex via
  `aligned_imbalance_rows` (the aligned cards `hc`). The roots `pA true`, `pC true` and
  `pA false` are `Low τ` elements, so the balance is genuinely available there.
- The zero terms come from `hnot` (`winding_data`: `pA (!s)` lies on no edge of `W s t`). The
  positive terms come from `slot_pos`.
- `sign_opp` uses only `σ = ±1` and positivity.
- The census (`pool.card = 4`, 2 and 2) follows from `four_inj` plus the three sign relations.

No gap found.

## 5. Statement-level fidelity

**Finding F1 (compiled probe; corrects the handoff's guidance, not the Lean).** The non-cut
binder `(∀ S, Q ≠ cut S)` of `RingSettingFEmpty` (l.36) is **redundant**: it follows from the
odd-winding binder `hodd` (l.46).

- `NonCutProbe.noncut_redundant` (in `review_probe_noncut.lean`) states
  `RingSettingFEmpty P K ↔ RingSettingNoCut P K`, for every `P` and `K`.
  - `RingSettingNoCut` is a verbatim copy with that one binder deleted.
  - The key lemma `cycle_cut_even` shows that a cycle in `M` meets
    `(M ⊓ fromRel (i∈S ∧ j∉S)).edgeSet` in an even number of edges. That is the crossing
    parity of closed walks.
- So the handoff's line "It needs an input this line has not used: no compiled step uses the
  non-cut hypothesis" points at an input with **no content** in this setting.
- Non-cut cannot be the missing ingredient for `TwinChordBalance`. The only unused content is the
  rest of integral H1 (beyond `h1_split` on twin indicators), together with the full alignment
  `hc` beyond the size budget already used by `opened_weight_zero`.

Other fidelity points:

- **Props versus theorems.** All Props are labelled as Props: `TwinChordBalance`,
  `TwinMomentWindow`, `WindingMassBalance`, `RingSeparationBudget` and
  `LeadingSectorVanishing`. No Prop is presented as a theorem in the handoff.
- **`failed_residual.lean`** is lines 1–2292 of the source plus an `example` ending in `done`.
  That is an honest open-goal display, not a statement probe misreported as a proof.
- **Quantifier order.** `TwinChordBalance` quantifies `∀ xt xf yt yf` under equality hypotheses
  that determine them uniquely, so it is not weakened by the binder choice.

## Summary

- **Concrete flaws in compiled declarations:** none.
- **Corrections to the handoff:**
  - (V1) `RingSeparationBudget` ⇔ setting empty; it is not an intermediate input.
  - (F1) The non-cut hypothesis is implied by `hodd`; it is not an unused lever.
- **Vacuity:** open both ways. No inhabitant is known and no emptiness is derived.
  `ring_twin_budget` gives `p* + q* ≥ n − L` (compiled); with the paper bounds it is consistent.
- **Most useful next obligation:** decide whether the positive-connector p=q=2 setting is
  inhabited. Two routes:
  - **Toward emptiness:** formalize the Krylov bound `p*, q* ≤ r − 1 ≤ n/2 − 1` and compile it
    together with `twice_cycle_length_le`, then attack the rigid `n = 2L` boundary case.
  - **Toward inhabitedness:** construct a single explicit instance. Then `TwinChordBalance`
    becomes falsifiable at that instance, and its negated twin could be attempted.
