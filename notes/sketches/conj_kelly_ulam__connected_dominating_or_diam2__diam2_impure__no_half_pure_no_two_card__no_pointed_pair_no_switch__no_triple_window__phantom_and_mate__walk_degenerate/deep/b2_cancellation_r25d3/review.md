# Independent review of r25d3 (B2 strict-overlength cancellation)

Reviewer: red-team reviewer, not the author. Local compiler evidence only. No gate, desk write, search or submission was run, so **nothing here is checked**. The commands, full outputs and exit codes are in [review_compile.log](review_compile.log).

## Bottom line

- The local artifact reproduces: **complete local proof** of the new identities.
- The B2 target is **statement only**. `LongSectorCancellation` / `StrictCovarianceCancellation` are **open**.
- There is one structural finding, compiled in a reviewer probe (§4). It is not a counterexample. On the subrange `max(a,b) < m ≤ a+b−2`, `LongSectorCancellation` is *exactly equivalent* to the vanishing of the **leading** sector `h(a,b;m)`, via the compiled theta balance alone. This subrange is non-empty iff `e,f ≥ 1`. So this remainder is not a lower-order "longer-cycle correction". There it is the core of B2 itself. The r25d3 reformulation `longerCov = 0` is the same number times −2 and does not narrow it.

## 1. Reproduction: reproduced

- **SHA-256.** `b2_cancel_r25d3.lean` and `source.lean` both have `04c5362a…c80f`, which matches the claim.
- **Main file.** `lake env lean …/b2_cancel_r25d3.lean` gives **exit 0** with no errors or warnings.
  - All 16 `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`.
  - There is no `sorry`, `admit`, `axiom` or `native_decide` in any of the three files.
  - Imports are `Mathlib`, `Recon.Checked.L_kelly_hom_count` and `Recon.Checked.L_found_matching_twist_normal_form`. On `main` both are status `checked`, and so is the transitively used `…walk_degree_corank_one`. There is no Scratch import.
- **Residual file.** It gives **exit 1** with exactly one error, "unsolved goals" at 704:36. The single goal is `longerCov G (twist G τ Q) τ (E.length + 2) (F.length + 2) m = 0`.
  - All original binders are present: `ht hfree ha h1 … hQ hc hnc … hlen hA hC hp hq hDA hDC hcyc hodd hmin hexh m hm hb`.
  - `he` (from `ring_strict_covariance`) is in context.
  - The diff from the main file is only the trailing `example` and the removed `#print`s.
- **Direct file.** It gives **exit 1** with two `assumption` failures: `(ix mate).val = mate.val`, and then the target itself.
  - Its target definitions are byte-identical to r25d3.
  - It is a trivial diagnostic and carries no mathematical information. It is correctly labelled as such.

## 2. Target fidelity: identical. The equivalence is proved, but it is a tautological rewrite

- **Target text.** `RingSettingFEmpty`, `twinDiff` and `RingJointMoments` (r25d2 l.7–70 vs r25d3 l.5–68) are byte-identical. So are `walkEntry`, `evenE`, `oddE`, `sector`, `matching`, `mask`, `twist`, `ThetaBalance`, `B2` and `LongSectorCancellation` (r25d2 l.77–124 vs r25d3 l.75–122). Both diffs exit 0.
- **The identity is proved.** `ring_strict_covariance` (l.663) proves `longerCov a b m = −2·([b<m] h(a,m;b) + [a<m] h(b,m;a))`. This holds for **every** `m` with `min e f + 2 < m ≤ e+f+2`, under the full `RingSettingFEmpty` binders.
  - The `if` conditions on both sides are syntactically the same (`a+b < a+m`, `a+b < b+m`), so ties stay on the retained side.
  - Each `he`/`hf` is unconditional in `m`: its size bound needs `e+f+m+4 < n`, which holds because `m ≤ e+f+2` and `2(e+f+4) ≤ n`.
  - `split_ifs <;> ring` therefore closes all four cases. Nothing is dropped. Connector length 0, longer cycles and same-orbit steps never enter, because the identity is linear algebra on whole walk matrices.
- **Remark.** `covSector = −2·sector` is a pure rewrite: `covWeight = −2E_{p+q}(x,y)` plus terms the new lemmas show are annihilated. So `StrictCovarianceCancellation ⇔ LongSectorCancellation` is correct and kernel-checked locally. However, it **adds no information** about the sector value. The handoff says as much ("It equals −2 times the requested strict sum"). Its heading "One missing obligation" should not be read as a narrower obligation.

## 3. Soundness of the new lemmas: sound

- **`aligned_diagonal` / `aligned_imbalance_rows`.**
  - The checked `hagos_induction` (`…walk_degree_corank_one`, l.231) is applied to `good` for `G.adjMatrix ℤ` and `K.adjMatrix ℤ`. The card terms are rewritten through `card_tr G K v (hc v).some k` (l.357).
  - `card_tr` takes `G.induce {v}ᶜ ≃g K.induce {v}ᶜ`, which is exactly `Recon.card G v ≃g Recon.card K v` with **identity alignment** at the same `v`. That is what `hc` supplies.
  - The output `cc A k v = (A^k) v v` (l.115) is cast to `walkEntry` by `cast_int_walk`.
  - Row sum `∑_y D_ij(x,y) = O^K_{i+j}(x,x) − O^G_{i+j}(x,x) = 0` then follows from `oddE_gram` and the even/diag equalities. This is correct. Applicability is confirmed by the compiler.
- **`opened_weight_zero`.**
  - `OpenNodes i' j' p' q'` has `4 + i'+j'+p'+q'` vertices. With `i = i'+1` and the others likewise, that is `i+j+p+q` vertices, so `hs : i+j+p+q < n` is exactly the `k < n` of `S_kelly_hom_count`. The theorem is invoked with `⟨Equiv.refl _, hc⟩`, which is `Recon.Hypomorphic`.
  - `openEquiv` is a genuine Lean `Equiv`: two `x–y` chains and two pendant chains `x–z` and `y–w` with free tips.
  - `card_chain` gives `walkEntry (k+1)`, and `openValue_avg` is τ-averaging using `walkRow ∘ τ = walkRow`.
  - The bound and the equivalence are correct, because the equivalence is kernel-checked.
- **`sector_covariance`.** This is an algebraic identity, checked: `covWeight_eval`, plus row and column annihilation, plus both orders of `opened_weight_zero`. Its size bound `i+j+p+q < n` is discharged inside `ring_strict_covariance` from `twice_cycle_length_le` on `W true true`. That lemma is copied verbatim from r25d2 and was re-checked here. So it is **automatic in the ring**.
- **`aligned_imbalance_same_orbit`.** Correct, and unused downstream.
- There is no assumed real-H1 bridge, no theta-balance premise and no Scratch import. The H1, non-cut, minimality, exhaustiveness and digon hypotheses are all unused (`_` in the intro pattern).

## 4. The remaining obligation, and a structural finding

**What it asks.** Put `a=e+2`, `b=f+2`, `L=a+b` (the length of the shortest Q-odd winding cycle) and `D_ij = O^K_i O^K_j − O^G_i O^G_j`. Then `h(i,j;r) = Σ_{x,y∈Fin n} E_r(x,y) D_ij(x,y)`. For each `m` with `min(a,b) < m ≤ L−2`, the obligation is `[b<m]·h(a,m;b) + [a<m]·h(b,m;a) = 0`. In words: the signed-pair sectors whose two signed arms have total length `> L`, tested against the even-walk weight on the remaining half, must sum to zero.

**Finding (compiled, reviewer probe `B2Window.long_iff_leading`).** The probe is lines 1–518 of `b2_window_r25d2.lean` plus about 20 lines; see the log. Its exit is 0 and its axioms are the standard three. In the full `RingSettingFEmpty` setting it proves:

```
∀ m, e+2 < m → f+2 < m → m ≤ e+f+2 →
  ([b<m] h(a,m;b) + [a<m] h(b,m;a) = 0  ↔  h(a,b;m) = 0)
```

The proof is just the compiled `theta_balance` at `(a,b,m)`, with both indicators true. Consequences:

- **The leading sector is the whole content.** For `m > max(a,b)` (non-empty iff `e,f ≥ 1`; for example `e=f=1`, `m=4`), "long-sector cancellation" *is* the vanishing of the **leading** sector `h(a,b;m)`. Its signed arms have total length exactly `L`, so it involves only Q-odd closed walks of length `L`.
  - *Paper remark, not compiled:* by `hmin` such walks contain no loop or backtrack. So they are the shortest cycles, which by `hexh` are the four `W s t`.
  - The notebook's framing, "corrections from longer Q-odd cycles that should cancel", is therefore misleading there. The longer cycles enter `h(a,m;b)` and `h(b,m;a)`, but their sum is forced to equal `−h(a,b;m)`. So any proof of the remainder is a proof about shortest-cycle data, plus the sign/shared-vertex extraction to the twin moment.
- **The tie range is similar.** For `min(a,b) < m ≤ max(a,b)`, which needs `e ≠ f`, there is a similar reduction. *Paper remark, not compiled:* `D_ij ≡ 0` when `i+j < L`, by `hmin`. This kills the sub-shortest sector and leaves only tie-length sectors.
- **Which hypotheses could bear on it.**
  - Minimality and exhaustiveness are exactly what identify `D_ab` with explicit data on the ring. They are the relevant ones.
  - H1 integrality and non-cut would have to supply the vanishing of `Σ E_m(x,y)·D_ab(x,y)`. Note that `D_ab` is supported on **all** pairs at cycle distance `(a,b)` on the ring, not only on the middle vertices of the digons.
  - My view: this is not a new correction lemma. It is B2's leading statement in another form. Attacking "longer-cycle cancellation" independently of the leading term cannot succeed in this subrange.
- **No falsity or ill-posedness found.** The statements elaborate, and the window bounds are consistent. The range `min(a,b) < m` is non-empty whenever `e+f ≥ 1`. When `e = f = 0` the `m` range is empty and the statement is vacuously true.

## Verdicts

| Item | Verdict |
|---|---|
| 1. Reproduction (main exit 0, SHA, axioms; residual single goal; direct diagnostic) | Reproduced. **Complete local proof** of the 16 reported declarations. Residual is a **failed probe** at the stated goal only. |
| 2. Target fidelity; `longerCov = −2·strict sum` | Byte-identical targets. The identity is proved for all `m` in the window with strict indicators and ties retained. The equivalence holds but is a pure restatement. |
| 3. New lemmas | Sound as stated. The checked helpers apply to identity-aligned cards. The size bounds are exact and automatic in the ring. |
| 4. Remaining obligation | **Statement only**, open. **Structural finding (compiled locally):** on `max(a,b) < m ≤ L−2` it is equivalent to leading-sector vanishing `h(a,b;m)=0`, so it is not a separate correction lemma. No concrete flaw makes it false. |

This review is a development handoff, not acceptance.
