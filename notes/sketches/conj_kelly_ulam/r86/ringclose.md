# Round 86, line RINGCLOSE: the short-connector rings are empty, no paper input

Status words: nothing here is checked. "[local]" = compiles on this machine with axioms propext,
Classical.choice, Quot.sound only; no gate run. "[script]" = finite check, not evidence for a general claim.

## 1. Outcome

All four steps compile. For the setting `RingSettingFEmpty` (F = ∅, H1, aligned cards G vs G^Q, Q not a
cut, Q-odd shortest cycles exactly the four windings of one ring) with both digon routes of length 2:

    max e f ≤ 1  ⟹  no instance                                            [local, unconditional]
    all e, f ≥ 0:  p + q + min e f + 5 ≤ n ≤ e + f + 3 + p + q              [local, unconditional]

(p, q = first walk lengths separating the A-twins, the C-twins.) The window has max(e,f) − 1 values.

Restatement check: the setting contains the deck clause, so each instance would be a counterexample
(`ring_not_reconstructible`, round 27). The result removes one shape of hypothetical counterexample. It
closes no leaf. Untouched: F ≠ ∅, max(e,f) ≥ 2, longer routes, other unions of shortest Q-odd cycles.

## 2. Lean [local]

`lean/Recon/Scratch/r86_ringclose/ringclose.lean` (4962 lines, self-contained: Mathlib + the two checked
modules `L_kelly_hom_count`, `L_found_matching_twist_normal_form`). Exit 0, 0 errors, about 20 s.
Rebuild: `python3 notes/sketches/conj_kelly_ulam/r86/ringclose/assemble_ringclose.py`
Compile: `cd lean && lake env lean Recon/Scratch/r86_ringclose/ringclose.lean`

| Step | Theorem (namespace `B2Ring`) | Statement |
|---|---|---|
| 1 | `ring_joint_moments` | `RingJointMoments (fun e f => min e f + 2)`, i.e. C4.10(a), all e, f ≥ 0 |
| 2 | `ring_one_one_empty` | e = f = 1: `False` |
| 3 | `ring_zero_one_empty`, `ring_zero_zero_empty` | (0,1), (1,0), (0,0) [C4.10(e)]: `False` |
| 4 | `ring_short_connectors_empty_unconditional` | `RingSettingFEmpty (p = 2 ∧ q = 2) (fun … e f => max e f ≤ 1 → False)` |
| extra | `ring_window_unconditional` | the window above, all e, f ≥ 0 |

`base.lean` is the round-85 `budget.lean` after a mechanical edit: `0 < e → 0 < f →` dropped from the 21
ring statements, `twin_slot` reproved. `RingSettingFEmpty`, `twinDiff`, `RingJointMoments` are byte-identical
to round 85. Some inherited docstrings still say "positive length"; the statements do not.
The steps were compiled in another order than numbered: `twin_slot` first, because (a) at e = 0 or f = 0 needs it.

## 3. Proof of C4.10(a) as compiled

1. `thetaValue G i j m = Σ_{x,y} (A^i)_{xy}(A^j)_{xy}(A^m)_{xy}` = number of homs of the theta graph
   (`thetaEquiv`, `thetaValue_eq_card`). With i = e+2, j = f+2 it has e + f + 3 + m vertices; this is < n by
   `ring_order_bound` (2(e+f+6) ≤ n). Checked Kelly hom count: equal for G and K = G^Q.
2. `thetaValue_twist`: K − G = sector(i,j;m) + sector(i,m;j) + sector(j,m;i) (two odd arms, one even arm;
   the twist fixes even parts).
3. For m ≤ min e f + 2 a side sector is 0 (total arm length < ℓ, `sector_short`) or, when m equals the third
   arm, literally the main sector. So c·sector(i,j;m) = 0 with c ∈ {1,2,3} (`ring_theta_sector`).
4. Round 25/27 `ring_extract`: sector(i,j;m) = nonzero · mixed twin difference of the even weight, which is
   the twin moment (`twin_moment_eq`). m = 0: the four middle vertices lie in different orbits.

The pattern (V) is not assumed: `four_signs` inside `ring_extract` derives the signs from `rooted_slot_balance`
(aligned diagonal). Order < n suffices here; order-n information enters only through `glue_count_eq` in the lower bound.

Connectors of length 0: `connector_word` gives, for a walk E of any length, the word with E.length + 1 interior
labels between the two twins, so `twin_slot` needs no case split. Then e, f ≤ 1 is one `omega`: the split
r = N / r = N − 1 and `ring_core` are not used.

## 4. Is the setting sound? [script]

`setting_check.py` (log `setting_check.log`): for (0,0), (0,1), (1,0), (1,1), on n = 12, 14, 14, 16 vertices, an explicit graph
meets every hypothesis except the deck clause (H1 through walk vectors of full rank N; all cycles of M listed;
not a cut because some cycle is Q-odd). In each, 0 of n aligned cards agree. This agrees with the witnesses of
`r85/review_extremal.md` and adds (0,0). So lengths, representatives and orientation do not clash. These witnesses are
not compiled in Lean. Whether the full setting is inhabited cannot be decided by example.

## 5. What is left

First open ring: max(e,f) = 2, where the window has one value. Sufficient (consumer `ring_empty_of_moments_plus`, now for
all e, f ≥ 0): `ProductPatternRing.RingJointMoments (fun e f => e + f + 1)`. For (0,2) this is the one further moment m = 3,
for (1,2) m = 4, for (2,2) m = 5. Obstruction in step 3 above: for m > min e f + 2 a side sector has total arm
length > ℓ, so Q-odd closed walks longer than ℓ enter and `sector_short` does not apply. Mathematical gap, not an API gap.

A gate submission would need the usual reshaping (namespace, no `variable` / `open … in` / axiom reports) and a frozen target.
