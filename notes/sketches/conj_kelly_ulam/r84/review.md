# Round 84: independent red-team review

Nothing here is checked. [local] = compiles without `sorry`, standard axioms; [script] = own code on explicit
graphs; [derived] = paper. The author's files were read, not recompiled (main session does that), except that
`review.lean` contains `frame_card.lean` (hence MARKING's `Frame.lean`) and the body of `Pin.lean`, and exits 0.

Files: `lean/Recon/Scratch/r84_review/review.lean` (rebuild: `assemble.sh`), archived in `r84/review/`
(`delta.lean.txt`, `assemble.sh`, `compile.log`, `t22.py`, `c410.py`, `cyc.cpp` and logs).

## Verdict

No false compiled statement found, no wrong number. One concrete defect in the handoff (F1), three
wording corrections (F2-F4). Five gaps closed in Lean during the review.

**F1 (defect, marking.md "Next missing lemma").** `tears_of_noniso` is listed as an available input for
`CycleBlindDead` "at every vertex of the walk". It is not: it needs `g : ∀ x, card G x ≃g card K x`, the full
deck, and `CycleBlindDead` gives cards on the walk only. With the full deck, `c22` has a conclusion that the
conjecture gives anyway, and `tears_of_noniso` speaks only about hypothetical counterexamples; it applies to
neither W3 nor T22. Repaired [local]: `one_card_c22`, `one_card_tear` use one card at u, `τ ∈ Aut G ∩ Aut K`,
`LocalTwist`. No deck and **no H1**. This supersedes `c22` and is the usable input.

**F2.** `CycleBlindDead` is an emptiness statement. Under H1 an odd closed walk makes Q a non-cut, and checked
`found_matching_twist_iso_cut` then gives K ≇ G, so its conclusion contradicts its hypotheses. Equivalent form:
no (G, K, τ) of the class has a fully blind odd closed walk. A proof must refute the hypotheses.

**F3.** "Pair-hole cards alone cannot use the diameter clauses" is right only as: a `ProfileDead` theorem
whose sole card hypothesis is *existence of card isomorphisms at moved holes* gives the same theorem over the
degree window [2, n-3]. It does not cover arguments that also use Kelly ties (they come from the full deck,
including the frame cards), nor the degree window itself, which the clauses do supply.

**F4.** "One moment m = 4 decides e = f = 1" is right, but one-sided: given C4.10(a), every instance has
p + q = n - 6 and then the m = 4 moment is non-zero. So target 5(a) of twin.md is equivalent to emptiness of
the e = f = 1 setting. It is not a smaller obligation.

## 1. Frame

- `H1` and `LocalTwist` agree with round 41 and with the leaf text; `D2H1` is round 41's class verbatim.
  `S_r ⟺ ClassReconstructible D2H1` is the round 41 local compile. D leaf only; the E leaf is not covered.
- `window_of_d2` (3 ≤ n), `frame_transfer`, `d2h1_fixed_blind`: statements say what the prose says. The last
  one gives ONE blind fixed card, not a hypomorph. Own script: sub(G9) n = 17, rank 13 = 13 orbits, diameters
  2, 2, exactly one blind hole. G9 diameters 3, 3.
- Other selectors. `profileDead_window_of_d2` needs `hS` (a selected hole of sub G is a selected hole of G).
  It fails for selectors that mention absolute degree or distance, and the *equivalence* cannot be claimed
  for all moved selectors: for S = "moved and D2 n G", `ProfileDead S DW` is false (G9 is in DW, not D2,
  nothing is selected, K ≇ G). The conclusion F3 needs no `hS`: `moved_window_of_any` [local], for every S
  that selects moved holes only, `ProfileDead S D2 → ProfileDead SelMoved DW`.
- `frame_card_twist` alone speaks about pairs already of the form (sub G, sub K). "A framed core is never a
  counterexample" needed one more step. Closed: `framed_reconstructible` [local]: 0 < n, DegWindow G,
  H1 (sub G) (lift τ) ⟹ every hypomorph of sub G is isomorphic to it. H1 of the core is not assumed.

## 2. CycleBlindDead

- Degenerate cases do not make it false. k = 0 is impossible (`y ≠ x`). k = 1 counts one block twice, so
  even. Backtracking and repeated blocks cancel mod 2. `MatchBlock` and twistedness do not change under
  x ↦ τx, so a walk closed in the pair quotient lifts to a literally closed vertex walk, and visiting a pair
  as x and as τx is harmless. An odd closed walk contains a Q-odd cycle.
- It implies the D leaf: `recon_of_cycleBlindDead : CycleBlindDead D2 → ClassReconstructible D2H1` [local],
  through `iso_of_even_walks` (no odd closed walk ⟹ K ≅ G, no H1). The uncompiled step is closed.
- `cycleBlindDead_iff : CycleBlindDead D2 ↔ CycleBlindDead DW` [local]. Also closed.
- Attempt to break it: `cyc.cpp`, constructions generalising W3/T22 (prescribed card maps built from
  τ-inverted 3- and 5-cycles, or a few transpositions, composed with orbit switches; free blocks coloured
  at random). One blind pair: H1 instances at once (223955 hits in 20 s; the control). Two adjacent blind
  pairs on a triangle: 19 consistent systems, none H1. Three on a triangle, four on a 4-cycle: none
  consistent in about 10^7 draws each. The sampler is narrow; this is not evidence that the Prop is true.
  Truth remains unknown.

## 3. c22

Step 1 (`widow_pin_of_comm`) is the paper's Step 1. Commuting with τ off the pair is the same as mapping pairs
onto pairs (F ∪ {a} then maps to F ∪ {a}) [derived]. The compiled conclusion is `G ≅ K`; the paper also states
that g fixes every orbit and that Q is a cut. That part needs H1 and follows with checked
`found_matching_twist_iso_cut`; not compiled here. Loss from the full deck: see F1.

## 4. TWIN C and D

| Item | Conditional on |
|---|---|
| `krylov_count`, `moment_window`, `ring_core`, `merged_count`, `module.lean` | nothing (linear algebra) |
| `ring_moment_window range` | the Prop `RingJointMoments range`; at min(e,f) + 2 this is paper C4.10(a) |
| p + q = n - 6 at e = f = 1 | C4.10(a) |
| `b2_closes_ring` | `RingJointMoments (e+f+2)`, OPEN; does not use C4.10(a) |
| C4.10(e) as a whole | paper: hom identities, sign pattern (V), κ_A + κ_C ≥ n - 4; only the last step is `ring_core` |
| bound abs(F) + ℓ - 2 on stable classes | paper C4.5(b), (c), last remark, and the reading of `merged_count` |

Re-derivation at e = f = 1: ℓ = 6. The two-tip budget gives p + q ≥ n - 6. C4.10(a) gives m ≤ 3, so
p + q + 3 + 3 ≤ n. Equality. A vanishing m = 4 would give p + q ≤ n - 7, a contradiction.

C4.10(a), re-derived, no gap. Theta(e+2, f+2, m): order ℓ + m - 1 < n since n ≥ 2(ℓ + 2). All three cycles
have length ≤ ℓ iff m ≤ min(e,f) + 2. For an orbit map with all three paths in matching blocks the lift number is
(1 + σ12 + σ13 + σ23)/2, linear in the cycle signs, so each cycle contributes separately and the third path
carries the averaged weight Ā^m. Only placements {A_s, C_t} survive Σx = Σy = 0, and all contributions have the
same sign. The product sign pattern is not a hypothesis of `RingSettingFEmpty`; it comes from (V), so a Lean
proof of (a) must also contain (V). [script] `c410.py`, (e,f) = (0,0), (1,1), (0,1), (1,2), 60 graphs each,
abs(F) ≤ 2: hom(K) - hom(G) is one fixed negative multiple of ε·Δ for each m ≤ min(e,f) + 2 (e = f = 1: -2, -2, -6
times 2εΔ) and stops being proportional at min(e,f) + 3. The author's script covered e = f = 0 only. The ring
graphs of the script are not hypomorphs; it tests the identity.

C4.10(e), re-derived, no gap. Unequal degrees in one twin pair force κ = 1 there and κ ≥ n - 5 for the other,
which exceeds N - 1 (N ≥ 6), so H1 forces unequal degrees there too, κ = 1, n ≤ 6: contradiction. So both depths
are finite, 2N ≤ κ_A + κ_C + 4, moments 0, 1, 2 vanish, and `ring_core` closes for every walk rank.

`merged_count` reading (κ_A - 1 = first j with ⟨δ_A, L^j b⟩ ≠ 0) re-derived: correct.

## 5. T22

[script] `t22.py`, own graph6 decoder, exact rank, own isomorphism search. T22: n = 22, rank 12 = 12 orbits (K too),
diameters 3, 2, degrees 4..15, K ≇ G, blind holes exactly 0, 1, 2, 3 (a, u, b, v), one card map each, widow fixed,
four torn pairs each. sub(T22): n = 30, rank 20 = 20, diameters 2, 2, the same four blind holes. Confirms
marking.md. `¬ TwoPairDead D2` is still script evidence, not compiled.

## Next obligation

Use `one_card_tear` at the holes of an odd closed walk. The smallest open case seen here: two *adjacent* pairs
of a Q-odd triangle, both blind, under H1. Either a witness or a reason would be new information. W3 and T22
do not decide it (their blind pairs are not adjacent in M).
