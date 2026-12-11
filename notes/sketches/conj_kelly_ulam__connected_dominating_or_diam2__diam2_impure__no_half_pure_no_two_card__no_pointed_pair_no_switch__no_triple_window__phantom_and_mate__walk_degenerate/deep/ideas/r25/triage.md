# Triage r25: ideas i1–i6 on the F-empty pure core (red team)

This is the red team's triage for round 25, dated 2026-12-11. It replaces the round-17 triage,
which is still in git at 6088398. Its target is `PureCoreTarget.PureCoreFixedPointFree`
(`lean/Recon/Scratch/<step>/pure_core_target.lean`).

**Status.** These are compiler artifacts and sketches. **Nothing here is checked.** No obligation
below is a ledger step. The user selects; no deep work has been launched.

## 0. Structural findings (read first)

1. **The target is disconnected from the ledger.** `PureCoreFixedPointFree` is a Scratch `def`.
   There is no kernel-checked implication from it, or to it, from the frozen step `…walk_degenerate`
   or any child of it. This confirms i4 finding 3. Even a checked proof of it, or of any case of
   it, is not progress on the step. Each obligation below therefore has to enter the ledger as a
   **root**: proposed, given two fidelity reviews, then human approval. Programs `kelly` or `found`
   fit. The paper chain from the step's class to the existence of τ with H1 and F = ∅ (Theorem PM
   and its relatives) is unformalized.
2. **The 2-adic layer alone cannot close the target.** `redteam_r25_k24_cutcode.py` checks this on
   the minimal ring M = K_{2,4} (β = 3, coset weight enumerators taken exactly).
   - For non-cut Q = {bX : X ∈ J}, the mod-2 congruence of C4.3(c) passes in **168 of the 224**
     (s, J) configurations.
   - For |J| = 2 it passes in 72 of 96. That matches C4.3(d)(iii)'s vanishing criterion exactly.
   - C4.1/C4.3 congruences are necessary conditions that the residual product pattern satisfies.
     This agrees with i5's own assessment and with the Sitting-4 verdict.
3. **Minor concrete flaw in arf C4.3(d)(iii).** The displayed identity "left side of (13) =
   (1−z²)⁴(Σ_J s)(Σ_{∉J} s)" assumes |E(M) ∩ Q| = |J| = 2. The prose allows any J. For
   s = (+,+,+,−), J = {X₀}, the exact left side is 8z(z−1)⁴(z²+1), while the formula gives
   (1−z²)⁴. The congruence mod 2^β still holds, so nothing downstream breaks. The statement
   should say |J| = 2.
4. **i3 O3 cites the wrong dependency.** It says C4.3 follows from checked
   `S_kelly_fixed_point_parity` "applied with τ". That lemma counts τ-**invariant** k-sets. The
   sets C4.3 needs are half-sections D with D ∩ τD = ∅, which are never τ-invariant. The parity
   C4.3 rests on is C3.2(b): the involution s∘τ acting on **cover pairs**, which is Kocay's count
   and not fixed-point Kelly. `kelly_fixed_point_parity` only gives i_G ≡ i_K, and that holds
   trivially for twist-blind classes.
5. **i6's reduction {CycleParityCut, PureCoreCycleParity} is a disguised restatement.**
   `PureCoreCycleParity` is equivalent to the target, given checked iso_cut plus i4's
   `IntToRealH1`. Bundling them would violate the "no disguised copy of the parent" rule.
   `CycleParityCut` is a fine helper, but it closes no case.
6. **Checked to be sound (no flaw found).**
   - i2's coset move preserves **identity** alignment. card(twist Q′) v ≅ card(twist Q)(π_S v) ≅
     card G (π_S v) ≅ card G v, because π_S v ∈ {v, τv} and τ ∈ Aut G. So normalizing Q into
     M ∖ T inside the target is legitimate. It only re-expresses "Q is not a cut" as "Q ≠ ∅ off T".
   - i2 (A) is true without H1 (paper check, all four rep-membership cases and fixed points).
   - i1 O1/O1a/O2 are correct statements.
   - i5 `index_two_congr` and i4 `orbit_dvd_card` compile as proofs.

## 1. Compilation reproduced (this session, Lean v4.36 pin)

`cd lean && lake env lean Recon/Scratch/<step>/<f>.lean`:

| file | result |
|---|---|
| pure_core_target, ideas_r25_1, _2, _4 | exit 0, statements only (r25_2 prints two `#check`s) |
| ideas_r25_3 | exit 0; `rep_swap` proof; main proof still commented out |
| ideas_r25_5 | exit 0; `card_dvd_of_free`, `card_dvd_of_free_on`, `index_two_congr` **proofs**; 1 linter warning |
| ideas_r25_6 | exit 0; `cutForm_imp_target`, `cycleParity_imp_cutForm`, `target_of_parity` **proofs** (via checked normal_form) |
| ideas_r25_6_o2 | exit 0; `par_even_add`, `par_concat`, `flip` **proofs**; 2 deprecation warnings |
| **triage_r25_probe (new)** | exit 0, no warnings |

`triage_r25_probe.lean` (namespace `TriageR25`) contains the following. Its imports are `Mathlib`,
`Recon.Basic` and checked `Recon.Checked.L_found_matching_twist_normal_form`.
- `twistSwapComap`, a **proof**. It is i3 O1 / i2 (A) with H1, taken from normal_form clause 2.
  It unblocks i3's timeout: the 16-way `simp_all` is replaced by one abstract propositional helper,
  `xor_aux` (`tauto` on four `Prop` atoms). `#print axioms` gives only propext, Classical.choice
  and Quot.sound.
- `BalancedConnectedCut` (T1), `CoverPairEdgeDeck` (T1a) and `BalancedCoverParityCut` (T1b) are
  **statements only**.
- `t1_of_parts : T1a → T1b → T1` is a **proof**.
- `t1_closes_case : T1 → (the target's conclusion, under the target's hypotheses plus "M connected
  on representatives" and "σ_G balanced")` is a **proof**, via checked normal_form clause 2.

## 2. Small-graph attack on the T1 line (evidence, not a result)

- `redteam_r25_balanced_cut.py`, run with `small_graphs.py counterexample --n-max 7`. The claim:
  for every involutive automorphism τ of G (F arbitrary), if M is connected on the representatives
  and N_G = M ⊓ Gᶜ is a cut, then every non-cut Q has twist Q not hypomorphic to G.
  - Result: **NO WITNESS** after 1249 checks.
  - Fidelity: τ ranges over all involutions, which is stronger than the Lean statement's single τ.
    Hypomorphy is general deck equality. M, twist and cut follow the Lean encoding. This test is
    weak, because McKay (n ≤ 13) makes hypomorphic graphs isomorphic.
  - Extra enumeration with F = ∅ and fixed τ: n = 8 is exhaustive (22528 cases with connected,
    cyclic M; 9344 of them balanced) and n = 10 was sampled (20000 draws, 11805 with connected
    cyclic M). No witness.
- **Non-vacuity.** Balanced σ_G together with H1 (rank of walk vectors and degree indicators =
  n/2) and a connected M that has a cycle does occur:
  - n = 8: `G^?OY[`, `GV?qQ[`, `G^?aW[`;
  - n = 10: `IZShFKRag`, ``INdU`vvJG``, `IgbSWEWV?`.
  So T1 removes a non-empty part of the target's hypothesis class.
- **`redteam_r25_t1b_mechanism.py`.** This one is deck-free and **not** implied by McKay. It
  tests the exact mechanism of T1b. Half the cover-pair count at k = n − |I|, a = E* has different
  parity for G and twist Q, for every non-cut Q. This held in all 9116 cases tested:
  - (pairs, fixed) = (3,0) and (3,1), exhaustive;
  - (4,0), (3,2) and (4,1), sampled.

## 3. Ranked obligations (at most 3)

### R1. `kelly_cover_pair_count` (T1a): Kocay cover-pair count by internal edge count

- **Lean:** `TriageR25.CoverPairEdgeDeck` (compiled statement). For hypomorphic G, H on `Fin n`,
  k < n and any a, the number of ordered pairs (U₁, U₂) of k-sets with U₁ ∪ U₂ = univ, each
  spanning exactly a edges, is the same for G and H.
- **Checked dependencies:** `conj_kelly_ulam__disconnected__kelly_induced_count` (checked on
  main). Mathlib: `Finset.sum_equiv`, `Equiv.ofFiberEquiv`.
- **Route (arf C3.2(a), i1 O1a → O1 → O2):**
  - s² = Σ_{W ⊆ V} c(G[W]), where s is the number of k-sets with a internal edges.
  - s and Σ_{W ⊊ V} c(G[W]) transfer through i1 `KellyClassBijection`.
  - c(G[W]) is iso-invariant: transport the pairs along `G[W] ≃g H[W′]`.
- **Paper status:** standard (Kocay 1981, *Ars Combin.*; citation UNVERIFIED in this repo). I
  re-did the argument. It is Mathlib-only plus one checked import, at an estimated 250–350 lines.
- **Consumer:** T1b, giving T1 through the compiled `t1_of_parts`. It is also C3.2(a) and C4.1(b)
  for every other cover-parity class.

### R2. `found_balanced_twist_cut_parity` (T1b): deck-free half of arf C4.3(d)(i)

- **Lean:** `TriageR25.BalancedCoverParityCut` (compiled statement).
  - Hypotheses: τ is an involutive automorphism; M is connected on the representatives;
    ∃ S₀, cut S₀ = (M ⊓ Gᶜ) (σ_G balanced); Q ⊆ E(M); cover counts of G and twist Q agree for all
    k < n and all a.
  - Conclusion: ∃ S, Q = cut S.
  - It uses no H1, does not need F = ∅, and involves no deck.
- **Dependencies:**
  - None checked.
  - i5's `index_two_congr` (Scratch **proof**; re-submit it inside this file) for the Klein group
    ⟨swap, τ⟩ acting on cover pairs. swap acts freely and has index 2, and the non-free points are
    Fix τ ⊔ Fix(swap∘τ). This gives |𝒳| ≡ 2i + 2h (mod 4).
  - Alternatively, use the checked `kelly_fixed_point_parity` pattern
    (`Equiv.Perm.card_fixedPoints_modEq`) on swap-orbits.
- **Remaining lemmas:**
  1. (Twist-blind) For τ-invariant U, G and twist Q span the same number of edges in U.
  2. (Bookkeeping, C4.3(a)) Take L = |I|. Then (U, τU) is a cover pair with a = E* iff U = F ∪ a
     full section on which every M-block is positive. This is the case exactly when
     N_Y + cut(U_c) = ∅.
  3. (Count) For G, balanced with M connected, exactly 2 ordered such pairs exist. For twist Q
     with Q not a cut, there are 0.
- Paper proof re-verified line by line (C3.2(b), (c); C4.3(a), (d)(i)), and the mechanism was
  tested as in §2. Estimate: 400–600 lines, and the bookkeeping in lemma 2 is the cost.
- **Consumer:** R1 + R2 give T1 (`t1_of_parts`, compiled). T1 gives `t1_closes_case` (compiled
  with checked normal_form), which closes the **balanced, M-connected case** of
  `PureCoreFixedPointFree`.
- **Scope, stated honestly:** the residual minimal obstruction (C4.4 ring, product pattern
  σ(W_st) = ε x_s y_t) is unbalanced. T1 does not touch it, and finding 2 says no cut-code
  congruence will.

### R3. `found_matching_twist_coset` (TwistSwapComap): Γ_M acts on twists by cut cosets

- **Lean:** i3's `IdeasR25I3.TwistSwapComap`, with exactly the hypotheses of the checked normal
  form. **The proof compiles** as `TriageR25.twistSwapComap`. It is gate-ready apart from the
  root proposal, the fidelity reviews and approval.
- **Checked dependencies:** `found_matching_twist_normal_form` (checked on main), clause 2.
- **Consumer:**
  - π_S ∈ Aut(twist Q) when cut S = ∅ (i3 O2, i5 O2 with H1).
  - With i2 (B) `CotreeNormalForm`, it normalizes the target to Q ⊆ E(M) ∖ T (alignment is
    preserved; see §0.6).
  - It is the group action of C4.1(c) and of any extension of T1 to disconnected M.
- **Limitation:** an H1-free variant (i2 (A), i5 O2 as stated) needs a direct proof of the Q = ∅
  clause. T1 does not need it. This is infrastructure only: by itself it closes no case.

## 4. Rejected (with reason)

- **i6 reduction bundle {CycleParityCut, PureCoreCycleParity}.** A disguised restatement (§0.5).
  `CycleParityCut` stays a helper. Its O2 helpers compile and assembly is still open.
- **i4 `IntToRealH1`.** True (paper check), but it is needed only for the target ⇒ cut-form
  direction. `cutForm_imp_target` already compiles without it, so it is off the critical path.
- **i1 O3, i5 O1 and i4 O3 as standalone targets.** These are generic orbit counts. i5's proof is
  reused inside R2. As targets of their own, the C4.1(c) congruences mod 2^r cannot exclude the
  product pattern (§0.2).
- **i2 (B) `CotreeNormalForm` as a target.** True, but its consumer only re-expresses "not a cut".
  Build it only if R3 gets a consumer that needs Q off a tree.
- **i3 O3, i5 O3.** Both need unapproved σ/Cut definitions. i3 O3 also miscites its dependency
  (§0.4). i5 O3's set 𝒳 with D₁ ∩ D₂ = ∅ and |D_a| = L is R1's cover set; R1 supplies it in
  edge-count form.
- **GRH library.** Searched for fixed-point, involution and card-congruence lemmas. The hits are
  adelic or cohomological, and the only relevant one is Mathlib's
  `IsPGroup.card_modEq_card_fixedPoints`. Nothing was copied. This agrees with
  `notes/literature/grh_compact/README.md`.

## 5. Selection for the user

- **Recommended:** R1 then R2. They are independent, so two builders can work in parallel. Each
  must first be proposed as a root and given fidelity review.
  - Result if both are checked: a checked T1 plus the compiled consumer. That closes the
    balanced, M-connected sub-case of the Scratch target. It is still not progress on the
    frozen step until a step-to-target bridge exists (§0.1).
- **R3** is almost free, since its proof already compiles. It is worth proposing only if a
  consumer is selected.
