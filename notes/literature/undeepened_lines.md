# Undeepened lines against Lemma ML: an inventory

Inventory, 2026-12-05. It covers paper work only. Nothing here is checked, and nothing here is a
result. No graph was enumerated and no search tool was run. Every cited claim keeps the status
it has in its source.

**Out of date (note added 2026-12-29).** Rounds 20–22 (2026-12-06 to 12-08) worked threads 1 and 13
(`deep/arf_card_sums/`), 12 (`deep/marking_survives/`), and the chain and spanning-count ideas. "Never ran"
below no longer holds for them. Check `deep/` before calling a thread new.

**Target.** Lemma ML is stated in `notes/rounds/16.md` §2 and `t4.md` §9. Assume H1, and let
K = G^Q be an aligned hypomorph with Q not a cut of M_τ. Then some card map f : K − x → G − x
preserves the τ-orbits on the lift of some Q-odd cycle. Equivalently, Q is a cut.

**Paths.**
- `WD/` is `notes/sketches/conj_kelly_ulam__…__phantom_and_mate__walk_degenerate/`.
- `DE/` is the same directory for the dominating-edge twin.
- "QD", "pinned", "two_hole" and "moved_hole" are the notebooks `WD/deep/<line>/notebook.md`.
- "iN #k" is idea k in `WD/deep/ideas/iN.md`.
- "Kn" is entry n of the kill list in `WD/deep/ideas/triage.md` §2.

**Now checked on `main`.** Most threads below stopped while these were still paper. Any
deepening may now cite them:
- FPK (`kelly_fixed_point_parity`) and FPK-U (`kelly_fixed_point_localization`);
- PM (`found_matching_twist_normal_form`) and Prop ISO (`found_matching_twist_iso_cut`);
- Lemma E/E′ (`found_intertwining_card_extension`);
- Lemma S (`found_orbitwise_involution_rigidity`);
- QD C1.3 (`found_orbit_deletion_separation`) and QD(b) (`found_pair_deletion_descent`);
- pinned C1.1, C1.4, C1.6 and C1.14 (the `found_pinned_*` steps).

**Still paper:** PM⁺; Lemmas N, T and W; Theorem QB; Prop DC; N1 and N2; every Γ formula; every
other notebook claim.

## 1. The threads

Two relevance labels are used:
- **[Q]**: the thread attacks the class [Q] itself, so it could prove ML as stated.
- **shrink**: the thread only removes a subclass from the counterexample profile.

| # | Thread | Where | What was established | Why it stopped | Relevance to ML |
|---|---|---|---|---|---|
| 1 | R4 `gauss_sum_char2`: Γ, Γ_t, per-card Γ; 𝔽₂-ranks; even-set codes; torsor class SPAN | triage §3 R4; i3 #1, #2, #4, #5, §A; i6 #6, #7; i2 #13 | Γ(G) = 2^{\|I\|} Σ_{S∈𝓔} w(S)σ(M[S]), with σ-free weights. So Γ(K) = Γ(G) iff the Q-odd terms cancel. The triager re-derived this; it was not refereed. Γ separates the walk-blind necklace N1^f (i3 §A, re-read by the triager). The per-card formula (i3 #5) is stated but not checked. | Never run. Ranked 4th and not picked at the round-17 checkpoint. | **[Q]**, as scalar identities. It closes ML only where they span (class SPAN). |
| 2 | 2-card walk certificate: R3 `two_card_uniqueness` and O12 | triage §3 R3; two_hole O12 and "Kill test and status" | TB ⇒ Q is a cut (triage §0.6, paper). Tools: W_v² = R_vv(N − N_{−v}) (QD C1.3, checked as orbit separation) and Lemma RS (re-derived by the pinned referee). The ejection count on Z_J is exact (two_hole C2.1, refereed). | R3 never ran (round 17, "How to continue" #4). O12 was posed at the end of two_hole sitting 2 with "not run here". | O12 is **[Q]** on the pinned kernel O1 and unconditional. TB itself is a conditional class (shrink). |
| 3 | R5 `quotient_profile_construction` | triage §3 R5; its notebook | Nothing: only the seeded Goal and O1, O2. | Sitting 1 was blocked by Fable safeguards (request `req_011Chah2mMctJZu4j2P5R6FM`). Round 17 says retry once at most. Not redone here. | Counterexample side. Its O1 equals QD Open 3 and the t5 §6 kernel question. |
| 4 | QD sitting 2, sub-route 3: even symmetric deletions | QD "Where Sitting 1 stops"; round 17 "Blocked on" | C1.6 (Lemma S⁺) and C1.14 (NI) say exactly when CO fails: an involution of the signed quotient with an involutive lift (refereed). | Sitting 2 exceeded the 128k output cap and was lost. It was never rerun. | **[Q]** in the pure core: F = ∅ or \|F\| ≤ 1, every pair on a cycle. |
| 5 | QD sitting 2, sub-route 1: symmetric signed core with relative rigidity | same, sub-route 1 | FG⁺ (C1.12), FG-F (C1.15) and C1.16: a rigid signed core with ≥ 2 orbits off it forces a cut (refereed). | Lost with sitting 2. | shrink: removes the necklace-type cores. |
| 6 | QD sitting 2, sub-route 2: pinned hole via C1.13, with a finite Godsil–Kocay completion | same, sub-route 2; K3 | C1.13: G and K differ at u_i by an odd-order g that τ inverts. The graphs H_{a,b} depend only on a + b mod r (refereed). | Lost with sitting 2. The apex then went to pinned, moved_hole and two_hole by another route. | **[Q]** on the pinned apex. It contradicts the K3 kill (§3). |
| 7 | FPK refinements: SSC, quotient Möbius parity, Burnside mod 4, mod-4 sign characters | i5 #3, #5, #11, #12 (merged into R1 and R5) | Statements and kill tests only. Mod-p FPK and Lefschetz/Smith are pre-killed (i5 §2). | Merged into R1 and R5; neither notebook mentions them. | SSC and #11: **[Q]** through rigid sub-quotients. #12: counterexample side. |
| 8 | Exotic (unpinned) kernel O2, chain length O7, zigzag open orbits | pinned O2, C1.11, C1.12, C2.8, O7; i1 #7; i4 #10 | C2.8 (refereed; no H1): G is a rotational extension of G[W] along a τ-palindromic Kocay chain. For m = 1, θ_W = κ⁻². | Pinned sitting 2 ended here. Every later line assumes a pin, and O4 (does (QA) force a pin?) is untouched. | **[Q]**: the pinned lines close ML only together with this branch or with O4. |
| 9 | Double-coset reconstruction O6; also O3, O4, O5 | pinned sitting-2 summary; t5 §2.4 Prop DC | Prop DC (t5, paper): K ≅ G by a pair-preserving map iff τ′ ∈ Λ_Aτ Λ_A. C2.5: κ is unique and acts freely on the orbit of A (refereed). | Posed at the end of pinned sitting 2; never attacked. | O5 and O6: **[Q]** on O1. O3: shrink. O4: the bridge between O1 and O2. |
| 10 | two_hole leftovers O8–O11 | two_hole open lists after sittings 1 and 2 | C1.4, C1.5 and C2.2′ reduce a pure orbit to a pseudosimilarity v ≈ ηv in the apex card C (refereed). | The author advised against a third sitting on the same seed. O9 and O10 were never touched. | O8: **[Q]** on O1. O10 (two apexes): **[Q]**, but needs two pins. |
| 11 | Partner's section and CFI handshake; FPD, ONE, FP | t5 §2.5, §4, §5.4; i1 #14 (merged into R2) | t5 §5.4: for CFI over a cubic base, the single card sees the twist through a handshake parity in Λ_A (paper, within flip automorphisms). FPD, ONE and FP need rigidity of a deleted graph. | i1 #14 was merged into R2 but never developed: no notebook has a character χ. FPD is superseded by QD. | **[Q]** in the branch where CO fails (§2.11). |
| 12 | CFI necklace N2, lift π₀, marker necklaces | t5 §5.3; i3 #9 (merged into R1); i4 #13 | N2 (paper, never refuted): a type-respecting card map preserves the red subgraph, whose cycle count carries the winding sign. i4 #13 (paper, no H1): with one marker per gadget, the marker cards are blind. | Never deepened. Used only as a kill test (i1 #15, i4 #13, i4 #14) and as R4's caveat. | **[Q]**: the only positive card-map mechanism on record. |
| 13 | The Q-blind twin (minimal two-cycle configuration) and Prop FO | t4 §7–§8; Corollary QB-pure | Prop FO (paper, never refuted): in the minimal configuration G is reconstructible unless Z′ is a Q-blind twin of Z at every hole of Z ∪ Z′ and item 3 is out of budget. | Never deepened. The triage uses it only as a ceiling (K15, K16, K17, K22) and says it is not a recorded dead end. | **[Q]**: it is the first configuration PM⁺ leaves open. |
| 14 | Named Kelly NK; the budget of Theorem K | t4 §6 and §9 (NK ⟺ SCL); K8, K12 | Theorem K: a multi-point PM⁺ within the Kelly budget (paper). | Stopped at the Kelly n − 1 barrier. | **[Q]** in form, but blocked by the budget. Γ (#1) is the budget-free substitute. |
| 15 | Unranked survivors | triage §4: U1, U2, i2 #8, i3 #15, i4 #3, i6 #8, i6 #9 | Ideas only. i4 #3: \|I\| ≤ 4 ⇒ cut, given PM⁺. | Never ranked. | Mostly shrink. U1 gives mod-2 functionals ⟨[Q], c⟩ = 0, blind on necklaces. |
| 16 | Options never run from `options_logic_topology.md` | A1, D2, C1, A2, B1, E1 | A1 became Theorem FA (r15 `t2.md` §6.2): SC plus amenable ⇒ reconstructible. D1 (Zinchenko) was audited and spent as `…__two_card_narrow`. | A1 and D2 never ran; the others "do not bite". | shrink only (§2.16). |
| 17 | The dominating-edge twin | `DE/t1.md`, `DE/t2.md` | ML transfers verbatim (it is the diameter ≥ 3 side, via the complement). Also L0/DC, L1, the triangle-free class BU, and the IN-type pinned extension "κ preserves S" (t1 §6.3). | Stuck; recorded as a dead end in round 19. | No lever on ML; shrink. |
| 18 | Anchor descent | round-14 parent `t1.md` §3.3, Theorem A | A generic reduction to the coloured conjecture at smaller order. | It needs cRC(m) for all m < n. | Generic; nothing specific to ML. |

## 2. How to deepen each thread

**2.1 R4 (Gauss and Arf sums).**
- First lemma: write out and referee the per-card formula of i3 #5:
  Γ(G − u_i) = ½Γ(G) + 2^{|I|−1} Σ_{S∈𝓔_i∖𝓔} w(S)σ(M[S]).
  Do the same for the version at f ∈ F and the graded Γ_t, where the bit for j ∉ S gives
  1 + t²(±1).
- Then evaluate these formulas on paper on the t4 §8 minimal twin configuration: Z and Z′ through
  i, opposite signs, items 1–2 of §8 imposed. This is a configuration, not a graph, so the
  no-counting rule is kept.
- Either outcome decides something:
  - If every Q-odd term of Z is matched by one of Z′ at every hole and every grade, record R4 as
    dead. The twin is then the ceiling for all deck counts.
  - If not, Γ beats the twin, and Γ together with Prop FO closes the minimal configuration.
- Second test, as the triage asks: a decoration that breaks the automorphic twist only through
  complete blocks.
- Lean cost: lowest on this list. It needs only the checked Kelly induced count and edge count.

**2.2 O12 through the 2-card certificate.**
- First lemma (triage R3): block-invert the 2 × 2 resolvent minor. From G − {x, a} ≅ G − {y, b}
  get equal det R[{x, a}] and equal N_{−{x,a}}, then derive the relation among W_x, W_a, W_y and
  W_b.
- Apply it to the coincidences the PAO kernel already has: G − {z, y} ≅ G − {u, κ⁻¹z} (two_hole
  C1.2.2) and C2.1's four apex entries. The goal is E(z) = 0 on Z_J (O12).
- Check first that the certificate carries more than single-card walk data. two_hole's kill test
  notes that ¬WR supplies δ_v ⊥ 𝒰(G − v) everywhere. The 2 × 2 minor contains the off-diagonal
  entry R_xa, which is r15 `t3.md` Lemma PAIR data, so it may be stronger.
- If O12 holds, every moved orbit is type-pure, and O1 reduces to O8.

**2.3 R5.** Record its status only.
- Do not rerun the construction. Memory rule `proof-not-testing` also deprioritises it.
- The impossibility half of its O1 is QD Open 3: does H1 force an orbit v ∉ T with
  Aut(D̄ − v) = 1, or with CO at v? Ask that in a QD sitting.

**2.4 QD sub-route 3 (even symmetric deletions).**
- First lemma: state exactly when the lift β̃ of an involution β ∈ Aut(𝔾 − v) that fixes the
  cycles of M pointwise is a common automorphism of G − ṽ and K − ṽ. C1.15's case is the model.
- Then apply FPK to the 2-group ⟨τ, β̃⟩. The t5 §4.1 remark allows any common 2-group.
- Descend on the quotient by β.
- This is the only planned route into the pure core where CO fails. Rerun it with `dry: 0` and
  the 60k-token rule for sittings.

**2.5 QD sub-route 1 (symmetric signed core).**
- First test: the marker necklace (i4 #13, one marker per gadget). There the system (★_v) is
  consistent, so core deletions must enter. Use C1.16 with Ω₀ = F ∪ I⁰ or F ∪ I¹.
- First lemma: the system {(★_v) : γ ∈ G_vγ_v}, together with C1.10(a) for pairs in Φ, forces
  a common γ once Φ meets every Aut(𝔾₀)-orbit on type vectors.

**2.6 QD sub-route 2 (finite completion).**
- ⟨g, τ⟩ is dihedral of order 2r (C1.13(b)). So complete X = G − P_i by r copies of the pair,
  attached at g^k(A) for k mod r. The result is a finite graph with a dihedral action, and G and
  K are two of its two-point deletions.
- First lemma: compare the cards of class 0 and class 1 at the vertices of X. H1 enters through
  Aut(G) = E.
- Caveat: pinned sitting 1, sub-route 3, wrote the same family G_d and found that counts
  restate the Kelly budget. The new content must therefore come from card maps, not counts.

**2.7 FPK refinements.**
- SSC, first lemma: FPK for non-induced τ-invariant subgraph counts, obtained from the induced
  form by summing over supergraphs. Then the congruence over placements of asymmetric
  sub-quotients Ȳ.
- What it adds over QD: it deletes edge orbits, not vertices, so a Q-odd cycle can stay inside a
  rigid piece even when every vertex deletion is symmetric.
- Kill test (i5 #3): half complete blocks pair off the placements.
- The mod-p and Lefschetz kills are proofs (§3). Do not reopen them.

**2.8 O2 and O7 (exotic kernel).**
- First lemma to test: under H1 with m ≥ 1, θ_W = 1 is impossible. With θ_W = 1, all chain
  pairs have the same attachment in W (C2.8.3), and inside U they follow a Toeplitz/Hankel
  pattern (C2.8.4). Check whether this gives distinct names equal quotient walk series, which
  QD C1.3(ii) forbids. This is a hypothesis to check, not a claim.
- Then m = 1 with θ_W = κ⁻²: compare with the PAO normal form.
- O4 (does (QA) force a pin?) is the alternative bridge.

**2.9 O6 (double cosets), O5.**
- O6 is a Kelly-type lemma for groups: if κ² ∈ Λ^{(v)}_{τA∖v}·Λ^{(v)}_{A∖v} for enough v, then
  κ² ∈ Λ_{τA}Λ_A. Start at v ∈ Fixκ, where C2.9 supplies removal-similarities.
- O5: for |J| = 1 a fixed point exists in V_J (pinned C1.13.4), and C2.2 closes once that point
  has a card map preserving P_i. two_hole dead end 1 shows that a quotient-level pin falls back
  into QD(a), so the pin must come from elsewhere.

**2.10 O8 and O10.**
- O8: by C2.3.3, a swap-type g may fix points of P_J. Show that when x ∈ P_J the chain of
  p_x = g_xη has length 1 and p_W² keeps N_X(x). Then C2.2′ closes the case.
- O10: if all hub blocks sit at one pair s, K is also in apex form at s. Compare the two PAO
  structures.

**2.11 i1 #14 (the handshake character).** The following is an observation of this inventory,
not refereed.
- Any homomorphism χ : Λ → ℤ₂ that vanishes on Λ_A and Λ_{τA} is constant on Λ_Aτ Λ_A.
- Under CO(X_i), the pinned normal form makes τ′ = κτκ⁻¹, which is conjugate to τ. So χ(τ′) =
  χ(τ), and χ cannot see the twist there.
- So the handshake can only bite where CO fails at X_i. That is the CFI case: its flip group is
  larger than E. It is also the branch of sub-route 4.
- First lemma: i1 #14's χ is well defined when every λ ∈ Λ preserves B_i. Then combine it with
  §2.4.

**2.12 N2 generalised (the marking survives).**
- First lemma, in the form of i3 #9: let x ∈ F, and let Y be any union of blocks between
  stable-colour classes of the card. Fact EQ makes the stable colouring the same function on
  G − x and K − x. So Y(G − x) and Y(K − x) lift the same base subgraph Ȳ with σ and σ^Q, and a
  card map preserves the number of balanced components. Hence Q is even on every cycle of a
  colour-definable Ȳ whose components are pinned.
- Then prove the converse of t5 §6's profile: under H1, some x ∈ F has a colour-definable Ȳ
  that contains a Q-odd cycle.
- For F = ∅, the same holds within the Q-blind radius (Theorem QB).
- Warning case: in i3 §A, the card at f merges R with R′.
- This is Class FP with coarse colours, and N2 is its necklace instance.

**2.13 The Q-blind twin.**
- First lemma: on the minimal configuration with twins at every hole of Z ∪ Z′, show that the
  position-wise agreement of h-round card colours forces two distinct names with equal quotient
  walk series W_j = W_{j′}. QD C1.3(ii), which is checked, forbids that under H1.
- Either outcome decides something:
  - If the lemma holds, PM⁺ extends to the minimal configuration, and kills K15–K17 and K22
    lose their ceiling.
  - If it fails, record the twin as a dead end and use it as the calibration object for 2.1
    and 2.12.

**2.14 Named Kelly.** Do not run it directly; Γ (2.1) is its budget-free substitute.

**2.15 Unranked survivors.** Run only the kill tests already written:
- i3 #15: does Z + Z′ lie in the span of shorter cycles?
- i6 #9: the first-passage test.

**2.16 Options from `options_logic_topology.md`.**
- A1 adds nothing on [Q]. Under H1, G and G^Q already share the stable colouring (t4 §3.1, Fact
  EQ), so they are fractionally isomorphic. Amenable H1 graphs close for free, and the CFI-type
  core is not amenable.
- D2 (modular decomposition), C1 and E1 are generic. They shrink the class and do not touch
  [Q].

**2.17 Dominating-edge twin.** Nothing to deepen for ML. If the leaf gets budget, the
triangle-free child BU and FL₁₂ are separate work.

**2.18 Anchor descent.** Generic; skip it for ML.

## 3. The kill list: solid kills and judgement calls

| Kill | Basis | Verdict |
|---|---|---|
| K4, K21, K23 | circular (they assume ML or the pointed-pair property) | solid |
| K10, K11, K24 | a proof on the stated family or object | solid |
| K1, K14, K19 | walk hull (Lemma N, paper) | solid modulo Lemma N |
| K18 | needs modular character theory, which Mathlib lacks; Lemma S covers every relevant case | solid |
| Mod-p FPK, Lefschetz/Smith (i5 §2) | under H1, Aut G = Aut K = E is a 2-group; fixed subcomplexes are σ-free | solid |
| **K3** `godsil_kocay_completion` | "infinite in general" | **judgement**, contradicted by QD sub-route 2: here the completion is finite (dihedral) |
| **K15, K16, K17, K22** | ceiling = the Q-blind twin | **judgement**: nobody has shown the twin is compatible with H1 and alignment (thread 13) |
| **K8, K12** | Kelly budget barrier; the literature is UNVERIFIED | **judgement**; reopen only through Γ |
| **K6** `kirchhoff_anti` | blind only on necklaces with μ(R_v) = μ(R′_v) | **partial**: shown on one family |
| **K13** `prym_critical_group` | its own author advised against it | **judgement**, not a proof |
| K2, K20, K9 | (R_c), dead end 5, PM⁺ cancellation | argued; K9 depends on PM⁺, which is still paper |

## 4. The five threads most worth deepening against ML

1. **R4, Gauss/Arf sums on the cards (thread 1).**
   - It is the only invariant on record that goes beyond Theorem H and is an explicit linear
     functional of [Q]. It is budget-free, because it uses full-size cards.
   - It already separates a walk-blind family.
   - Its decisive test is one paper evaluation on the twin configuration, and its Lean cost is
     the lowest here.
   - It never ran.
2. **N2 generalised, "the marking survives" (thread 12, with i3 #9).**
   - It is the only positive mechanism that uses the card map itself rather than a count.
   - Fact EQ gives it for free at fixed points, and its negation is exactly the counterexample
     profile.
   - It was never deepened past one proposition.
3. **The Q-blind twin against H1 (thread 13).**
   - It is the first configuration PM⁺ leaves open, and Prop FO reduces it to the twin.
   - It is the ceiling for four kills and the calibration for 1 and 2.
   - The checked QD C1.3 is the natural tool.
   - Either answer is decisive.
4. **O12 by the 2-card walk certificate (thread 2).**
   - The question is G-only and unconditional, inside the pinned kernel where four lines
     converged.
   - A positive answer reduces O1 to the single pseudosimilarity question O8.
   - The tools (C1.3, Lemma RS) are checked or refereed.
5. **The exotic kernel O2/O7, together with the finite dihedral completion (threads 8 and 6).**
   - Every pinned line assumes a pin, and O4 is open, so ML is unreachable along those lines
     without this branch.
   - C2.8 already gives the structure, and the first lemma (θ_W = 1 contradicts H1) is
     concrete.
   - Runner-up: QD sub-route 3 (thread 4), for the pure core where CO fails, combined with the
     handshake observation of §2.11.
