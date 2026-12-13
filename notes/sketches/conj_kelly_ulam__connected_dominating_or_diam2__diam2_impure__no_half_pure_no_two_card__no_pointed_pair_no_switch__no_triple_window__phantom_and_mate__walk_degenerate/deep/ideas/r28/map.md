# Round 28 map: every line tried on the hard core, and what is still alive

Archivist-strategist, 2026-12-13. Read-only survey of the record; **nothing here is checked** and no
new mathematics is claimed. Assessments marked *(judgement)* are mine and unrefereed. No graph was
enumerated or sampled. `S` = the frozen step `…__phantom_and_mate__walk_degenerate`; `WD/` = its
sketch directory; `deep/` = `WD/deep/`; `Scr/` = `lean/Recon/Scratch/<S>/`.
Status words in the tables: **dead** (refuted or proven blind), **exhausted** (author/referee
advise no further sitting), **stalled** (stopped at a named open lemma), **never deepened**.
"Lean-local" = compiled in Scratch only, never through the gate; "checked" = on `main`.

## 0. What "the core" is, and one caveat that governs everything below

- Since round 16 the core is **ML** (t4 §9; `notes/rounds/16.md` §2): H1 (τ involutive automorphism,
  walk/degree span = Fix τ), K = G^Q an identically aligned hypomorph; show Q is a cut of M_τ.
  Checked infrastructure: PM (`found_matching_twist_normal_form`), Prop ISO (`…_iso_cut`), FPK
  (`kelly_fixed_point_parity`, `…_localization`), Lemma S, QD C1.3, QD(b), E/E-set, the four
  `found_pinned_*` steps, `kelly_hom_count`.
- **Caveat W0 (ledger bridge).** `S`'s statement never mentions τ. No kernel-checked or even paper
  reduction from `S` to the H1 layer exists (r24 carrier review "Caveats" 1; r25 triage §0.1;
  product_pattern_ring review finding 2; every b2 handoff). The round-15 reduction that would have
  split off PM was prepared and never submitted (`notes/rounds/15.md`, "Prepared reduction"); its
  remainder keeps both the H1-with-cycles graphs and every walk-degenerate graph whose degeneracy no
  involution explains. t2 §10.2 warned in round 15 that the H1 classes "may be disjoint from the hard
  part". Whether H1 ∩ class(`S`) is non-empty is unknown; nobody has argued it either way.

## 1. Every line, in one table

| # | Line (source) | When | What it reached | Why it stopped | Status |
|---|---|---|---|---|---|
| 1 | Vertexwise tree-hom tie, RK(paw), CC1 (t1) | r15 | 8-vertex hand counterexample | false | dead |
| 2 | Δ = 0 classes beyond twins (t3, Lemma SH) | r15 | coset freedom, paper | ceiling: τ-comaps are aligned hypomorphs | dead |
| 3 | Tinhofer / Burnside / averaging / vertex Nash-Williams (t2 §4) | r15 | Prop AV, paper | averaged tests see only twins | dead |
| 4 | Symmetric layer PM, PM⁺, forest case (t2 §5) | r15 | PM + ISO **checked**; PM⁺ paper | became the ML setting | done (foundation) |
| 5 | Walk / closed-walk / Theorem H ties (t4 §6.4, t5 N1) | r16 | blind families (Hadamard K₄,₄, necklaces), paper | blind | dead |
| 6 | L2 common supergraph (t5 §3) | r16 | Prop L2, paper | necessary, not sufficient | dead |
| 7 | Theorem K / named Kelly NK (t4 §6, §9) | r16 | multi-point PM⁺ within budget, paper | Kelly n−1 barrier | stalled (budget) |
| 8 | FPK and the classes FPD, ONE, FP (t5 §4) | r16 | FPK **checked**; classes paper | need orbit-rigid deletions H1 does not give | superseded by #9 |
| 9 | `quotient_descent` (R1) | r17 | 18 refereed claims; C1.1, C1.3, C1.4 **checked**; gluing FG⁺/FG-F (C1.12, C1.15) paper | pure core (F = ∅ or \|F\| ≤ 1, all pairs on cycles), symmetric signed cores; **sitting 2 lost (128k cap), never rerun** | stalled; 3 sub-routes never run |
| 10 | `pinned_pair_sep` (R2) | r17 | 24 refereed; C1.1/1.4/1.6/1.14 **checked** | O1 (PAO kernel: is J saturated?), O2 (exotic, unpinned), O4 (does QA force a pin?) | stalled |
| 11 | `quotient_profile_construction` (R5) | r17 | nothing (sitting blocked by safeguards) | blocked | never deepened |
| 12 | `moved_hole` | Dec 4 | orbit balance, ejection bound (paper + exact diagnostics) | balanced non-cut control passes; chart agreement across holes ≡ conclusion | exhausted |
| 13 | `two_hole_ejection` | Dec 4 | 12/13 refereed; ejection exact on Z_J | needs 2-deletion uniqueness (TB-type); author: no third sitting; leaves O12 | exhausted |
| 14 | `spanning_counts` (W2) | Dec 6 | C1.1–C2.5 refereed; Thatte row (4)/(5): one aggregated top-layer equation per cycle length | needs non-vanishing of a deck aggregate; C2.4: ≤ 3-site tests blind even under H1 | stalled; row (5) never evaluated on any residual configuration |
| 15 | `f2_chain_gluing` (𝔽₂ Borsuk–Ulam, fields_menu §6.1) | Dec 6 | refereed: unrestricted fillings = voltage naturality only | loses named cycles | dead (unrestricted form) |
| 16 | Dominating-edge twin (DE/t1, t2) | Dec 5 | L0, L1, BU side lemmas | ML transfers verbatim, no lever | stalled, untouched since |
| 17 | `arf_card_sums` (R4, Gauss/Arf, cover parity) | r21–22 | 4 sittings; Γ formulas; cover parity C4.1–C4.3; ring normal form C4.4–C4.9; **C4.10(e)**: F = ∅, Q-girth 4, rank-3 ring excluded (paper) | O4.1: rings with connectors / F ≠ ∅; G16 complement twins | stalled → spawned #23–27 |
| 18 | `marking_survives` (N2 generalised) | r21 | refereed: fixed-point cards can all be blind (G₉); C2.2 every card map at an M-pair tears a pair; C2.4 under DD card maps are unit exchanges, \|S\| = 2 ⇒ cut, Q-girth ≥ 4 | O5 (one torn card under H1?), O6 (DD, two couples), O7 | stalled; its 3 sub-routes never run |
| 19 | `endpoint_theta` (ET1–ET3, LA1) | r23 | candidate \|F\| ≤ 1 K₂,₄-ring exclusion, paper | **independent referee never executed** | stalled (unreviewed) |
| 20 | `kelly_hom_count` | r24 | **checked** | — | foundation |
| 21 | `carrier_dichotomy` + `exotic_moves_neighbourhood` | r24 | Lean-local complete proofs: fixed-hole dichotomy (carrier or exotic involution moving N(x)); PairCO + M connected + \|F\| ≤ 2\|I\| ⇒ carrier | `GluingAtFixed` (statement compiled, `Scr/deep_exotic_moves_neighbourhood_r24_1.lean:773`; paper proof reviewed, no flaw) **never built** | stalled on named lemma |
| 22 | grh-compact determinant avoidance | r24 | review | vacuous bound; 2-adic repair ≡ target | dead |
| 23 | r25 ideas (6 Lean lenses on `PureCoreFixedPointFree`, `Scr/pure_core_target.lean:12`) | r25 | statements; `twistSwapComap` proof | triage: no 2-adic congruence can exclude the product pattern | spent |
| 24 | `balanced_cover_parity_cut` (T1b) | r25 | Lean-local `KleinCover`, `TwistBlind`; `SectionCount` and T1a `CoverPairEdgeDeck` statement-only | build recommended, not done; scope = balanced σ only (ring is unbalanced) | stalled (shrink) |
| 25 | `product_pattern_ring` | r25 | Lean-local graph-free spectral core (`k24_diag_core`, `diag_window`…); `RingSettingFEmpty` (`Scr/deep_product_pattern_ring_r25d_1.lean:21`) | graph bridge Lemma X paper; `SpectralCoordinates` open | stalled |
| 26 | B2 window / cancellation / leading (r25d2, r25d3, r26d1, r26d2) | r25–26 | Lean-local `ring_corrected_theta`, `opened_weight_zero` (`Scr/b2_cancel_r25d3.lean:490`), `sector_covariance`, equivalences WindingMassBalance ⇔ TwinChordBalance ⇔ LeadingSectorVanishing | each "next blocker" proved equivalent to the target or to emptiness (r26d2 review V1) | exhausted |
| 27 | `b2_ring_r27d1` | r27 | Lean-local `ring_not_iso`, `ring_structure`: separators lie in [n/2−L+1, n/2−1], beyond the budget of `opened_weight_zero` | `RingTwinAgreement` ≡ emptiness (review V2) | exhausted at the Kelly budget |
| 28 | Never-run menus: fields_menu §7.2 (asymmetry-critical, Schweitzer–Schweitzer), §7.1 (Ш / Grunwald–Wang), §2 degree-associated filter; options A1, D2; alpoge T2 audit, T7 | Dec 5 | statements of intent | not selected | never deepened |

## 2. Follow-up of the triages

**Round-17 triage (`deep/ideas/triage.md` §3–4).**

| Rank | Line | Followed up? |
|---|---|---|
| R1 | `quotient_descent` | **1 sitting only**; sitting 2 lost and never rerun. Sub-routes 1 (relative rigidity on a symmetric core), 2 (finite dihedral completion), 3 (FPK over ⟨τ, β̃⟩) never run. Its formal echo is #21 (`GluingAtFixed`, unbuilt). *Top-ranked line, least followed.* |
| R2 | `pinned_pair_sep` | 2 sittings; continued indirectly by `moved_hole`, `two_hole_ejection` (both exhausted). O2/O4/O7 (exotic kernel) never attacked. |
| R3 | `two_card_uniqueness` (TB, 2-card walk certificate) | **Never run.** Re-recommended by round 17, by two_hole (O12) and by `undeepened_lines.md` #2. *Ranked well, never deepened.* |
| R4 | `gauss_sum_char2` | Deepened most (arf, 4 sittings) and became the r25–27 ring lineage. |
| R5 | `quotient_profile_construction` | Blocked by safeguards; never retried. |
| U1 | `spanning_tau_parity` | Absorbed in arf C3–C4 (cover parity); mod-2 functionals blind on necklaces. |
| U2 | `extremal_card_map` | Never run. |
| i2 #8, i3 #15, i4 #3, i6 #8, i6 #9 | singletons | None run; i3 #15 and i6 #9 kill tests never executed. |

**Round-25 triage (`deep/ideas/r25/triage.md` §3):** R1 T1a `CoverPairEdgeDeck` and R2 T1b were
recommended builds; only half of T1b compiled; T1a never started. R3 `TwistSwapComap` compiles, no
consumer. Note: that triage used small-graph scripts (`WD/redteam_r25_*.py`), against the standing
no-small-n rule; its §2 is evidence only.
**`undeepened_lines.md` §4 top five:** (1) R4 → done; (2) N2 → done (#18); (3) Q-blind twin vs H1
→ only in ring form (#27: twin agreement to depth n/2−L vs separation ≤ n/2−1, no contradiction);
(4) O12 by the 2-card certificate → **never**; (5) exotic kernel O2/O7 (first lemma "θ_W = 1
contradicts H1") → **never**. Runner-up QD sub-route 3 → never.

## 3. Recurring walls

- **W0 Ledger bridge.** No implication from `S` to any ML-type Prop; H1 is an extra assumption
  whose compatibility with `S` is unexamined (§0). Kills: the *value* of every line, not its truth.
- **W1 Walk/spectral blindness.** Any invariant that is a function of walk data, characteristic
  polynomials or closed-walk ties between G and K cannot see [Q]. Source: t4 §6.4 (Hadamard K₄,₄,
  B² = 4I), t5 N1 (negative-4-cycle necklaces), Lemma N (t4 §4.1); dead end 5; kills K1, K6, K11,
  K14, K19, K20, `grh` screen.
- **W2 Coset freedom / averaging.** Counts are constant on removal-similar vertices; any "Δ = 0"
  conclusion or average over Aut(G) sees only twins. t1 §3.2, t3 Lemma SH, t2 §4.2 Prop AV.
- **W3 Kelly budget (transport wall).** Under H1, 2-WL separates G from K, so a separating pattern
  exists, but every separating hom-count pattern has ≥ n vertices (fields_menu §0, Fact W2 item 4);
  the deck gives proper-size counts only (`kelly_hom_count`) plus aggregated spanning rows (Thatte;
  `spanning_counts` C2.3). Quantitative form on the ring (#27): agreement forced for walk lengths
  k with 2(k+L) ≤ n, separation allowed up to n/2 − 1, a gap of L − 1 = e+f+3 lengths. Kills #7,
  #14's limited tests, #24–27, K8, K12.
- **W4 Q-blind radius.** Every card invariant computed within radius ⌈ℓ/2⌉−1 of the hole is a
  common function on K − x and G − x; twin configurations defeat local tags. t4 §7.1 Theorem QB,
  t4 §8; kills K15–K17, K22; arf (β).
- **W5 Exotic maps / circularity of map propagation.** Every card-map route needs a partition that
  all card maps preserve, and that is equivalent to ML (marking_survives "Where Sitting 2 stops";
  moved_hole "No map propagation for free"; f2 §5; K4, K21, K23). What survives is a profile of
  exotic automorphisms of deletions that move N(x) "on which H1 says nothing" (two_hole status);
  Lean form: `carrier_trichotomy`, `exotic_moves_fixed_vertex` (#21).
- **W6 Analogue transfer.** Formal counting (Kelly, Kocay covers, C4.1 parity) holds verbatim for
  3-uniform hypergraphs and digraphs (attack_map §1; arf C4 "What breaks elsewhere"), so it cannot
  be the whole argument; graph-specific input so far is only H1's span and block trichotomy.
- **W7 Reductio context.** Every concrete counterexample shape is itself a counterexample to the
  conjecture (`ring_not_reconstructible`), so profiles cannot be tested by instances; each
  "next blocker" in #26–27 collapsed to "the setting is empty".

## 4. Top three candidates (plus one precondition)

**P0 (precondition, not an attack; do first, cheap).** Close W0 enough to know what an ML proof is
worth. (a) Submit the case split of `S` into `S ∧ ∃τ H1` and `S ∧ ¬∃τ H1` (kernel-trivial; H1
verbatim from `lean/Recon/Statements/S_found_matching_twist_normal_form.lean:13–20`), so the first
child can consume PM and an ML-type Prop. (b) Run alpoge T2's joint-satisfiability audit: can H1,
and each conditional class (FPD, ONE, PDP, C1.15, DD below), hold together with `S`'s conjuncts
(¬half_pure, ¬pointed_pair, ¬mate, …)? Paper, no enumeration. Kill: none; it is bookkeeping. Odds
of finishing: high. Value: decides whether rounds 16–27 targeted a non-empty part of `S`.

**C1. ML under DD by card-map exchange (marking_survives O6, then induction on |S|).**
- First obligation (Lean-statable now): `DDCut` := ∀ n ≥ 3, G, τ involutive automorphism,
  `(∀ x y, G.degree x = G.degree y → y = x ∨ y = τ x)` → with `rep, M, twist, cut` verbatim from
  `S_found_matching_twist_normal_form.lean:21–27`, ∀ Q ⊆ M.edgeSet,
  `(∀ v, Nonempty (Recon.card G v ≃g Recon.card (twist Q) v))` → ∃ S, Q = cut S.
  Sub-steps: (i) DD ⇒ the integral H1 premise (degree indicators are the orbit indicators; short);
  (ii) C2.4(a),(c) degree bookkeeping — needs only `SimpleGraph.degree`, no Lemma N;
  (iii) C2.2 (refereed) in Lean — edge counting between orbits; (iv) the open finite case: two
  couples, five orbits, block types, decide whether g∘(two transpositions) ∈ Aut(C).
- Wall: W5. Why it might pass: under DD names are degrees, so card maps are confined to unit
  exchanges between consecutive-degree orbits (C2.4(a)) and the walk hull equals the support
  (C2.4(b)); |S| = 2 already forces a cut (C2.4(d)). The exotic freedom is finite and local.
- Done so far: C2.2, C2.4(a)–(f) refereed on paper (deep/marking_survives Sitting 2); the
  one-couple case of O6. Nothing in Lean.
- Odds *(judgement)*: ~20% that DD closes; ~60% that (i)–(iii) compile. It is a sub-class of the H1
  layer (shrink), but one where ML is the entire question; the hand example G₉ satisfies DD.
- Kill: a consistent two-couple block configuration in which g∘(transpositions) is not an
  automorphism (record as the first O5 seed, stop the induction); or Lemma N (paper; needed for
  C2.4(b)/(d)) failing an independent referee.

**C2. The two-card G-only certificate (triage R3 / two_hole O12).**
- First obligation: Theorem TB as a Lean class lemma (triage §0.6, five lines on paper):
  H1 (as above) ∧ aligned `twist Q` ∧ TB_x for all x, where TB_x :=
  `∀ a S', a ≠ x → Nonempty (G.induce ({x,a}ᶜ) ≃g G.induce (S'ᶜ)) → S' = {x,a} ∨ S' = {τ x, τ a}`
  → ∃ S, Q = cut S. Then the real target O12: from G − {z,y} ≅ G − {u, κ⁻¹z} (two_hole C1.2.2)
  derive, by block inversion of the 2×2 resolvent minor (the 2-point analogue of the checked
  `S_found_orbit_deletion_separation.lean:13`), that the ejection count E(z) vanishes on Z_J.
- Wall: W1. Why it might pass: it is a certificate about two subgraphs of G alone, so dead end 5
  (G–K walk ties) does not apply; the off-diagonal entry R_xa is pair data beyond single-card walks.
- Done: TB ⇒ cut (paper, triage); ejection exact on Z_J (two_hole C2.1, refereed); C1.3 checked.
- Odds *(judgement)*: ~60% for TB in Lean; ~15% that O12 holds. Even then O1 reduces only to O8,
  and the unpinned kernel O2 stays.
- Kill: R3's own test — ¬half_pure ∧ ¬pointed_pair ∧ H1 force TB_x to fail at every x on every
  lifted Q-odd cycle (then TB is empty in `S`); or the 2×2 certificate reduces to the single-card
  data that ¬WR already supplies (δ_v ⊥ 𝒰(G − v)).

**C3. Formal gluing over a rigid core, then QD sub-route 1 on the symmetric core (R1 resumed).**
- First obligation: prove `PairPart.GluingAtFixed` exactly as elaborated at
  `Scr/deep_exotic_moves_neighbourhood_r24_1.lean:773`; consumer
  `pairRigidConnectedReconstruct_of_gluing` (same file, l. 805) is already compiled.
- Wall: W5. Why it might pass: the colour-count argument (handoff "Next obligation"; review §2
  re-derived it, no flaw) glues carriers at different fixed holes without any chart agreement,
  which is exactly what W5 forbids assuming elsewhere. It would be the first compiled card-map
  gluing. Then rerun QD sitting 2 sub-route 1 (system (★_v) over a symmetric core; first test the
  marker necklace i4 #13), under the 60k-token sitting rule.
- Done: dichotomy, Line B, PairCO carrier lemmas Lean-local (#21); C1.12/C1.15 refereed paper.
- Odds *(judgement)*: ~60% that `GluingAtFixed` compiles; ~10% that sub-route 1 reaches the pure
  core. Honest scope: the compiled part needs ≥ 2 fixed points and PairCO, so it removes a regime
  and does not touch F = ∅.
- Kill: the marker necklace makes (★_v) consistent with no common γ even after core deletions
  (QD "Where Sitting 1 stops", sub-route 1) — then record sub-route 1 dead.

**Not recommended next** *(judgement)*. Continuing the ring lineage (#23–27) as a counting argument:
r27's proposed obligation (extend `opened_weight_zero` from i+j+p+q < n to ≤ n via Kocay/Thatte)
repeats `spanning_counts` C2.3, which already found that the deck supplies only one aggregated row
per cycle length at order n, not the count of the specific opened shape. Heuristically that buys
about one unit against a gap of L − 1 lengths (W3). Revisit only with a card-map input (arf (β)
points to `marking_survives`, i.e. C1). Also not next: R5 construction (W7 and safeguards), the
balanced T1 chain (#24; the ring is unbalanced).

## 5. What surprised me in the record

1. **W0.** Twelve rounds (16–27) worked inside H1, which `S` does not assume; no reduction connects
   them, round 15 prepared the split and never submitted it, and t2 §10.2 had warned that the H1
   classes may miss the hard part. The complementary layer (walk degeneracy not explained by one
   involution; t2 §10.3 suggested a relaxation "orbits of size ≤ 2 without H1 via BAL.3") has had no
   work since round 15.
2. The top-ranked line R1 got one sitting (the second was lost to the output cap) and R3 got none,
   while the fourth-ranked R4 grew into six rounds of a sub-sub-case (F = ∅, p = q = 2 ring) that
   ended twice with "next blocker ≡ the setting is empty".
3. `endpoint_theta`'s referee pass was written (`review_prompt.md`) and never executed.

## Sources read

`desk.py status <S>` (17 dead ends); `notes/rounds/15.md`, `16.md`, `16_prep/brief.md`, `17.md`,
`23.md`, `24.md`, `26.md`, `27.md`; `WD/t2.md` §5, §10; `WD/t4.md` §9; `deep/ideas/triage.md`;
`deep/ideas/r25/triage.md`; notebooks or handoffs of every line in §1; `deep/foundation_consumers.md`,
`WD/foundation_review.md`; `notes/literature/{undeepened_lines,attack_map,fields_menu,
novelty_open_core_lemmas,alpoge_methods}.md`; Scratch files at the cited lines.
