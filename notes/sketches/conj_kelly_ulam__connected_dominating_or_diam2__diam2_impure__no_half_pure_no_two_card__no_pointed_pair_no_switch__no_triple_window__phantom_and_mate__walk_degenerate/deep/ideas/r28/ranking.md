# r28 red-team ranking of map.md and outside.md

Independent judge, 2026-12-13. **Nothing here is checked.** Two compiler artifacts (Scratch, `lake env
lean`, exit 0, axioms propext/Classical.choice/Quot.sound only), no gate run:
`lean/Recon/Scratch/<S>/r28_judge_tb.lean` (new) and a re-compile of
`Scr/deep_exotic_moves_neighbourhood_r24_1.lean` (823 lines; `pairRigidConnectedReconstruct_of_gluing`
compiles, `GluingAtFixed` is a `def` only). One numeric check of two named 6-vertex graphs (§3.3);
no enumeration or search. `S`, `WD/`, `Scr/` as in map.md.

## 1. W0: verified, with one correction to the record

**The Lean statement.** The body of `S_<S>` (desk `statement_lean`, `Statements/S_<S>.lean`) is
13 conjuncts on G alone: G and Gᶜ connected with diameter ≤ 2; ¬half_pure; ¬two_card; ¬pointed_pair;
¬switch; two counting-window negations; ¬(eigen/apex); ¬triple_window; ¬phantom (∀K…); ¬mate (∀D…);
¬DWC1 (walk-degree corank ≥ 2, over ℤ); ¬WR. No τ, no involution and no automorphism group appear.
`reductions: []`, 17 dead ends.

**What is known (checked, on main).** `found_matching_twist_normal_form` (integral H1) and
`found_matching_twist_iso_cut` (real H1) both **take τ as an input**: given τ with H1, every
aligned hypomorph is G^Q, cut twists are isomorphic to G, every iso G^Q → G is a partial swap, and
acyclic M_τ gives reconstructibility. This is the direction "τ ⇒ normal form". Nothing goes from
"G ∈ class(S)" or "G not reconstructible" to "∃τ with H1".

**What is not known.** I found no argument, paper or Lean, that a non-reconstructible member of
class(S) yields an H1 pair (G, G^Q). The record says so repeatedly:
- t2 §5.1 has only a conditional converse: stable cells of size ≤ 2 **and** 𝒰 = ℝ^{π_st} ⇒ such a τ.
  Neither hypothesis follows from S.
- t2 §7 (Theorem R″ item 4) lists "every involution fails H1 or M_τ has a cycle" as a
  **property of the remainder**. So the non-H1 layer was explicitly left in the residual.
- t2 §10.2: "these classes may be disjoint from the hard part". t5 §8 item 4 and its class-body
  remark: "no member of the residual is known to satisfy H1".
- `rounds/16_prep/brief.md` frames SCL as "the hard core **in miniature**": a motivation, not a
  reduction. `rounds/16.md` "Not done": the conditional classes "may be empty inside the residual".
- `rounds/15.md` "Prepared reduction": never submitted. Even if it had been, its PM child is the
  forest case only, and its remainder keeps all of H1-with-cycles and all of non-H1.
- **Correction.** `deep/ideas/r25/triage.md` §0.1 speaks of "the paper chain from the step's class
  to the existence of τ with H1 … (Theorem PM)". No such chain exists; PM assumes τ.

**Verdict W0.** Confirmed. Rounds 16–27 worked on the all-n class "H1 graphs are reconstructible".
That is a legitimate class statement, but its intersection with class(S) is unknown, and no ledger
or paper link connects it to S. One more caveat neither file states: class(S) itself has **no known
member** (the statement's English says so), so "possibly empty" applies to the whole of S, and
not only to its H1 layer.

## 2. P0: sensible as bookkeeping only; one easy improvement; partial joint-satisfiability audit

**(a) The split is kernel-trivial.** `split` in `r28_judge_tb.lean` compiles:
`ClassReconstructible (P ∧ Q) → ClassReconstructible (P ∧ ¬Q) → ClassReconstructible P`. It
follows the tree's own pattern (class child plus remainder). Caveats:
- The second child, S ∧ ¬∃τ(involutive ∧ automorphism ∧ IntH1), is the parent minus a layer that
  may be empty. It contains every asymmetric member, and also τ = id, which ¬DWC1 already
  excludes from H1. So it is "genuinely smaller" only by an unknown amount. It honestly is the
  non-H1 layer. Its first formal obligation is unknown (see §3, row 4).
- **Improvement.** Use 3 children and let the first one close at once:
  (a) S ∧ ∃τ(H1 ∧ M_τ.IsAcyclic), which follows in a few lines from checked
  `L_found_matching_twist_normal_form` part 3 (if the H1 and `M` bodies are copied verbatim from
  `S_found_matching_twist_normal_form.lean:13–20`);
  (b) S ∧ ∃τ H1 ∧ ¬∃τ(H1 ∧ acyclic), which is the ML layer;
  (c) S ∧ ¬∃τ H1.
  Child (a) is the round-15 `involution_forest` child, now free. Its class may be empty in S, so it
  is a checked increment of **unknown** mathematical value.
- Use integral H1 throughout. iso_cut uses real H1, and `IntToRealH1` (`Scr/ideas_r25_4.lean:26`)
  is a `def` only. A consumer of iso_cut inside child (b) must prove that bridge first.

**(b) Joint satisfiability. Partial answer (paper, mine, not refereed):**
1. **¬DWC1 holds under H1 whenever |I| ≥ 2.** τ ∈ Aut gives 𝒰 ⊆ Fix τ, so 𝒰^⊥ ∩ ℤⁿ = Anti(τ) ∩ ℤⁿ,
   which has rank |I|.
2. **¬mate holds for every H1 graph whose M_τ carries a non-cut Q with no Q-odd cycle of length
   ≤ 4.** Take D = both matchings on the Q-blocks, so G Δ D = G^Q.
   - The local clause holds with y₁ = τy and w₁ = τw: degrees are τ-invariant, and τ maps
     {w, τy} to {τw, y}.
   - The balance clause holds: each D-neighbourhood is one adjacent and one non-adjacent vertex of
     the same orbit.
   - The ≤ 4-vertex induced counts agree. For each set T of ≤ 4 pairs, Q restricted to M[T] is a
     cut δ(S_T), and π_{S_T} bijects the sets with pair-support T, with G^Q[W] ≅ G[π W].
   - G ≇ G^Q by iso_cut.
3. **TB is incompatible with S (compiled).** `pointed_of_tb`: for **any** automorphism τ (H1 not
   needed), TB_x at a single vertex x implies the frozen `pointed_pair` property at u = x, so G ∉
   class(S). The proof: TB forces {x′, y′} ∈ {{x, y}, {τx, τy}}, and both are edges when xy is.
   The same holds for the dominating-edge twin, which has the same conjunct.
4. **Unexamined:** diameter 2, ¬half_pure, ¬two_card, ¬switch, the windows, ¬phantom, ¬WR.
   ¬pointed_pair demands, at **every** vertex, an adjacency-changing 2-card coincidence
   G − {u, y} ≅ G − {x′, y′} with deg x′ = deg u. Under H1, Aut G = E cannot supply one.
   That is the most likely place to find either a contradiction with H1 or an instance.

t2 §10.2's "H1 impossible for n > 4" only says that dim 𝒰 = |F| + |I| ≥ n/2 under H1, whereas the
old face has dim 𝒰 = 2. It says nothing about S. So the H1 layer is neither excluded nor
exhibited. Items 1–2 show that two of the 13 conjuncts are no obstacle.

## 3. Ranking (honest odds are my judgement)

| # | Candidate | Claims it rests on | Dead-end repeat? | First obligation Lean-statable now? | Odds |
|---|---|---|---|---|---|
| 1 | **P0′: 3-child split** (§2) | checked PM part 3; `split` compiles | no | yes, exactly | ~85% gate-accepted in one sitting; 0 conjecture progress; gives ML a frozen target |
| 2 | **C3 `GluingAtFixed`** | statement elaborates, consumer compiles (re-verified today); paper proof reviewed in r24, no flaw; my check of the \|F\| = 2 case goes through (g_x ∘ g_y⁻¹ on pairs is a partial swap by pair-rigidity) | no | yes (`Scr/…r24_1.lean:773`) | ~50% compiles; ledger value only after P0′ plus a sub-reduction of child (b); needs ≥ 2 fixed points, so it misses F = ∅ |
| 3 | C1 ML under DD | C2.4 refereed, but (b) and (d) rest on paper Lemma N; DD ⇒ H1 correct (degree indicators = orbit indicators); G₉ satisfies DD | no | (i)–(iii) yes; `DDCut` itself **is** the target, not a first obligation; "induction on \|S\|" has no stated step | (i)–(iii) ~60%; DD closes ≤ 10% (map's 20% is generous) |
| 4 | work the non-H1 layer (child c) directly | t2 §10.1(3), §10.3: the PM.1 block law survives for a pairing that is not an automorphism | no | only a relaxed PM.1 ("𝒰^⊥ ⊆ Anti(p) for a fixed-point-free pairing p ⇒ Δ lives on matching blocks of p"); no lever beyond it | block law ~70%; anything closing ≤ 2% |
| 5 | C2 two-card certificate | **full TB is empty in class(S)** (§2(b)3, compiled). What survives: the cycle-form TB (S′ restricted to sets meeting Z̃) and O12 | its own kill test fires | TB yes, but vacuous in S; the O12 block-inversion lemma is not stated | drop as stated; O12 alone ~10% |
| 6 | outside Angle 1 (deck Frobenius) | the Kelly = r = 1 Stepanov dictionary (correct, see below) | likely ≡ R1 hypothesis (its own kill) | G-only restriction identity yes | ML ~1–2% |
| 7 | outside Angle 2 (`homCount_twist` filter) | lift-count identity fine; **domination corollary false** (below) | no | identity yes; corollary as written is false | 0% as a route |
| 8 | switch to the dominating-edge twin | same 12 non-diameter conjuncts (diff checked); round 19: same ML under H1 | same W0 | no new obligation | no better than S |

**Checks of outside.md.**
- **Gaussian cut formula is twist-blind: correct, and trivially so.** ATG `main.tex:7023–7044`
  verified. r_{T_C}(S) = |π_S C||π_{J∖S} C|/|C| depends only on projection sizes, and the theorem
  itself says it holds for affine cosets. So any functional built from it gives the same value on
  σ + B¹ and σ + Q + B¹. "Every spectral functional" should read "every functional of this
  cut-rank type".
- **Kelly = r = 1 Stepanov: correct as mathematics.** D_F vanishes on each x_v = 0, so ∏x_v
  divides it, and deg D_F = |V(F)| < n gives D_F = 0. This is a valid proof of the hom form of
  Kelly's lemma, and it handles non-injective homs too. "Stepanov" is an analogy. "No deck-forced
  r = 2 exists" is a heuristic, not proved.
- **Flaw (§2 and Angle 2): "hom(F, G^ρ) ≤ hom(F, G^{σ+σ}) for every F" is false when a τ-pair
  carries an inner edge u ~ τu.** That edge imposes s_x + s_y = 1 whatever ρ is, so the all-straight
  system is not homogeneous. The note's own translation lists this equation, and
  `RingSettingFEmpty` does not exclude inner edges.
  - Witness (two named graphs, hand-checkable): pairs i, j, k pairwise joined by matchings, inner
    edge only at i, τ = (u_i u′_i)(u_j u′_j)(u_k u′_k).
  - With F = C₄: tr A⁴ = 54 for the all-straight graph and 70 with jk crossed, so the "dominating"
    reference loses.
  - The "lift ledger" filter survives only with that restriction (no inner edges on the images).
- (Unchecked: the Sherman–Morrison formula g_Ḡ(t) = unit · g_G(−t/(1+t)). On Anti-type vectors
  J vanishes and it is plausible, but the twin vectors are not antisymmetric. UNVERIFIED.)

**Checks of map.md.** Its sources are cited accurately: W0 sources; triage R3; PM lines 13–20;
GluingAtFixed at line 773 and consumer at line 805; G₉ ⊨ DD (`marking_survives/notebook.md:764`).
Corrections: C2's "Kill: R3's own test" is not an open risk (it fires, for full TB, from
¬pointed_pair alone); C1's "first obligation `DDCut`" is the whole DD target.

## 4. Recommendation

**Next action: P0′, the 3-child split of S, submitted as a kernel-checked reduction, with child (a)
closed immediately.**
- **First formal obligation:** the R-file
  `theorem Recon.Checked.R_<S>_r1 : S_<S>__h1_forest → S_<S>__h1_cyclic → S_<S>__no_h1 → S_<S>`.
  Prove it by `by_cases` twice (pattern: `split` in `r28_judge_tb.lean`). Child bodies: S's lambda
  body ∧ the τ-binder and integral H1 verbatim from `S_found_matching_twist_normal_form.lean:13–20`,
  with the `let M := …` and `M.IsAcyclic` as appropriate.
- **Then:** `L_<S>__h1_forest` from part 3 of `L_found_matching_twist_normal_form`.
- **Report it as** a checked reduction plus one checked child of a possibly-empty layer, **not**
  conjecture progress; its value is a frozen target for ML work (C1, C3) and a named remainder (c).

**Runner-up: C3.** Build `PairPart.GluingAtFixed` exactly as at `Scr/…r24_1.lean:773`. Then
reduce child (b) by "PairRigid ∧ connected M ∧ 2 ≤ |F| ≤ 2|I|" (its consumer already compiles) to
turn it into a checked class.

**Not recommended:** C2 as stated (empty in S), the two outside probes, the twin switch.

Before any more ML sittings, spend one bounded paper pass on §2(b)4: does ¬pointed_pair at a
τ-fixed vertex contradict H1? That pass decides whether child (b) is empty.
