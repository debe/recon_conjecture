# Round 81, independent review of line LADDER

Reviewer: red team, 2026-12-29. Nothing here is checked. Tags: **[local]** = Lean compile I repeated;
**[script]** = my own script; **[derived]** = paper argument. No gate, desk, git, borg message or
tracked-file edit.

## Verdict
- **The rung-1 claim stands [local, script].** Statement and encoding mean what the note says.
- **One false statement:** the "iff" in ladder.md §1 (profile condition). Its "only if" half fails; witness
  below. Nothing load-bearing uses that half for non-regular S.
- **Paper items 2-5 are correct**, with three small repairs (below). Item 4 needs `n ≥ 3`.
- **Item 4 is not new to the repo, and gives no graph I know to be outside the checked classes.**
  Round 43 Proposition F has it under parameter conditions; the two-row step is West-Zhu 2022, Theorem 3.
- There is a shorter proof of item 4 that needs only walks of length ≤ 4 and no spectra (§4).

## 1. Lean meaning
- `tame_link.lean` (sha256 2905fd14...) recompiled: exit 0, 0 errors, no `sorry`/`native_decide`; the
  round-81 theorems use `propext, Classical.choice, Quot.sound` only. `ladder.lean` hash matches; I did
  not compile it separately (its content is in the linked file).
- `ApexHagosDet' n G` = some `x` such that every K equal to G off `x`, with the closed-walk and
  total-walk numbers of G along a permutation fixing `x`, is isomorphic to G. Its negation is exactly
  "every t has a non-isomorphic mate". `tame_iff_apexHagosDet` connects it to `WholeMoveTame`, with the
  direction of π inverted correctly.
- `S.comap v.succAbove` = S - v. `swapEmb v t` is injective, misses exactly `v.succAbove t`, sends `t`
  to `v` and equals `succAbove` elsewhere: so the comap is S - t with v renamed t.
- Vertex 23: `J_iso` proves J invariant under Aut S, `J_unique` proves J(x) = J(23) only at x = 23. Sound.
- **Hypotheses of `srg_del_not_tame'`.** Mathlib's `IsSRGWith` includes complete, empty and disconnected
  graphs (with free parameters). These are vertex-transitive (mK_r and complements), so `hfix` fails for
  n ≥ 1 and the theorem is vacuous there, not wrong. n = 0 is trivially true. Regularity is used for the
  permutation and the non-isomorphism; `of_adj`/`of_not_adj` for the ties. `N` is forced to be n + 1.
- **G24 script** (own decoder, exact integers, walk lengths 0..47, enough for all lengths since the two
  recurrences have order ≤ 24 each), t = 0, 1, 7, 12, 22, 23: literal = McKay graph 0, srg(25,12,5,6),
  J = 96 at 23 only (72 or 78 elsewhere), quoted graph6 correct; K = G off t, row t differs, profile at t
  equal, profile multisets equal.
- **Simpler non-isomorphism certificate:** G24 has 63 four-cliques, the re-attachments have 66 or 67.

## 2. The false "iff" (ladder.md §1)
Claim: S - t is a mate of S - v iff R_vv = R_tt, N_v = N_t and the multisets {(R_ww, N_w, R_wv)}_w and
{(R_ww, N_w, R_wt)}_w agree. "If" is right. "Only if" fails for S = graph6 `GuEwu?` (8 vertices), v = 6,
t = 7: S - v ≅ S - t by an isomorphism sending t to v (0→1, 1→2, 2→0, 3→4, 4→5, 5→3), so S - t is a mate
(an isomorphic one), but the triples already differ at walk length ≤ 2: the vertex with (degree, 2-walks) = (3,11) is adjacent to v
and not to t. None of the graphs on 4 to 7 vertices separates the two conditions. For regular S the iff is
true (N_w is constant, so the total-walk tie gives R_wv, then the closed-walk tie gives R_ww), so the
paragraph "At every t with one S" survives. Repair: "if", or "iff for regular S".

## 3. Paper derivations
1. **Uniqueness of mates (item 2): correct.** Repairs: (a) the citation route assumes S connected, while
   `IsSRGWith` allows mK_r; the sum-of-squares argument in §4 covers all cases and removes the UNVERIFIED
   citation. (b) Say why t itself keeps its bit to v': π t = t gives deg_K t = deg_G t. The two-row
   argument is right: for x outside {w} ∪ Z, w ∈ Z forces x_t = x_v. [script] Exhaustion of all
   degree-feasible traces at every t: exactly {G, role swap} for srg25 #0/v=23, #2/v=0, #9/v=3, srg26 #1/v=0.
   The obligation in ladder.md §7.2 is true as stated for all n, including n ≤ 2 and degenerate S.
2. **Rung 2 fails for the family: correct.** For complete or empty S the stated reason ("N(v) neither
   empty nor everything") fails, but there v is not fixed.
3. **One extension never reaches rung 2 (item 3): correct.** π t = t gives deg_S t = deg_S v; S regular;
   S - t ≅ S - t' extends to S; v is fixed because K ≇ G; N(v) = ∅ or everything makes S empty or complete,
   where v is not fixed. Note: each single re-attachment has two extensions (the bit vt is free), so
   "needs two different extensions" should read "no choice of bits gives one common S".
4. **Item 4: correct for n ≥ 3.** Without it false: S = K3, S - v = K2. The hypothesis is missing in §4.
5. **Rung 2 (item 5): the description is right, and it is an equivalence.** K_t = G off t and e: K_t ≅ K
   give G - t ≅ K - e(t) with equal profiles of t and e(t). Conversely, equal profile multisets plus a card
   K - s(t) ≅ G - t with equal profile at s(t) pull back to a K_t with a permutation fixing t. s need not be
   injective; s bijective is hypomorphism (rung 3). The brief should state K ≇ G and n ≥ 3 in rung 2.
6. §5, disjoint unions and joins stay on rung 1: correct (cancellation for unions, complement for joins).
7. **Overstated in §0:** "no one-card walk statement can hold on all graphs". What fails is any statement
   using one card and pointwise closed-walk and total-walk numbers (or less). Off-diagonal walk data is not covered.

## 4. Item 4: coverage, literature, shorter proof
**Repo.** Round 43, Proposition F (`.../walk_degenerate__no_h1/r43_attack/minimal/notebook.md`, Claim 8):
the same statement and the same swap and orbit steps, for ν ≥ 9, μ ≥ 2, ν - 2k + λ ≥ 2, relative to the
unchecked Theorem 10. ladder.md does not cite it. New here: no parameter conditions, no Theorem 10,
and uniqueness for all mates, not only hypomorphs.

**Checked classes.**
- `walk_rigid_apex`, `walk_degree_corank_one`: do not contain G24 (Lean link for WR; author's evaluator
  for the other: walk+degree rank 2 of 24).
- `level_half_pure` (D) [derived]: if every isomorphism S - T ≅ S - T' with |T| = |T'| = 3 extends to
  S, and Aut S is not transitive, then S - v ∈ D for **every** v. Take u outside the orbit of v. If u ≁ v,
  a collision for a non-neighbour y ∈ N(v) maps the isolated vertex u of {v,u,y} to the isolated vertex v.
  If u ~ v, a collision for a neighbour y ∉ N(v) maps the centre u to the centre v. Both contradict the choice.
- `pure_degree_class` (P): under the same condition, S - v ∈ P whenever v is fixed by Aut S. So this
  rung-1 mechanism leads straight into P and D.
- [script, invariants that prove non-isomorphism, so membership is certain]: for all 14 non-Paley
  srg(25,12,5,6) and all 10 srg(26,10,3,4), S - v ∈ D for every v. G24 ∈ P and D.
- Rank-3 S (Paley 25 included): `two_card_narrow`, by the round-43 referee. Shrikhande - v: in
  `pointed_triple_window`, by the round-44 evaluator.
- Not settled: vertex-transitive S of rank > 3 in general, and S with non-extending triple deletions.

So a step "strongly regular minus a vertex" would be a side class with no known new member.

**Literature.** West and Zhu, *2-Reconstructibility of Weakly Distance-Regular Graphs*, arXiv:2210.11742v1
(read): strongly regular graphs on ≥ 6 vertices are determined by the (n-2)-deck. The second half of its
Theorem 3 is exactly the two-row argument of ladder.md §4. It does not state that S - v is
reconstructible, and that does not follow from it directly: the deck of S - v holds only the cards
missing v. I found no source for S - v itself (one arXiv lookup, not a full search).

**Shorter proof [derived].** The usual regular-graph argument alone gives only a k-regular completion
S', not S' ≅ S; it needs one more step, which is finite counting. Let n ≥ 6, H hypomorphic to G = S - v,
fix t, and replace H by a copy K = G off t. L = {x : deg_K x = k-1}, S' = K + v' with v' joined to L.
- |L| = k and S' is k-regular (degree sequence). With 1_L = k·1 - A1 and W_j = 1ᵀA^j 1:
  tr A'^3 = tr A^3 + 3(k²W_1 - 2kW_2 + W_3); tr A'^4 = tr A^4 + 4(k²W_2 - 2kW_3 + W_4) + 2k².
  These are homomorphism counts of graphs on ≤ 5 < n vertices: checked `kelly_hom_count`. So S' and S have
  equal tr A'^3 and tr A'^4.
- Σ_{x≠y} (codeg(x,y) - λ[x~y] - μ[x≁y])² = tr A'^4 - νk² - 2λ tr A'^3 - 2μ(νk² - νk - tr A'^3) + λ²νk + μ²ν(ν-1-k).
  It is 0 for S, so 0 for S'. S' is strongly regular with the same parameters. No connectedness, no spectra.
- Two-row argument: K = G or K = role swap. Orbit argument as in ladder.md.
For n = 3, 4, 5 S is mK_r, a complement of one, or C5, all vertex-transitive; use the round-14 walk
identities (`trace_id`, `sum_id`) instead of `kelly_hom_count` in the first step.
This route needs neither round 78 nor pointwise ties. The same first step with walk lengths ≤ 4 also serves
the mate obligation of §7.2, replacing the generating-function step.

## 5. What should change in ladder.md
"iff" → "if" in §1; add n ≥ 3 to the corollary; cite round 43 Prop. F and West-Zhu; replace the
Godsil-Royle step by the sum of squares; narrow the "no one-card walk statement" sentence.

Scripts (session scratchpad, not archived): /tmp/claude-1000/s/425738153279/scratchpad/r/{a,b,c,d,e,f}.py.
