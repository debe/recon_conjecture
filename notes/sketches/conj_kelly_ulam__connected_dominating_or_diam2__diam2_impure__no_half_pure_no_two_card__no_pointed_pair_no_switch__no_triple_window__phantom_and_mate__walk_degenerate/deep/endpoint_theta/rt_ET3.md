# Red-team review of ET1, ET2, LA1, ET3 (endpoint_theta/notebook.md)

**Verdict: NO GAP FOUND.** Every inference in ET1, ET2, LA1 and ET3 was re-derived line by line. The
hypotheses used are listed in §7. This is a red-team pass on a paper sketch. Nothing here is
checked, and finding no gap is not acceptance.

Scope: `notebook.md` (ET1, ET2, LA1, ET3, the paper consequence, and the spectral control),
`exact_controls.py` (run: both asserts pass), `review_prompt.md` checks 1–6, and the shared inputs it
cites: t4.md §1 and §6.1–6.3, t2.md §5 (the definitions 𝒰 = 𝒲 + 𝒟 and H1, t2.md l.43 and l.294),
and arf_card_sums C4.4, C4.5 and C4.10. I also read `deep/b2_ring_r27d1/{handoff,review}.md`.
Helper: `rt_ET3_identities.py` (random check of pure graph identities; no hypomorphism).

## 1. Coefficient (3), with the sheet factors — correct

- S_uv = (A_uv + A_{u,τv})/2 = B_ij/|j|, so (S^m)_uv = (B^m)_ij/|j|, which is /2 for a pair orbit j.
- T_uv = (A_uv − A_{u,τv})/2 = sheet(u) sheet(v) C_ij/2, with C_ii = −ι_i. The sign at v = τu checks:
  (−1)(−ι)/2 = ι/2.
- ST = A²(1+τ)(1−τ)/4 = 0, so A² = S² + T² and A³ = S³ + T³.
- Expand (S²+T²)³. The odd powers of T² carry sheet(u)sheet(v), and the sum over the two sheets of
  v kills them. This holds also for i = j. Fixed vertices see only S.
- The surviving term is 3·S²(T²)². Its weight is 4 (sheets) × (B²/2) × (C²)²/4 = ½B²(C²)², times 3,
  which gives the factor (3/2) of (1). g is an orbit function and is common to G and K, since
  A^s_K = A^s_G.
- Bracket: (C²_ij)² is a sum over closed 4-walks i→k→j→k′→i, loops included. The twist changes each
  Q-odd walk by −2σ.
  - Under Q-girth 4, a Q-odd closed 4-walk is one traversal of a Q-odd 4-cycle, with no loop. A
    non-simple closed 4-walk splits into closed walks of length < 4, one of which would be Q-odd.
    A walk with a loop has ≤ 3 edges.
  - At (A_s, C_t) only Z_st occurs, through two walks (via a and via b), so the entry is −4σ(Z_st).
    This is (2).
  - At (a, b) the entry is −4ε(Σx)(Σy) = 0.
  - Adjacent and equal endpoints are not opposite on any Z, so they have no Q-odd 4-walk.
- Then (3/2)·Σ_st[g(A_s) + g(C_t)]·B²_{AsCt}·(−4εx_s y_t), using B²_{AsCt} = B²_{CtAs} for two pair
  orbits. This is −6ε…, which is (3). ET1 follows with g = 1_{A_s}, 1_{C_t}.
- Theta 2,2,1: the weight is 4 × (C²)²/4 × B/2. The cross term S²T²T counts closed 3-walks and has no
  Q-odd one. This gives −4εΔ(B). Correct.

## 2. H1 orbit indicator as a common G/K tree function within the budget — correct

- 𝒰 = span{w_k} + span{degree-class indicators} (t2 l.43). H1 gives 𝒰 ⊇ Fix(τ) (t2 l.294).
- Walk part: w_k for k ≥ r lies in the span of w_0..w_{r−1}. The rooted path has k ≤ r − 1 ≤ N − 1
  edges.
- Degree part: Lagrange interpolation on D ≤ N values gives deg^e with e ≤ D − 1 ≤ N − 1. That is
  the star K_{1,e} rooted at its centre.
- Tree counts use only A^s, which is unchanged by the twist, so they agree pointwise in G and K.
  The hom-count side of Kelly is unlabelled (t4 §6.2 argument; the checked
  `…disconnected__kelly_induced_count`). No labelled deck is used.
- Budget: the test graph has 5 + (N − 1) vertices, and this is ≤ n − 1 ⇔ |I| ≥ 5. The ring gives
  |I| ≥ 6.
- Linearity in g is legitimate: each tree's test graph satisfies hom(H_T, G) = hom(H_T, K).

## 3. Every Q-odd closed 5-walk (no Q-odd 5-cycle) — correct, all four cases

Classification:
- 5 non-loop steps: the walk is a simple 5-cycle, or it splits at a repeated vertex into closed
  walks of 2 + 3 steps (a 1-step closed walk needs a loop).
  - The 2-step walk is a backtrack. The 3-step walk is Q-even by Q-girth 4. So the walk is Q-even.
  - A simple 5-cycle is excluded by hypothesis.
- 4 non-loop steps + 1 loop: a traversal of some Z_st with one loop inserted.
- ≤ 3 non-loop steps: impossible.

Per walk, the difference is (−σ)(−ι_v) − σ(−ι_v) = 2σι_v.

- **Opposite (A_s, C_t).** The 2-step path is A_s→h→C_t with h ∈ {a, b} and no loop: a loop would
  need an edge A_sC_t ∉ Z_st. The 3-step path back is C_t→h′→A_s, with the loop at C_t, h′ or A_s.
  The total is 2σ(2ι_As + 2ι_Ct + ι_a + ι_b). This is (5).
- **Opposite (a, b).** By the same count, each Z_st gives 2σ(2ι_a + 2ι_b + ι_As + ι_Ct). The sum
  over s, t is zero inside the single entry (a, b).
- **Adjacent (hub, A_s).** The 2-step path must be edge + loop: a 2-edge path along a 4-cycle joins
  opposite vertices. Both Z_s1 and Z_s2 contribute to the same entry, 2εx_s y_t(ι_h + ι_As), and
  Σ_t y_t = 0. The case (hub, C_t) is symmetric.
- **Equal endpoints.** The 2-step part would use 0 or 2 copies of one edge, which is not a
  traversal.

The weighted sum then vanishes by ET1: each ι-term depends on at most one of s and t. The first
term is (1/2)·2·Σ B³(−4εx_s y_t) = −4εΔ(B³). ET2 is correct.

## 4. Annihilator degree, multiplicities, hidden/main coincidence — correct

- f_x(i) = c_i⟨x, v_i⟩ is interpolated by a polynomial u with deg u ≤ r − 1.
- Σ_i P(θ_i)/ω′(θ_i) = [t^{r−1}]P for deg P ≤ r − 1. The vanishing at k = 0..κ − 1 kills the top
  κ coefficients one at a time, and k = κ makes deg u = r − 1 − κ exact. This needs κ ≤ r − 1, which
  H1 supplies.
- The split ⟨x, p(L)y⟩ = ⟨x_W, p(L)y_W⟩ + ⟨x_⊥, p(L)y_⊥⟩ is by subspace, not by eigenvalue. So a
  λ in W⊥ equal to some θ_i is harmless.
- q kills every hidden atom with b_λ ≠ 0. At such a θ_i, q(θ_i) = 0, which is only one more root
  of qU.
- The root count is right: qU ≠ 0 has degree D + h < r, so it cannot vanish at the r distinct θ_i.
- h ≤ dim W⊥ = N − r.
- Algebra: ¬(D + 2h ≤ m0) gives κ_x + κ_y ≤ 2r + 2h − m0 − 3, which is (LA1) as written.

## 5. Walk depths, their sum bound, the final inequality — correct

- **C4 test.** Each Z_st has 8 traversals. The tagged opposite positions go to (A_s, C_t), (C_t, A_s),
  (a, b) and (b, a), twice each.
  - The hub terms die under Σx = Σy = 0.
  - The difference is −4ε[δ_A(w_i)δ_C(w_j) + δ_A(w_j)δ_C(w_i)]. The constant was confirmed
    numerically (§8).
  - The budget is 4 + i + j ≤ n − 1.
- **(6).** If κ_A + κ_C ≤ n − 5, the C4 test with (i, j) = (κ_A, κ_C) is nonzero, so κ_A + κ_C ≥ n − 4.
  - Then d_A + d_C = 2N − κ_A − κ_C ≤ 2N − n + 4 = |F| + 4.
  - The depth-one remark is consistent with this but not needed for (6).
- **Auxiliary condition.** n − 4 = N + |I| − 4 ≥ N + 2 ⇔ |I| ≥ 6. This is tight but holds, and
  r + h − 2 ≤ N − 2.
- **Direct cross-check.** D + 2h = 2(r + h) − 2 − (κ_A + κ_C) ≤ 2N − n + 2 = |F| + 2 ≤ 3 = m0. So the
  moments 0..3 suffice for p = q²U, and the contradiction follows. For |F| = 2 the bound is exactly
  6 against 6, matching the stated scope.
- **Moments.** m = 0 holds by disjoint support. m = 1 is the theta 2,2,1 test, m = 2 is ET1, and
  m = 3 is ET2. The inner product ⟨f, g⟩ = Σ|i|fg makes B self-adjoint, and ⟨δ_A, B^m δ_C⟩ = 2Δ(B^m).

## 6. Cycle rank of M versus the shortest-cycle union — correct, with one presentation point

- If β(M) = 3 and M ⊇ K_{2,4} (β = 8 − 6 + 1 = 3), the two cycle spaces coincide. So every cycle of
  M is an edge set of K_{2,4}, which is bipartite, and there is no 5-cycle at all.
- The notebook correctly says that this uses β(M), not β(H). A longer Q-odd 5-cycle can exist when
  only β(H) = 3; my `--odd5` control shows that ET2's formula then fails, as the notebook warns.
- **Presentation point, not a gap.** To place such an M inside the ET3 setting you also need:
  - "the Q-odd 4-cycles are exactly the Z_st", that is, D_1 and D_2 are Q-even, from C4.4(c);
  - (P), from C4.4(a).
  Both are refereed claims for **aligned** hypomorphs. The paper-consequence paragraph does not
  restate "aligned". It is implicit from the C4.10/O4.1 context, but it should be stated.
- **Wording.** "Let C be the antisymmetric signed matrix": C is a symmetric matrix. It represents the
  τ-antisymmetric part T. This is harmless.

## 7. Hypotheses actually used

1. G finite simple; τ an involutive automorphism; K = G^Q with Q ⊆ E(M). Inner bits and C_ii are
   unchanged by Q, and τ ∈ Aut(K).
2. G and K hypomorphic. This is used only through the hom-count corollary of the checked Kelly
   induced count (paper step, standard), for four test families:
   - theta 2,2,2 with a tree of ≤ N − 1 edges at an endpoint;
   - theta 2,2,1;
   - theta 2,2,3;
   - C4 with pendant paths, 4 + i + j ≤ n − 1.
3. Q-girth exactly 4. The Q-odd 4-cycles are exactly the four Z_st, on six distinct pair orbits.
4. (P): σ(Z_st) = εx_s y_t.
5. No Q-odd simple 5-cycle in M (ET2 only).
6. H1, 𝒰 = 𝒲 + 𝒟 ⊇ Fix(τ). It is used twice:
   - the orbit indicators of A_1, A_2, C_1, C_2 lie in 𝒫_{N−1};
   - each twin pair is separated by its degree or by some w_k with k ≤ r − 1.
7. |I| ≥ 6 (from the ring) and |F| ≤ 1.

Not used: connectivity of G or M, the signs of D_1 and D_2, alignment beyond (P), and any labelled
deck.

Not re-checked by me: the derivation of (P) and of "Q-odd 4-cycles exactly the Z_st" from alignment
(C4.4(a), (c), refereed in sitting 4), and the hom-count corollary itself.

## 8. Searches (pure graph identities only; no hypomorphism)

`rt_ET3_identities.py` builds random G with an involution. Each instance has:
- the K_{2,4} ring with (P), random ε, and Q = {bA_1, bA_2};
- random complete/empty blocks, random inner bits, and 0–2 fixed vertices;
- extra M-structure attached to the ring by at most one edge per component, with Q-even triangles and
  5-cycles among the extras.

n is between 16 and 26. For each instance it compares the exact integer values of:
- hom(theta 2,2,2 + orbit tag), with an arbitrary integer orbit function g, against (3);
- theta 2,2,1 against −4εΔ(B);
- theta 2,2,3 against −4εΔ(B³) + Σ B²·(5);
- the C4 + pendant-path test against −4ε[…], for i, j ≤ 3.

Results:
- Default run: 300 instances, 0 failures.
- `--twin4` (extra orbits X ~ A_1, A_2 and Y ~ C_1, C_2, which add Q-even 4-cycles through the ring):
  300 instances, 0 failures.
- `--odd5` control (adds a Q-odd 5-cycle A_1–X–Y–C_1–b): 300/300 failures of the ET2 identity only,
  so the test has teeth.

Reported as: **no witness found (random, 300 + 300 instances, n ∈ [16, 26])**. This confirms nothing
about ET3.

## 9. Bearing of b2_ring_r27d1 on ET3

- **No mathematical conflict.** r27d1 treats F = ∅ with connectors e, f > 0. ET3 is e = f = 0,
  |F| ≤ 1.
- **Its framing applies to ET3 as well.**
  - ET3's hypotheses include H1 and a non-cut Q (Q-odd cycles exist). By the checked
    `found_matching_twist_iso_cut`, G^Q ≇ G.
  - So any instance of the ET3 setting is a hypomorphic, non-isomorphic pair: a counterexample to
    the conjecture with n = 2|I| + |F| ≥ 12.
  - ET3 is therefore a reductio. It cannot be refuted by exhibiting an instance short of refuting
    the conjecture itself, and a small-n search for an ET3 counterexample is pointless.
- **"Separators beyond the Kelly budget" agrees with (6).** κ_A + κ_C ≥ n − 4 says exactly that the
  separators lie past the C4-test budget. ET3 does not try to reach them by Kelly. It turns that
  fact into the dimension bound d_A + d_C ≤ |F| + 4 and plays it against LA1. So the r27d1 obstacle
  is not an objection to ET3's step.
- **r27d1's ring_order_bound** for e = f = 0 gives n ≥ 12, which matches |I| ≥ 6.

## Sources

- notebook.md (ET1 l.78–119, ET2 l.121–163, LA1 l.165–208, ET3 l.210–239).
- t4.md §1 and §6.1–6.3.
- t2.md l.43 and l.294.
- arf_card_sums/notebook.md C4.4, C4.5 and C4.10 (l.219–260, l.2644–2724).
- b2_ring_r27d1/handoff.md and review.md.
