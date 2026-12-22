# Referee report: r35b line B, `relative_deck/notebook.md`

Red-team referee, 2026-12-22. This is a paper review of a sketch and is not a result. Nothing here
is checked. I read the brief `r35_plan/research_brief.md`, the notebook,
`pseudosimilar_marked_deck.py`, and the relevant parts of `notes/literature/r35_repeated_card_sources.md`
(the Stockmeyer section) and `notes/literature/groups_and_harmonic.md` (S1, S2, S6). I ran the
script on its one named graph. I did no enumeration and no sampling. Literature statements below that
I did not read in a source during this review are marked UNVERIFIED.

## Verdicts by claim

| Item | Verdict | Exact point |
|---|---|---|
| Notation, i_G(B) independent of the φ_u | correct | replacing M_u by γM_u reindexes g ↦ γ⁻¹g |
| Claim 1 | correct | t_Q(N) = s(Q,G) − s(Q,F), with Kelly for \|V(Q)\| ≤ n−1. The orbit-sum form is right: two non-conjugate roots v, v' cannot give the same marked type, since that would compose to an automorphism of Q taking v to v'. |
| Claim 2 (8-vertex witness) | correct as stated, overstated as an obstruction | see §1 |
| Claim 3 | correct for w ∉ U_G, and imprecise in one case | see §2 |
| Claim 3, the "anchored" consequence and "y is never anchored" | correct | the step from \|N\| = \|N'\| to [w∈N] = [w'∈N'] is valid; an extension g of ψ⁻¹ gives N_F(y) = g⁻¹N_F(z) = ψ(N_F(z)), which is the twin case |
| Claim 4 | correct; the closing remark is a gap | see §2 |
| Claim 5 | correct | both directions of α = φ_u⁻¹g ∪ (x ↦ u) check; orbit–stabiliser gives c_x·\|Γ_N\| = \|Aut G\| |
| Theorem R | correct (redundant hypothesis); routine | see §3 |
| Orbit form | correct | \|Aut G\| = c_x\|Γ_N\|, so c\|Γ\|/\|Aut G\| = (c/c_x)\|ΓN\|; with c = 2, c_x = 1 it becomes 2^(d−2) > \|ΓN\| |
| Corollary R' | correct | uses e(H) = e(G), so that \|g⁻¹M'_u\| = d and w ∉ N |
| Claim 6 (a), (b) | correct | the double count (d−\|B\|)·#{g : gB ⊆ M} = Σ_m j_B(M−m) checks; (a) derives d_H = d from e(H) = e(G) before it compares sizes |
| Claim 7 | correct | e(F) ≤ e(G) − deg u ≤ e(F) forces equality; the map π ↔ (u, φ_uπ\|_F) is a bijection |
| Corollary E | correct; known in substance | see §4 |
| Claim 8 identity | correct; the "reading" is heuristic | see §5 |
| §2.9 escape analysis | tournaments: correct relative to the digest; Kocay: overstated | see §6 |
| Statement (M) | correctly stated and open, but equivalent to the goal in the covered regime | see §7 |
| Stopping point | honest, with two omissions | see §8 |

## 1. Claim 2 and the witness

I checked the witness by hand.
- X has 10 edges.
- The rotation listed maps the 8 edges of X − b0 onto the 8 edges of X − b2.
- N(b0) = {a0, c0} and N(b2) = {a2, c2}, so b0 and b2 are not twins.
- On the non-neighbours of b0 (edges a1a2, a2b2, a2c1, b2c2), the five 4-subsets carry 3, 1, 2, 3, 3 edges, so the count is 1.
- On the non-neighbours of b2 (the 4-cycle a0a1c0b0 plus the isolated vertex c1), they carry 2, 2, 2, 2, 4 edges, so the count is 0.

Aut X is trivial by hand. c1 is the unique pendant vertex, which fixes a2. a1 is the unique vertex of degree 3, and a0 is the other vertex of degree 4. b0 and c2 are separated by their paths back to a1 and a2. U_X = {b0, b2}, because X − c2 has the same degree sequence as X − b0 but not the same pendant structure at a2. So c = 2 and c_x = 1. The script agrees: |Aut X| = 1, the decks are equal for k ≤ 3 and differ for k = 4, 5, 6. The type it prints (root isolated, the single edge b2c2) has multiplicity 1 at b0 and 0 at b2, as computed by hand.

The flaw is in the conclusion drawn, not in the computation. The witness takes G = H = X. What it shows is that "the marked k-deck of (F, N)" is **not well defined** from (G, F) when c ≥ 2: it depends on which F-card vertex is called x. That is a failure of well-definedness, not an information loss between two non-isomorphic graphs. The natural invariant is the deck pooled over U_G, P_k(G) = ⊎_{u∈U_G} {type of (G[S∪u], u)}. P_k is well defined and is the object that i_G pools. Claim 2 says nothing about whether P_k is recognizable from the deck. Calling it an "explicit obstruction" to the line's premise is fair only under the per-presentation reading. The pooled premise is untouched.

## 2. Claims 3 and 4: small imprecisions

- **Claim 3, "x is never singled out".** This is true when w ∉ U_G, where all c vertices of U_G pass the test. When w ∈ U_G and c = 2, only c − 1 = 1 vertex of U_G passes, so the claim does not follow. That card is ≅ F, though, and the two-card argument only uses w with G − w ≇ F, so nothing downstream is affected.
- **Claim 4, closing remark.** "Never smaller than the orbit count used in Theorem R" is asserted without proof. It holds against |ΓN| or |Γ|, by Σ_{(y,z)} |Iso(F−z, F−y)| ≥ Σ_y |Γ_y| = |Γ|·#orbits ≥ |Γ|. It is not shown against the actual quantity in Theorem R, c|Γ|/|Aut G|, which can exceed |Γ| when |Aut G| < c. This remark is inessential.

## 3. Theorem R

I checked every step.
1. i_G(N) = |Aut G| and i_H(N) = 0. For the second, M'_u must be a d-set, which uses e(H) = e(G).
2. Pointwise, Σ_{A⊆B⊆Z} (−1)^{|B−A|} = [Z = A].
3. The cancellation uses (R) only for B ⊊ N.
4. The 2^(d−1) even-codimension sets A partition only a part of U_G × Γ.

The hypothesis |U_H| = c in (R0) is **never used**: only U_G × Γ is counted, and e(H) = e(G) is what is needed. That is harmless.

Novelty. With c = 1 this is ACKR Cor. 2.4 (m = d, k = 1, Γ = Aut F acting on V(F)), as stated in
`groups_and_harmonic.md` S1, which records it as verified from the ACKR scan. The pooled version over the c presentations is a routine variant of the same inclusion–exclusion. The proof given is self-contained, so the theorem stands as a correct sketch with no novelty claim needed. For d = 1 the bound is never met, since |Aut G| ≤ c|Γ|. It is non-vacuous only for d ≥ 2.

## 4. Corollary E: correct, and known in substance

The proof is sound.
- Edge-Kelly applies to Q = F + B, since e(Q) ≤ m − 1.
- Claim 7 transfers to H once e(H) = m and δ(H) = d.
- B = ∅ gives |U_H| = c.

The UNVERIFIED input "the degree sequence is edge-reconstructible for m ≥ 4" is true, and it is cheap to prove. Edge-Kelly gives the star counts Σ_w C(deg w, k) for k < m, which determine the degree multiset unless some vertex has degree m. In that case G is K_{1,m} plus isolated vertices, which is directly edge-reconstructible for m ≥ 4. K_{1,3} versus K_3 + K_1 is the m = 3 exception. The standard citation is the Bondy–Hemminger survey (JGT 1, 1977) (UNVERIFIED, not opened).

Novelty. Corollary E is the Nash-Williams lemma (counting form: |G →_T G| − |G →_T H| = (−1)^{m−e(T)}|Aut G| for every spanning T; see Thatte's Lemma 1 as recorded in S6, and Nash-Williams 1978 as recorded in S2) summed over the Boolean interval [F ∪ K_1, G]:

    2^(e(G)−e(K)−1) |Aut G| ≤ inj(K, G)   for every spanning K, when G is not edge-reconstructible.

Take K = F ∪ K_1, so that e(G) − e(K) = d. Claim 7 supplies inj(F ∪ K_1, G) = c|Aut F| at minimum degree. ACKR Cor. 2.5 (a fixed sub-configuration S with finite stabiliser) is the same idea in their setting. So this is a specialisation of known machinery and not a new result. The notebook already says "novelty not claimed". I could not confirm that the interval-sum form is printed verbatim in Nash-Williams 1978, Bondy 1991 or Lauri–Scapellato (UNVERIFIED). Lovász (m > N/2) is unrelated: it is the linear part, not this counting step.

## 5. Claim 8: the identity is right, the moral is heuristic

The identity is correct: S is independent in D_π if and only if π|_S is an induced embedding. In fact a finer statement holds. Kelly gives equality **for each fixed S** with |S| < n, not only summed over |S| = k, because emb(Q, ·) = |Aut Q|·s(Q, ·).

Two points about the "reading":
- **Sign.** The Möbius number of the independence complex is −I(D; −1), the reduced Euler characteristic. The notebook's version holds up to sign.
- **The conclusion is not proved.** "No vertex-deck analogue" and "no count of maps is bounded below" are not proved. What the identity shows is narrower: the available data are Σ_D f(D)·[S independent in D] for S ≠ V, and these do not invert to the exact counts f(D). It does not rule out another inversion scheme.

Label this as a heuristic, not a claim.

## 6. Escape analysis

- **Tournaments.** "N' = N Δ {antipode}, so |N'| ≠ |N|" rests entirely on the digest's reading of Stockmeyer's Census II (arXiv:2110.06158; digest lines 326–333). I did not verify it independently. Given the digest, the escape is at (R0), the out-degree, before (M) is reached. The digest itself also says that whether Stockmeyer's tournaments have repeated cards at all is open (lines 350, 383).
- **Kocay 3-graphs.** §2.9 says (M) "is false in the failing settings". For 3-graphs only the disjunction follows: either the bound 2^(d−1)|Aut G| > c|Aut F| fails for Kocay's pairs, or the 3-graph analogue of (R)/(M) fails. The notebook marks which one as UNVERIFIED. So "false" is **overstated**. The escape for hypergraphs is not located.
- **No graph-specific step is used.** No claimed step uses symmetric 0/1 adjacency. Theorem R and Claims 5–7 hold for any group action, including hypergraph links. The notebook is honest that the graph-specific step would be (M), which is missing.

## 7. Statement (M)

**As stated.** (M) is stated correctly as the multiset equality of rooted edge cards (G − uv, u) for u ∈ U_G and v ∈ N(u). By Claim 6, together with (R0), it is equivalent to the hypotheses of Theorem R. In the minimum-degree case, by Claim 7, it is equivalent to equal numbers of edge cards ≅ F + B for |B| = d − 1.

**Is it open?** To my knowledge, yes (UNVERIFIED).
- The known direction is the reverse one: the edge deck determines the vertex deck for graphs with m ≥ 4 and no isolated vertices (Greenwell 1971; Hemminger 1969 — recalled from memory, not opened). That is what makes RC imply ERC.
- "The vertex deck determines the edge deck" is open, and I know of no rooted form of it at F-card vertices.
- Kelly/Tutte/Kocay counts of spanning subgraphs do not cover it: in the leaf class F + B is connected for B ≠ ∅. I checked the notebook's argument for this. A cut vertex in a diameter-2 graph forces a dominating vertex, which disconnects the complement, so F = G − x is connected.

**Flaw in how (M) is presented.** For every G that satisfies the bound, (M) for all hypomorphs H is **equivalent** to G being reconstructible.
- One direction is Theorem R with Claim 6(a).
- The other direction is that (M) holds trivially when H ≅ G.

In the simplest covered case (c = 1, Aut F trivial, d ≥ 2) the d rooted edge cards at x literally encode N, so (M) is "reconstruct G" written differently. So, restricted to the graphs Theorem R covers, (M) is not a weaker intermediate statement. The reduction reformulates the problem and does not shrink it. Its value is only if (M) admits a handle the vertex problem lacks. The notebook hints at this ("holds whenever G ≅ H") but never says it.

## 8. Honesty of the stopping point

The notebook makes no unconditional claim of coverage, and it marks Corollary E's dependency and the Kocay bound as UNVERIFIED. That is honest. It has two omissions:
1. Claim 2 is presented as an obstruction to "the premise", but it does not address the pooled marked deck (§1).
2. The notebook does not say that (M) is equivalent to the goal on the covered class (§7).

Minor vocabulary: "Proved on paper (sketch status)" collides with the repository's vocabulary (CLAUDE.md §1). The brief permits "a theorem proved on paper" as a deliverable form, so I record this without penalty.

**No false mathematical step was found.** No counterexample to any numbered claim exists by hand check, because every numbered claim is correct.

## 9. Suggested continuation

Before attacking (M), decide whether the pooled marked deck P_k(G) is recognizable for small k relative to d. That is the well-defined form of the abandoned premise.
- If it is recognizable for k = d − 1, it gives the Γ-local part of (R) but not the global count i_G(B), so the remaining gap between the two becomes explicit.
- If it is not recognizable, a witness needs two non-isomorphic G and H, which cannot exist for n ≤ 13. So the attack has to be structural.
