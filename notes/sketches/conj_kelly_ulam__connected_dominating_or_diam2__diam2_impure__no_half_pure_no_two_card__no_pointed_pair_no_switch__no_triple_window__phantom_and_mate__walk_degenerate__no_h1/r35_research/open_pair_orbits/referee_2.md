# Referee report 2: notebook.md, second sitting (sections 5-8)

Referee: red team, paper review (about 25 minutes). Nothing here is checked. Finding no fatal
flaw makes this a development handoff, not acceptance. Sections 1-4 were refereed in
`referee.md`.

## What I did

- I read CLAUDE.md sections 1-3, `r35_plan/research_brief.md`, `referee.md` and notebook
  sections 5-8, and checked every inference by hand.
- I read the frozen leaf's Lean statement (`lean/Recon/Statements/S_<leaf>.lean`) directly,
  not its prose summary.
- I checked that `Recon.card` and `Recon.Hypomorphic` exist in `Basic.lean` with the shapes
  that Lemma T's Lean shape uses.
- I ran one script on two named graphs, with no enumeration:
  - the graphs: K3 x K3 (n = 9), and C8 with the chords 04, 15, 26, 02, 37 (n = 8). Both have
    diameter 2 and complement diameter 2.
  - For each graph and each beta, the script checks the four-letter recurrence
    sum_w T^beta_{G-w} = (d/da1 + d/da2 + d/db + d/do) T^beta_G.
  - It then solves the linear system "L X = sum_w T_{G-w}, and the b-row of X is zero" (the
    o-row for beta = 1) for an unknown homogeneous X. The system has a unique solution, and it
    equals T^beta_G.
  - All four cases pass. The script is in the scratchpad, not in the repository.
- I opened the HTML of Aravind-Monikandan, arXiv:2601.00620v1, and read Thm 1, Thm 13,
  Cor 14, the proof of Thm 15, and the heading and opening of section 4.

## Theorem 10: correct (no gap found)

- **(i) Translation invariance.**
  - Deleting an outside vertex w removes exactly one letter from the monomial of an ordered
    pair. So sum_w T_{G-w} = L T_G with L = sum of the four partial derivatives.
  - Each T_{G-w} depends only on the isomorphism type of the card, so L T_H = L T_G.
  - d/ds P(x + s(1,1,1,1)) = (LP)(x + s(1,1,1,1)) = 0. Hence P(x) = P(x - b(1,1,1,1)), and
    P is determined by P with b = 0, which is exactly the part of P of b-degree 0.
  - Dimension check: the kernel of L in degree N has dimension C(N+2,2), which equals the
    number of monomials in a1, a2, o. So any single letter-row is a complete coordinate
    system for the kernel.
- **(ii) The zero row.**
  - The b-row of T^0 counts the ordered non-adjacent pairs with c = 0.
  - Its vanishing in H comes from the unordered codegree profile (Claim 7, phi = "both"):
    - the difference is q times (-1)^k C(N,k);
    - if q != 0, one graph has at least 2^{n-3} unordered pairs in one class;
    - 2^{n-3} > C(n,2) iff n >= 8.
  - So n >= 8 is used once, and only there.
  - The o-row for beta = 1 works the same way (phi = "neither").
  - Both transferred statistics are symmetric in (t, t'), so the unordered bound applies.
  - **Caution, not a flaw.** (i) says "any other letter in the role of b". That is pure
    algebra. Pinning by an a1-row would need the count of ordered pairs with k1 = 0, which is
    an asymmetric statistic. The ordered bound 2^{n-3} > n(n-1) needs n >= 10. The notebook
    does not use this.
- **Hypotheses against the leaf.**
  - The leaf has the clause `∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`.
  - The first half says exactly that every non-adjacent pair has a common neighbour.
  - The second half says exactly that every adjacent pair has a common non-neighbour outside
    the pair, because `Gᶜ` adjacency is `u ≠ v ∧ ¬ G.Adj u v`.
  - The hypotheses are needed only for G. As a by-product, H also has diameter 2 and
    complement diameter 2.
  - The beta = 1 half is the beta = 0 half applied to the complement of G, since the deck of
    the complement is determined by the deck of G.
- **(iii)** is correct: the three-letter specialisation is pinned by its a-row (the twins),
  and the twin count transfers by Claim 7 for n >= 8.
- **Corollary 10a** is correct, since deg t = k1 + c + beta. It holds for ordered pairs. The
  full (beta, k1, k2, c) profile is the stronger form, and (ii) already states it.
- **Breaking attempt.** A hypomorphic pair that violates Theorem 10 would need P != 0 in the
  kernel. Its b-row is a difference of two zero rows, so no such P exists. I found no failing
  step.
- **Prior art (read in the HTML).**
  - A-M Thm 15 pins the top level k1 + k2 + k3 = n - 2. That is the o-row, for G outside
    their class ℋ (domination number at least 3).
  - Their section 4 claims that domination number 2 is recognizable. That is how they get
    the vanishing for H. Positivity is an alternative route.
  - In the leaf, a non-adjacent dominating pair is allowed (the complement having diameter 2
    forbids only adjacent ones). So A-M does not cover the beta = 0 class there, and the
    b-row pinning is a genuine variant.
  - A-M Thm 13 is stated for unordered pairs with k2 != k3, where "only to u" is ill-defined.
    The notebook's ordered pairs remove this, and with it the merging problem of their
    Cor 14.
  - Novelty stays **UNVERIFIED**. I did not open GMP 2003.

## Lemma T and same-type transfer: correct

- **Lemma T** follows directly from the twin row of Claim 7 for both classes.
  - The Lean shape has the right binders: the twin-free hypothesis is
    `∀ u v, u ≠ v → ∃ w ∉ {u,v}, ¬(Adj u w ↔ Adj v w)`, and the conclusion has non-twin
    x' != y' with both cards isomorphic to `card G x`.
  - The Lean conclusion is weaker than the prose: it omits "H is twin-free". That is fine.
  - It is not vacuous.
- **Lemma 8a** is correct. The top a-coefficient P_{k*} is killed by d/db + d/do, so it equals
  lambda (b - o)^{N-k*}, with lambda a nonzero integer.
- **Proposition 8** is correct:
  - the bound is ||P||_1 <= 2 C(n,2) = n(n-1);
  - the maxima transfer to G because the three single-letter marginals are deck invariants;
  - the degree bounds are c <= deg t and deg t <= n - 1 - r.
  - Remark: for small n the conditions are nearly vacuous. At n = 8 they need Delta < 0.2 or
    delta > 6.8, so only the empty and the complete graph qualify. Theorem 10 supersedes
    them in the leaf.
- **The divisibility remark** (P is divisible by (a-b)(b-o)(a-o)) is correct.
- **Corollary 8b** is correct:
  - twin pairs of degree d = e(G) - e(F) have repeated cards with e(F) edges;
  - "F is the only repeated type with e(F) edges" is a property of the deck, so it holds in H
    too;
  - so tw_0 at degree d counts exactly the twin pairs with card type F, and C(m,2) gives the
    rest.
  - With Corollary 10a, the leaf version needs no degree condition.

## Claim 9 and the twin analysis of the leaf: correct

- **Claim 9.** D_G(x,t) = (N Δ N_F(t)) - t, and x is added to D_F(t,t') exactly when x is
  adjacent to one of the pair. The F-pair term f_k cancels.
  - The consequences for twin-free G hold: N' is not N_F(t) or N_F(t) + t, and N' contains
    exactly one vertex of every F-twin pair.
  - In the exchange case I re-derived |D_G(x, αs)| = |D_F(y,s)| + [eps != 1_C(αs)], with
    adjacency bit 1_C(s).
- **Twins in the leaf.** I checked the three readings against the Lean text.
  - e_u - e_v lies in integral H1, since twins have equal walk vectors by induction. The
    transposition is antisymmetric on H1 only if H1 is contained in Z(e_u - e_v), and the
    walk_degenerate clause gives rank at least 2.
  - In the switch clause, the twin swap is a κ with κ v = u.
  - In the unique-copy clause, h preserves C and gh preserves C, so g preserves C. For twins
    the clause therefore reduces to "unique copy and Aut(J) fixes C".
  - "Undecided" is the honest verdict. I found no twin exclusion either.

## Minor issues (none affects a claim)

1. **Section 6, "Why it does not tie the triples".** The text says removal-similarity
   survives in G - w "only when w is fixed by the card map p". As written this is false.
   - Witness: the path 0-1-2-3-4, with x = 0, y = 4 and p the 5-cycle i -> i - 1 (mod 5),
     which has no fixed point. G - 2 - 0 = K1 + K2, which is isomorphic to G - 2 - 4.
   - Survival comes from another card map, the reflection, which fixes 2. The fix is to say
     "is guaranteed when", not "only when".
2. **Section 8 continuation.** The proposed statistic "removal-similar pairs whose card map
   fixes all but j vertices" is not obviously inherited by cards. G - w can acquire card
   maps that G lacks.
   - j = 0 works only because twin-ness in G - w is equivalent to D_G(t,t') being contained
     in {w}, which is a set condition.
   - Expect the recurrence to fail for j >= 1 unless the statistic is redefined by set data
     of the D type.
3. **Vocabulary.** Section 7 says "Proved on paper". The brief uses that phrase, but
   CLAUDE.md section 1 reserves "proved" for checked results. "Argued on paper" is safer.
4. **Section 5 source record.** It says A-M was read "through a machine summary". My direct
   reading of Thm 1, 13, 14 and 15 agrees with that summary.

## Is the stopping point honest?

**Yes.**
- Section 7 lists only counting invariants, which are sums over all pairs.
- It states that none of them ties (a', y', pi') to (a, y, pi).
- It leaves twin-freeness of the leaf and the three-letter l1 bound open.
- The section 3 stopping point is correctly kept: the missing statement is still the
  repeated-card case of the conjecture.
- Theorem 10 is the one substantive new item. It is a correct, small and plausibly
  formalisable counting lemma for the leaf class at n >= 8.
