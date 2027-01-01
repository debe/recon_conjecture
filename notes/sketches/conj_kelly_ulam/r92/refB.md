# Referee B: Sections 6–10 of Rutz's preprint

Scope: page 11 ("Positive and reciprocal moments") to page 20. Sections 2–5 are taken as given (referee A).
Status of everything below: [paper]. Nothing here is checked. I read the PDF pages, not only the text dump.
Script: `refB_check.py` (exact arithmetic, all assertions pass). It tests identities and parameter arithmetic, not the theorem.

**Outcome: I found no false step and no open gap in Sections 6–10, conditional on Sections 2–5 and McKay's census.**
The fills below are short and are all things the paper leaves to the reader.

## Inputs used from Sections 2–5
(2) M kills degree indicators. (3) power moments and Σ_j M_ij/(x_i − x_j) = 0. (4). (5) the budget d_U + d_V + 2 < n.
(6). M x² = 0. m ≥ 2p + 5 (Lemma 4.2). Prop 5.1 with c ≠ 0, ρ ≠ x_i on S, U of cost ≤ 2. n ≥ 14. An error in any of these
carries over. Lemma 4.2 is used in 6.2 (K ≥ 0, case (0,2), case (0,3), case (1,2)) and for q ≥ 5.

## Verdicts

| Statement | Verdict |
|---|---|
| s exists; (8); (9); the exterior form l ≥ p+s−1 | CORRECT |
| Lemma 6.1, (10) | CORRECT |
| Choice of W; (11); (12); m ≤ 3q−3e+1 | CORRECT |
| (13), (14), Lemma 6.2 | CORRECT |
| q ≥ 5, p ≥ 5, s ≥ 2; Lemma 7.1 | CORRECT |
| (15), (16), (17), (18) | CORRECT |
| Lemma 8.1, Lemma 8.2 | CORRECT |
| Test (20) | CORRECT |
| Prop 8.3 | CORRECT |
| Section 9 opening, 9.1, 9.2, (21), third walk count | CORRECT |
| Lemma 10.1, Lemma 10.2 | CORRECT |
| Conclusion of Theorem 1.1 | CORRECT, given Sections 2–5 and the census |

## Derivations and fills

**(8), (9).** Newton gives both parts. If λ = 1, the nonzero P₊ − P₋ has degree ≤ l−p and is divisible by (z−ρ)^s, so l ≥ p+s.
If λ ≠ 1, (1−λ)P₋ = (z−ρ)^s G − (P₊−P₋), so P₋^(k)(ρ) = 0 for l−p+1 ≤ k ≤ s−1. Two consecutive k ≤ s−1 ≤ l−1 would give a double root of
a derivative of a polynomial with simple real roots. So l−p ≥ s−2. Exterior ρ: one such k is already impossible, because the
derivative (degree ≥ 1) has its roots in the hull. The argument is symmetric in the two signs; Lemma 7.1 needs that.

**Lemma 6.1.** T_{s−1}((z−b)Q_b) = (z−b)T_{s−2}Q_b − b z^{s−1}[w^{s−1}]Q_b gives (10). With positive roots, [w^{s−1}]Q_b has sign
(−1)^{(l−1)−(s−1)} and is nonzero since s ≤ l. At an extreme node all z − b_a have one sign. Since (P₊/Q)' = (λ−1)(C/Q)', contradiction.
The version with p raised for one row is valid: (8) is a statement about that row alone.

**Budgets (11), (12).** W = x^{p−1}: cost q−1. W = U^s: 2s = q−1, and xU^s = U^{s−1} + ρU^s on S, so v = ρMU^s ≠ 0 (s = 1 uses M1 = 0).
W = U^{s+1} (ρ = 0): 2s+2 = q−1, v = MU^s. Positive moments: (a−1)+(q−1)+2 < n, so a ≤ n−1−q = N; a = 0 is balance.
Reciprocal: 2j+(q−1)+2 < n, so j ≤ (n−q−2)/2. deg L ≤ m−N−2 = q−e−1. Exact fits, no slack is lost or invented.

**(13), (14).** v kills y^k for −K ≤ k ≤ N, whose derivatives are N+K distinct powers; there are m−D usable gaps. The Descartes-type count is right.
q−e ≥ J+D−δ and 2J ≥ m+e−q−3 give m ≤ 3q−3e−2D+2δ+3. With m ≥ 2p+2s+1 this is (14). Enumerating parameters gives exactly (0,2), (0,3), (1,2).
- Floors: (0,2) with m = 2q+5 is tight (q+2 = ⌊m/2⌋). (1,2) with q = 7 is tight (9 = ⌊19/2⌋). Both hold.
- e = 1: 1_C is only an indicator on S. Harmless, as v vanishes off S.
- Dropping C: N+K ≤ (m−b)−(D−1)−1 gives b ≤ q−e−J+2−D; with J ≥ q−2 and b ≥ 2, only e = 0, D = b = 2, J = q−2 survive.
- D = 2 makes C an end class, so it contains an end node; v_i = 0 there means power sums agree through p. Then m ≥ 2p+2s+3 ≥ 3q.

**Lemma 7.1.** With T = Q_a^(k−1): Q^(k) = (z−b_a)T' + kT. At the l−k−1 zeros of T' its sign is that of T, which alternates; adding the two
infinities puts one zero of Q^(k) in each of the l−k intervals. So sign T'(0) depends only on the index of 0. Needs k = s−1 ≥ 1, i.e. s ≥ 2.
The row at position 2 has one node below it, so at least one sign group is entirely above: correct. ρ is not a node, so b_a ≠ 0.

**(15).** m = 2p+2s−1 would give full support in both end rows; M1_C = 0 makes the own class odd and every other class even; the two ends have
different degrees since D ≥ 2. Then e = 0 and 2(p−q)+(2s+1−q)+j = n+1−3q at equality bookkeeping, so n = 3q−1 forces p = q = 2s+1, j = 0, D = 2.
**(16).** Nonzeros of E in row i: n−1−2l_i ≤ j+3. The parity of z_i is fixed by |C| − [i∈C].

**Lemma 8.1.** The primitive N/T minus c vanishes to order exactly K+1 at u. deg N ≤ K−2 for r ≥ 3, so T^(K−1) has a double root at u.
Inherited multiple roots then contradict T(u) ≠ 0. K ≤ B−2 is used for decay. **Lemma 8.2.** The substitution checks: exponent of 1−y is −(K−B+2).

**"M annihilates" claims.** Each comes from M(w(ε)) = 0 where w is one vector over Q(ε), and M is constant. So every Laurent coefficient
of w is killed, including when the scalars α, β, γ, τ, R depend on ε. No step extracts a coefficient from a product in which such a scalar stays outside w.
- 8.3: (X−u)²(X−w)³/(X−R) = quartic + const/(X−R), needs p ≥ 5 and s ≥ 2. Its ε² coefficient is (u−w)³/(u−R₀)·ℓ² on degree u, and 0 on degree w.
- 8.3, order three: (2u − (u+w))M(ℓf) = (u−w)M(ℓf) = 0. Correct.
- 9.2: ε²M(X^a AX²) = M(X^a d), a ≤ 2, needs quartics, so p ≥ 5. The coefficients −a/2 are correct for a = 0, 1, 2.
- 9.2: M(1_{v0}B) = −½M(g'(d)ℓ²). Here g' is not zero at the other degrees. Those terms vanish because ℓ is constant there and M kills degree indicators. The paper
  does not say this.

**Limits with coalescing nodes.** All are sums of residues over whole clusters, on circles avoiding the limit poles. Scalars are in Q(ε), so limits exist
in P¹. The λ of Λ with |μ| → ∞, and R with |(R−L)/ε^k| → ∞, are both treated. In 8.3 the limit of μ is strictly interior because both levels have size ≥ 2.

**Section 9.** D = 4 (possible when j = 2) is excluded by Lemma 8.1 on three remaining poles; K = J−b ≤ (n−b)−2 holds. Then b < J for D = 3 and b ≤ J for D = 2, so 8.2
applies with |C| = b ≤ J. 9.1: U_c = O(ε^{J−b+1}) and a ≥ 2, so the C-contribution disappears. 9.2: P₀(z) = (z−u)(z+α₀(z−L)(z−H)), P₀'(v₀) = 3v₀−2u
gives the three exclusive α₀. n_w has leading coefficient −1/(Δ²(w−u)); the divisibility step and both level counts were enumerated.
Third walk count: δn_u is a multiple of Δ ≥ 2 within a range of 2, so at most two values.

**Lemma 10.1.** C(b) telescopes to −(b−a)^s [(z−a)^{s−1}]H, nonzero for u ≤ s−1. C'/C = Q'/Q at X_i follows from P/Q = 1+(λ−1)C/Q. At an extreme node all terms have one
sign, and l−u ≥ p of them blow up.
**Lemma 10.2.** Parity places r(i) in the same class for both leaves at one end. S(i,k) → 2 holds without any rate for X_i − X_k.
The four-slope identity is exact; the limit 2+2−1−1 = 2 gives τ/(D_iD_k) → −2. D_k/D_h → 1 with D_h = O(ε) contradicts ℓ_h ≠ ℓ_k.
**Conclusion.** Λ₀(b) = 0 is forced by the split at b. Then exponents m_a−J ≥ 1 and m_b−1 ≥ 1 give a nonzero residue. Correct.

## Where distinct walk rows are used (Sections 6–10)
1. Existence of s (interpolation in U on S); also v ≠ 0 and every "v = 0 on C by interpolation" (6.2).
2. Simple real nodes: interlacing in (9), the derivative fact in 7.1, strict signs in 6.1, 7.1, 10.1.
3. The row identity Σ_j M_ij/(x_i−x_j) = 0, from separate poles: used in 6.1, 7.1, 10.1. This is the essential local use.
4. Residue form (18), (19): each v_i is the residue at a simple pole.
5. Final contradictions: an A-invariant space of class-constant vectors forces equal rows (8.3, 9.1, 9.2, 10).
6. S(i,k) in 10.2 divides by X_i − X_k.
With repeated rows, 1, 3 and 5 all fail; 5 fails for good, since an invariant class partition is then the normal situation.

## Dependence on the census
n ≥ 14 is used exactly as q ≥ 5 (from n ≤ 3q+1), hence p ≥ 5 and s ≥ 2. At n = 13 the value q = 4 is possible and the quartics in 8.3, 9.1, 9.2 are not available.
So this argument does not remove the census.

## Limits of this review
One reader, by hand. Hypotheses of the steps are contradictory if the theorem is true, so no real instance can exercise a whole lemma; the script tests only
the pieces that make sense alone. The proof stands or falls with Sections 2–5: there I read, but did not referee, Lemmas 2.2, 3.1, 4.2 and Prop 5.1.
