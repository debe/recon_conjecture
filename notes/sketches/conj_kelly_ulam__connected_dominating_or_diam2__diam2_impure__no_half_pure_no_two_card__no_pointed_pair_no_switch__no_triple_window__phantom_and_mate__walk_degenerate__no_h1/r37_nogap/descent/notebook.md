# Round 37, line "descent": carrying the hypomorph along Kocay's open orbit

Status: **sketch**. Nothing here is checked, nothing was formalised or compiled in Lean, and
no part of the frozen leaf is closed. "Paper proof" means an argument written out in this file
and not reviewed by anyone else. Two hand-built graphs were computed as controls (three
scripts in this directory); no enumeration and no sampling.

Outcome type: **two proofs under stated hypotheses (Theorems 9 and 10), an explicit
obstruction to the proposed induction (Claim 3), and a precise stopping point with two
missing statements.** The hypotheses of the theorems are not derived from the leaf.

## 1. What was read

Repository files, in full: `CLAUDE.md` sections 1-3; `r37_nogap/brief.md`;
`notes/literature/r35_repeated_card_sources.md`; `r35_research/open_pair_orbits/notebook.md`;
`r35_research/double_coset/notebook.md` (Claim 1b and section 2.9 in particular);
`r35_research/double_coset/referee.md` (the section 2.9 verdict) and `referee_2.md` (first
150 lines). The leaf's Lean statement was read through `python3 tools/desk.py status <leaf>`:
the conjuncts used in Claim 13 were read symbol by symbol, the others were skimmed.

Primary source opened in this sitting:
- D. G. Kirkpatrick, M. M. Klawe, D. G. Corneil, *On pseudo-similar vertices in trees*, UBC
  Technical Report 81-3 (April 1981), PDF from cs.ubc.ca, read through its OCR text layer.
  **Part**: section 2 (notation, Prop 2.1, Cor 2.6, Lemma 2.7, Cor 2.9); section 3 complete
  (Theorem A, Prop 3.1, Lemma 3.2, Cor 3.3, Lemma 3.5, Cor 3.6, Thm 3.7, Thm 3.8, with
  proofs); Theorem 5.1 (statement and the start of its proof). The statement of Lemma 3.4 is
  lost in the OCR at a page break; its proof ends with |X_j| <= |X_1| for 1 < j < s. The
  journal version was not opened; the digest gives J. Combin. Theory Ser. B 34 (1983), a
  search result gives Ser. A 34(3) 323-339: series **UNVERIFIED**.

Used only through the digest (not re-opened): Kocay 1984b (Thm 3.1, the remark below it,
Example 4.1; read in full in round 35), Stockmeyer Census II, Kocay's 3-graphs.

Used from round 35 as refereed **sketches**, not as checked results:
- open_pair_orbits Claims 1, 2, 4. The parts needed are re-proved in Claim 5.
- open_pair_orbits Claim 7 / Lemma T: for n >= 8 the number of twin pairs is a deck
  invariant. Used only in Theorem 9, case L = 3.
- double_coset Claims 1-6 and Corollaries 4a-5b (the normal form NF and its consequences).
  Used in Claim 6.
- **T1** (Tutte 1979): the characteristic polynomial is determined by the deck for n >= 3.
  Repository reading level as in round 35: read in Thatte 2005 Cor 5.2, Tutte's text not
  read. Used in Theorem 10.

## 2. Definitions

Graphs are finite and simple. G is a graph on V, n = |V| >= 4. For a graph Q on fewer than n
vertices, s(Q, G) is the number of vertex subsets of G inducing a copy of Q.

**Repeated pair.** x != y with an isomorphism theta : G - x -> G - y (a *card map*). Put
p = theta extended by x -> y, a = theta^-1(x), F = G - x, J = G - x - y, N = N_G(x),
d = |N| = deg x = deg y, eps = [x ~ y]. The pair is **hole-swapping for theta** if a = y, and
**hole-swapping** if it is so for some card map (round 35, Claim 1b: iff a = y or a and y are
similar in F). Twins are hole-swapping.

**Kocay coordinates** (digest A1; open_pair_orbits Claim 1). L >= 2 is the length of the
p-cycle of x and c_i = p^i(x), so c_1 = y, c_{L-1} = a, c_L = x. V' is the complement of the
cycle, X = G[V'], and p restricted to V' is an automorphism of X. With C_0 = N(c_1) ∩ V' and
C_i = p^i C_0: N(c_i) ∩ V' = C_{i-1}, and c_i ~ c_j iff |i - j| lies in a set D ⊆ {1..L-1}.
Hole-swapping for theta means L = 2.

**The tower.** Y is the graph on V' ∪ {c_i : i in Z} with Y[V'] = X, N(c_i) ∩ V' = p^{i-1} C_0
and c_i ~ c_j iff |i - j| in D^, for any set D^ of positive integers with D^ ∩ [1, L-1] = D.
p^ = p on V' with c_i -> c_{i+1} is an automorphism of Y. For an interval I, Y[I] is induced
on V' ∪ {c_i : i in I} (a **window**) and G_j = Y[1..j]. So G = G_L and F = G_{L-1}.

**J-pairs.** For a graph J on n - 2 vertices the **J-pair graph** 𝒥 = 𝒥_J(G) has vertex set V
and an edge {u, v} whenever G - u - v ≅ J. For a card type F: 𝒴_J(F) is the set of vertices
v of F with F - v ≅ J, and j_F(J) = |𝒴_J(F)|. Z is the set of **F-vertices** of G (G - z ≅ F),
m = |Z|. e_ZZ, e_Z0, e_00 count the J-pairs with two, one, no vertex in Z.

**Two-point form.** For a graph J on W, A', C' ⊆ W and eps in {0,1}, G(A', C', eps) is J plus
two vertices joined to A' and to C', adjacent iff eps = 1 (round 35's notation). Γ = Aut(J).
𝓜_J(F) is the set of M' ⊆ W with J + M' ≅ F. For the pair (x, y): G = G(A, C, eps) with
A = N(x) - y and C = N(y) - x.

**Hypotheses used below.**
- (H2) *tight*: exactly three vertex subsets of G induce a copy of J = G - x - y.
- (R) every automorphism of F - a fixes the set N_F(a), and every automorphism of F - y
  fixes the set N_F(y).
- (S) every eigenvalue of the adjacency matrix of J whose eigenspace is not orthogonal to
  the indicator vector 1_A is simple.
- (M) every automorphism of G_{L-2} fixes each of c_1, ..., c_{L-2}.

**Depth.** depth(G) = 0 if the cards of G are pairwise non-isomorphic; otherwise
depth(G) = 1 + max depth(F') over the card types F' of multiplicity at least 2.

## 3. Claims

### Claim 1 (the tower: Claim 1b in both directions)

(a) For j >= 2, G_j has the repeated pair (c_j, c_1) with card map p^ restricted to
G_j - c_j = G_{j-1} -> Y[2..j] = G_j - c_1, with cycle (c_1 ... c_j) of length j. In
particular the card F = G_{L-1} carries the pair (a, y) with cycle length L - 1; iterating
reaches the hole-swapping graph G_2. This is round 35's Claim 1b.
(b) (Ascent.) G is a card of multiplicity at least 2 of G_{L+1}.
(c) For 1 <= k <= L - 1 the windows Y[i+1 .. i+L-k], 0 <= i <= k, are k + 1 induced copies of
G_{L-k} in G on different vertex sets. So s(G_{L-k}, G) >= k + 1, and by Kelly's lemma the
same holds in every graph with the deck of G. For k = 2 and a != y: {x, y}, {x, a},
{y, theta y} are three different J-pairs.

*Paper proof.* p^ is an automorphism of Y mapping Y[I] onto Y[I+1]; the windows in (c) lie
in Y[1..L] = G and their complements in the cycle are pairwise different k-sets. ∎

Remark. L depends on theta and not only on the pair: adjacent vertices of the cycle C_n have
a card map with L = 2 (a reflection) and one with L = n (a rotation). The invariant of a
pair is "hole-swapping or not"; the object for all pairs at once is the J-pair graph.

### Claim 2 (a strictly decreasing deck invariant: depth)

(a) depth(G) is determined by the deck. (b) depth(F') <= depth(G) - 1 for every repeated
card type F'. (c) depth(G) >= L - 1 for every repeated pair and card map.
(d) depth(G) = 1 iff G has a repeated card and every repeated card type has pairwise
non-isomorphic cards. Then, in G **and in every graph with the same deck**, every repeated
pair is hole-swapping for every card map, Aut(F') = 1, and in G = G(A, C, eps) the
stabiliser of C in Γ is trivial.

*Paper proof.* (a), (b): depth is a function of the multiset of card types. (c) Claim 1(a):
G_j is a repeated card of G_{j+1} for 1 <= j < L. (d) For a card map theta with card F',
F' - theta^-1(x) ≅ F' - y, so theta^-1(x) = y. An automorphism of F' moving v gives two
isomorphic cards. An automorphism of J fixing C extends to F' by fixing y. ∎

So the *quantity* asked for in question (2) exists: depth is a deck invariant, decreases
strictly along the descent, bounds the orbit length, and its base is "hole-swapping with
trivial stabiliser". The induction fails at the step (Claim 3).

### Claim 3 (obstruction: the induction has no step of Kelly type)

Let P(k) be "every hypomorph of a graph with a repeated non-twin pair of depth (or orbit
length) k is isomorphic to it". P(k-1) speaks about a graph on n - 1 vertices and the graphs
having *its* deck. In the step the only graphs on n - 1 vertices are the cards, and G and H
have the same cards. So P(k-1) never meets a second graph: applied to a card of G it gives a
statement that holds in H because H has that card.

What reaches the H side is a second *pair inside the same graph F*. H = F + x'(N') has
another F-card at some y'', a card map q, and a'' = q^-1(x'); then F - a'' ≅ F - y''. So
"hypomorphy descends" has to mean:
- (D1) the 2-card descends: H - x' - y'' ≅ J for a suitable second F-vertex y'';
- (D2) the pair class descends: (a'', y'') is Aut(F)-equivalent to (a, y) or (y, a);
- (D3) the card map descends: q on F - a'' agrees with theta up to automorphisms that
  extend to F.

(D1) is settled by a count in Claims 4-5 under a stated condition. (D2) is Claim 8. (D3) is
proved under (R) or (S) in Theorems 9 and 10 and is otherwise the missing statement MS2.
Proposition 11 shows that (D3) is hardest at the base l = 1 and becomes automatic for long
orbits, so an induction upwards from l = 1 would start from its hardest case.

### Claim 4 (the J-pair graph and what the deck knows of it)

Let J be any graph on n - 2 vertices and 𝒥 = 𝒥_J(G).
(a) deg_𝒥(v) is the multiplicity of J in the deck of the card G - v. So the multiset of
(type of G - v, deg_𝒥(v)) is a deck invariant, and an F-vertex has 𝒥-degree j_F(J).
(b) m·j_F(J) = 2 e_ZZ + e_Z0 and s(J, G) = e_ZZ + e_Z0 + e_00. Hence

    e_ZZ - e_00 = m·j_F(J) - s(J, G)

is a deck invariant.
(c) A card map theta : G - x -> G - y maps N_𝒥(x) bijectively onto N_𝒥(y). For
J = G - x - y it sends y to theta y and a to x.

*Paper proof.* (a) (G - v) - u = G - u - v. (b) Count the pairs (z, u) with z in Z and
{z, u} a J-pair. (c) theta restricts to an isomorphism G - x - v -> G - y - theta v. ∎

The equations of (b) for all pairs of card types are the degree equations of a multigraph on
card types, and they admit the switch (F,F) + (T,T') -> (F,T) + (F,T'). This is the exact
reason why counting alone does not give (D1). Nothing in this claim uses symmetric
adjacency; it holds for tournaments and hypergraphs.

### Claim 5 (D1 and the generalised normal form)

Let (x, y) be a repeated pair of G and let H have the deck of G.
(a) (Dichotomy.) Either H has two F-vertices x', y'' with H - x' - y'' ≅ J, or G has a pair
{u, v} with G - u - v ≅ J and neither G - u nor G - v isomorphic to F. In particular (D1)
holds for every hypomorph when **e_00(G) = 0**; for m = 2 this is the deck condition
s(J, G) = 2 j_F(J) - 1.
(b) If x', y'' are as in (a), then H ≅ G(A', C', eps) over J with A', C' in 𝓜_J(F) and the
same eps as G.
(c) 𝓜_J(F) is a union of Γ-orbits, one for each Aut(F)-orbit on 𝒴_J(F): the orbit of
M_u = i_u(N_F(u)) for an isomorphism i_u : F - u -> J. C lies in Γ·M_y and A in Γ·M_a, and
Γ·A = Γ·C iff the pair is hole-swapping.
(d) In F-coordinates: identify H - x' with F. Then y'' and a'' = q^-1(x') lie in 𝒴_J(F), and
N_H(x') = q(N_F(a'')) + eps·{y''}, where q restricted to F - a'' is an isomorphism onto
F - y'' and every such isomorphism occurs.

*Paper proof.* (a) By Claim 4(b), e_ZZ(H) - e_00(H) = e_ZZ(G) - e_00(G) and e_ZZ(G) >= 1. If
e_ZZ(H) = 0 then e_00(G) >= 1. (b) Fix an isomorphism H - x' - y'' -> J and let A', C' be the
images of N(x') - y'', N(y'') - x'. Then J + A' ≅ H - y'' ≅ F and J + C' ≅ H - x' ≅ F. The bit:
e(H) = e(J) + |A'| + |C'| + eps', and |A'| = |C'| = e(F) - e(J) = |A|. (c) If psi : J + M' -> F
is an isomorphism and u the image of the new vertex, then i_u psi restricted to J lies in Γ
and maps M' to M_u. If g M_u = M_v with g in Γ, then i_v^-1 g i_u extended by u -> v is an
automorphism of F. For A use theta^-1 : G - y -> F, which sends x to a. (d) For v in F - a'':
v ~ a'' in F iff q(v) ~ x' in H. So N_H(x') - y'' = q(N_F(a'')), and the bit is as in (b). ∎

(e) (A spectral restriction on the switch; needs T1.) For every pair {u, w} of any graph,
φ(G - u)φ(G - w) - φ(G)φ(G - u - w) is the square of a polynomial (the (u, w) cofactor of
λ - A_G; the Desnanot-Jacobi identity for a symmetric matrix). Call two card types T, T' of
the deck *square-compatible over J* if φ(T)φ(T') - φ(G)φ(J) is a square in Z[λ]; by T1 this is
deck data. Then the two cards of every J-pair, in G and in every hypomorph, are
square-compatible. Consequently (D1) holds for every hypomorph as soon as

    sum of m_T·j_T(J) over the card types T != F square-compatible with F over J  <  m·j_F(J).

This contains the case e_00 = 0, where the sum over all T != F is already m·j_F - 2 e_ZZ.
*Proof.* If e_ZZ(H) = 0, the m·j_F ends of J-pairs at F-vertices of H are matched to ends at
vertices of other card types, and those types are square-compatible with F. ∎
The symmetric step here is the equality of the (u, w) and (w, u) cofactors.

**The symmetric-adjacency step is the bit in (b) and (d).** After the card map has
transported a neighbourhood, exactly one unordered pair {x', y''} is undetermined, it
carries one bit, and the degree of the deleted vertex, read from the edge count of its card,
fixes it.

### Claim 6 (round 35's normal form without the degree gap)

Let (x, y) be hole-swapping with e_00(G) = 0, and let 𝒴_J(F) be a single Aut(F)-orbit (for
instance: J = G - x - y occurs exactly once as an induced subgraph of G). Then every graph
with the deck of G is isomorphic to G(B, C, eps) with B in Γ·C.

*Paper proof.* Claim 5(a)-(c): 𝓜_J(F) = Γ·C, and G(A', C', eps) ≅ G(g A', C, eps) for the g in Γ
with g C' = C. ∎

Consequence. Round 35 derived NF from the degree gap (double_coset Claim 7(a)). Here NF
follows from a count of J-pairs, and R1 is allowed. Round 35's Claims 3-6 and Corollaries
4a, 4b, 5a, 5b assume only NF, so they hold in this class. The marking of the remaining
cards (its Claim 7(b), (c)) is not recovered.

### Claim 7 (tight pairs: four families, three types)

Let theta be a card map with a != y and assume (H2). Then:
(a) the J-pairs of G are {x, y}, {x, a}, {y, theta y}; 𝒴_J(F) = {a, y}; 𝓜_J(F) = Γ·A ∪ Γ·C.
(b) Let H = F + x'(N') have the deck of G and let y'' != x' be **any** vertex with
H - y'' ≅ F, with card map q and a'' = q^-1(x'). Then y'', a'' in {a, y}. With
pi = theta restricted to F - a, M = N_F(a), M* = N_F(y):

    I    (a'', y'') = (a, y):  N' = pi s(M)       + eps·{y},  s  in Aut(F - a);
    II   (a'', y'') = (y, a):  N' = pi^-1 s'(M*)  + eps·{a},  s' in Aut(F - y);
    III  (a'', y'') = (a, a):  N' = s(M)          + eps·{a},  s  in Aut(F - a);
    IV   (a'', y'') = (y, y):  N' = s'(M*)        + eps·{y},  s' in Aut(F - y).

G is the member s = 1 of I and is isomorphic to the member s' = 1 of II.
(c) In J-coordinates (transport by pi, t in Γ): families I and II are H ≅ G(tA, C, eps);
family III is H ≅ G(tA, A, eps); family IV is H ≅ G(tC, C, eps). In III and IV the pair
(x', y'') of H is hole-swapping.
(d) If theta y != a (L >= 4), 𝒥(G) is the path theta y - y - x - a, the cards T_2 = G - theta y
and T_a = G - a contain J exactly once, and in every hypomorph 𝒥 is a path t - w - w' - t'
with H - w ≅ H - w' ≅ F and {H - t, H - t'} ≅ {T_2, T_a}. If theta y = a (L = 3), 𝒥 is a
triangle in G and in every hypomorph.

*Paper proof.* (a) Claim 1(c); the three pairs are all, x lies in two of them, and
Claim 5(c). (b) The J-pairs of H include {x', a}, {x', y}, {y'', q(a)}, {y'', q(y)}. Only three
exist, the first two differ and the last two differ, so {x', u} = {y'', q(u')} for some
u, u' in {a, y}; as x' != y'' this gives y'' = u and q(u') = x'. The formulas are Claim 5(d)
with Iso(F - a, F - y) = pi·Aut(F - a) and Iso(F - y, F - a) = pi^-1·Aut(F - y). For II at
s' = 1 use theta^-1 : G - y -> F. (c) pi(M) = A, and pi s pi^-1 lies in Aut(F - y) = Γ; for II
the two attachments over F - a are pi^-1 s'(M*) and M, i.e. s'(C) and A after transport, and
G(s'C, A, eps) ≅ G(A, s'C, eps) ≅ G(s'^-1 A, C, eps). (d) Typed degrees (Claim 4(a)). ∎

Question (2) in exact form: "is hole-swapping a deck property" is the question whether
families III and IV occur for a graph that is not hole-swapping.

### Claim 8 (D2: when a non-swapping graph has no hole-swapping hypomorph)

Assume (H2) and theta y != a (so 𝒥 is a path).
(a) A member of III has s(y) != y, and a member of IV has s'(a) != a.
(b) In no member of III or IV are x' and y'' twins.
(c) If every automorphism of F - a fixes y and every automorphism of F - y fixes a, then
III and IV are empty: (D2) holds for every hypomorph. This hypothesis holds when F - a has
exactly two vertices whose deletion gives K = F - a - y and the pair (a, y) of F is not
hole-swapping in F.

*Paper proof.* (a) In III, q = s on F - a and q(a) = x', so q maps F - y onto H - a - s(y) and
{a, s(y)} is a J-pair. If s(y) = y, then {x', a}, {x', y}, {a, y} form a triangle, against
Claim 7(d). IV is the same with {y, s'(a)}. (b) If x' and a are twins, the transposition
(x' a) is an automorphism of H and H - a - y ≅ H - x' - y ≅ J, so the J-pairs contain the
triangle {x', a, y}. (c) The first sentence is (a). For the second: y and pi^-1(a) are two
vertices of F - a whose deletion gives K; an automorphism s of F - a with s(y) != y has
s(y) = pi^-1(a), and then pi s is a card map F - a -> F - y sending y to a. The case of F - y
is the image under pi. ∎

So non-swapping propagates **upwards**: if the descended pair of F = G_{L-1} is tight in
this weak sense and not hole-swapping, no hypomorph of G_L is hole-swapping. The first level
where III and IV are not excluded is L = 3, whose card F = G_2 is hole-swapping by
definition.

### Theorem 9 (tight pairs with (R))

Let (x, y) be a repeated pair with a card map theta such that theta^-1(x) != y. Assume (H2)
and (R) (for instance Aut(J) = 1).
(i) If theta(y) != theta^-1(x), then every graph with the deck of G is isomorphic to G.
(ii) If theta(y) = theta^-1(x), the same holds provided n >= 8 and G is twin-free.

*Paper proof.* By Claim 7(b), H = F + N' in one of four families, and (R) gives s(M) = M,
s'(M*) = M*. Family I: N' = pi(M) + eps{y} = N, so H = G. Family II: H ≅ G by the inverse
card map. Families III, IV: N' - a = N_F(a), respectively N' - y = N_F(y), so x' and y'' are
twins. In case (i) this contradicts Claim 8(b). In case (ii) it contradicts Lemma T of
round 35 (n >= 8: the number of twin pairs is a deck invariant). ∎

No degree gap is used, and case (i) uses nothing beyond Kelly's lemma for J and the edge
count. In the leaf class, "twin-free" in (ii) can be weakened to "no twin pair of degree d"
by round 35's Corollary 10a.

**Theorem 9' (the same beyond tightness).** Let (x, y) be a repeated pair, theta a card map,
a = theta^-1(x) != y. Assume m = 2 (F has multiplicity exactly 2), e_00(G) = 0, every vertex
of 𝒴_J(F) is similar in F to a or to y, and (R). Then every graph H with the deck of G is
isomorphic to G, or its two F-vertices are twins. The second case is impossible if
theta(𝒴_J(F) - a) != 𝒴_J(F) - y, and also if n >= 8 and G is twin-free.

*Paper proof.* In J-coordinates (R) says that Γ fixes C = N_F(y) and A = pi(N_F(a)), so by
Claim 5(c) 𝓜_J(F) = {A, C}. By Claim 5(a),(b), H ≅ G(A', C', eps) with A', C' in {A, C}:
G(A, C, eps) = G, G(C, A, eps) ≅ G, or G(A, A, eps), G(C, C, eps), where the two new vertices
are twins. In the twin case: e_ZZ(H) = 1 and e_00(H) = 0 by Claim 4(b), so every J-pair of H
meets its two F-vertices, and by twinness these have the same 𝒥-neighbours elsewhere. So H
has j_F(J) - 1 vertices outside Z of 𝒥-degree 2, while G has |(𝒴_J - y) ∩ theta(𝒴_J - a)|
(Claim 4(c)); the two numbers agree by Claim 4(a). The last clause is Lemma T. ∎

Under (H2) the condition theta(𝒴_J - a) != 𝒴_J - y is theta y != a, which is case (i).

**Theorem 9'' (hypotheses on the card F only: hypomorphs are tower extensions).** Let F be
a card of G of multiplicity at least 2, at the vertex x, and assume
- (ii) for every vertex v of F, every automorphism of F - v fixes the set N_F(v) (for
  instance: every card of F has trivial automorphism group).
For an ordered pair (u, v) of different vertices of F with F - u ≅ F - v put
N_(u,v) = pi'(N_F(u)) + eps_u·{v}, with pi' any isomorphism F - u -> F - v and
eps_u = d - deg_F(u); by (ii) this does not depend on pi'. Then:
(a) every graph H with the deck of G is isomorphic to F + N_(u,v) for such a pair, or has a
twin pair; if a != y then G = F + N_(a,y) ≅ F + N_(y,a);
(b) if moreover n >= 8, G is twin-free, and (i) the only two vertices u != v of F with
F - u ≅ F - v are a and y, then every graph with the deck of G is isomorphic to G.

*Paper proof.* H = F + x'(N'), with another F-vertex y'', card map q, a'' = q^-1(x'), and
F - a'' ≅ F - y'' by q. As in Claim 5(d), N' - y'' = q(N_F(a'')) and the bit is fixed by
|N'| = d. If a'' = y'', then q restricted to F - y'' is an automorphism, so by (ii)
N' - y'' = N_F(y'') and x', y'' are twins. If a'' != y'', then q restricted to F - a'' equals
pi' composed with an automorphism of F - a'', which fixes N_F(a'') by (ii); so
N' = N_(a'',y''). The same computation shows that N_(u,v) does not depend on pi'. For G
itself: if a = y then x, y are twins by (ii); otherwise N = N_(a,y), and the inverse card map
gives N_(y,a). (b) (i) leaves (a, y) and (y, a), and Lemma T excludes twins. ∎

This is the form of the descent that carries H: in the card-rigid regime (ii), **G and
every hypomorph are one-step extensions of the same card F along removal-similar pairs of
F**, i.e. next windows of towers through F. No count of J-pairs and no tightness is needed,
and both controls satisfy (i) and (ii) (`check_card_rigid.py`). What remains in this regime
is MS3 below: two different removal-similar pairs of F. Claim 5(a) adds that if F + N_(u,v)
has the deck of G and F - v is not isomorphic to J, then G has a J-pair disjoint from its
F-vertices.

### Theorem 10 (simple walk spectrum; needs T1)

Let (x, y) be a repeated pair, theta a card map, a = theta^-1(x) (a = y is allowed). Assume
- e_00(G) = 0 (or only: (D1) holds for the hypomorph in question);
- every vertex v of F with F - v ≅ J is similar in F to a or to y (for instance (H2));
- (S).
Then every graph with the deck of G is isomorphic to G.

*Paper proof.* By Claim 5, H ≅ G(A', C', eps) with A', C' in Γ·A ∪ Γ·C; applying an element of
Γ to both sets, C' is A or C. Let R = (λ - A_J)^-1, r_U = <1_U, R 1_U>, q_{U,U'} = <1_U, R 1_U'>.
The Schur complement of the J-block gives, for every graph G(U, U', eps),

    φ(G(U, U', eps)) = φ(J)·( (λ - r_U)(λ - r_U') - (eps + q_{U,U'})^2 ),   φ(J + U) = φ(J)(λ - r_U).

All of J + A, J + C, J + A', J + C' are isomorphic to F, so r_A = r_C = r_A' = r_C' = r. By T1,
φ(H) = φ(G), so (eps + q_{A',C'})^2 = (eps + q_{A,C})^2; both series have non-negative
coefficients, so q_{A',C'} = q_{A,C}. Partial fractions: with P_μ the spectral projections of
A_J, |P_μ 1_U|^2 = w_μ is the same for the four sets, and
<P_μ 1_A', P_μ 1_C'> = <P_μ 1_A, P_μ 1_C> for every μ. By (S), for w_μ > 0 the eigenspace is a
line with unit vector e_μ, so 1_U = Σ_μ σ_μ(U) √w_μ e_μ with signs σ_μ(U), and U is determined
by its sign vector; the second identity reads σ(A')σ(C') = σ(A)σ(C) componentwise. If C' = C:
σ(A') = σ(A), so A' = A and H ≅ G. If C' = A: σ(A') = σ(C), so A' = C and
H ≅ G(C, A, eps) ≅ G by exchanging the two new vertices. ∎

Where symmetric adjacency enters: the two off-diagonal entries of the Schur complement are
equal, so a perfect square appears and positivity selects the root; the exchange in the last
line keeps eps; and T1 itself. This extends round 35's Corollary 5a from the hole-swapping
normal form (where it concluded H = G for a similar pair) to pairs that are not
hole-swapping, with (D1) in place of the degree gap. r_A = r_C holds for every repeated
pair, not only in NF.

### Proposition 11 (marked towers: the twist lives in short towers)

Kocay coordinates, L >= 3, A = Aut(X), B_i = the setwise stabiliser of C_i in A,
S_I = the intersection of the B_i for i in I. Assume (M). Then:
(a) restriction to V' identifies Aut(F - a) with S_[0,L-3] and Aut(F - y) with S_[1,L-2];
(b) (R) holds iff S_[0,L-3] = S_[0,L-2];
(c) the chain B_0 = S_[0,0] >= S_[0,1] >= ... decreases strictly up to an index k_0 and is
constant afterwards; k_0 is at most the length of the longest subgroup chain of B_0, so
k_0 <= log_2 |B_0|. Hence (R) holds whenever L >= k_0 + 3, in particular for
L >= 3 + log_2 |Aut(X)_{C_0}|, and for all L >= 3 when p normalises B_0 (e.g. A abelian);
(d) the members of families I, II modulo isomorphisms fixing the c_i are the double cosets
S_[0,L-2] \ S_[1,L-2] / S_[1,L-1]. For L = 2 this is B_0 \ A / B_1, round 35's double cosets.

*Paper proof.* (a) An automorphism of G_{L-2} fixing the c_i preserves V', acts there as some
g in A, and g C_{i-1} = C_{i-1}; conversely such g extends by the identity. F - y is the image
of G_{L-2} under p^, and p B_i p^-1 = B_{i+1}. (b) N_F(a) meets V' in C_{L-2} and N_F(y) meets
V' in C_0, and their cycle parts are fixed pointwise. So (R) is S_[0,L-3] <= B_{L-2} together
with S_[1,L-2] <= B_0; both say that S_[0,L-2] has the order of S_[0,L-3], which is the order
of S_[1,L-2]. (c) If S_[0,k] <= B_{k+1}, conjugation by p gives S_[1,k+1] <= B_{k+2}, hence
S_[0,k+1] <= B_{k+2}. (d) In J-coordinates H = G(tA, C, eps) with t in Aut(J) = S_[1,L-2]
acting on A, whose V'-part is C_{L-1}; left multiplication by the stabiliser of C and of the
chain, S_[0,L-2], and right multiplication by the stabiliser of A, S_[1,L-1], do not change
the graph. ∎

Meaning. Under (M) and (H2) the Γ-twist at level L has at most
[S_[1,L-2] : S_[1,L-1]] classes; the product of these indices over all L is at most
|Aut(X)|, and at most log_2 |Aut(X)| levels have any twist. The base L = 2 has the largest
one. This is the transfer of the tree picture (Claim 14, item 4).

### Claim 12 (the two cards at the ends of the J-path add one level, no more)

Assume (H2), theta y != a, and let H = F + N' be in family I with card map q. Then q(y) != a,
the vertex a has 𝒥-degree 1 in H, and (straight) H - a ≅ T_a, in which case some s_1 in
Aut(F - a) has s_1(N' - a) = N - a, or (crossed) H - a ≅ T_2 and H - q(y) ≅ T_a.
Under (M), (straight) says s in S_[-1,L-4]·B_{L-2}, while H ≅ G by an isomorphism fixing the
c_i iff s in S_[-1,L-3]·B_{L-2}. The two coincide exactly when (R) holds.

*Paper proof.* If q(y) = a, the J-pairs of H form a triangle, against Claim 7(d). So H - a is
one of the two cards containing J once; in T_a = G - a the only such vertex is x, in H - a it
is x'. An isomorphism H - a -> G - a therefore maps x' to x and restricts to an automorphism
of F - a carrying N' - a to N - a. Under (M) the V'-parts are p s C_{L-2} and C_{L-1}. ∎

The cards at c_2, .., c_{L-2} and at V' are not marked by 𝒥; there the problem is a coloured
reconstruction problem for (X; C_0, .., C_{L-1}).

### Claim 13 (the leaf: two conjuncts read against Claims 4-9)

(a) The leaf negates: there is a hole-swapping pair (u, v) such that (i) the number of
ordered pairs p with G - p.1 - p.2 ≅ G - u - v whose pointed card (G - p.1, p.2) is not
≅ (G - u, v) is less than the number of ordered pairs whose pointed card is ≅ (G - u, v),
and (ii) every automorphism of G - u - v preserves all G-degrees (the conjunct beginning
`∃ u v, u ≠ v ∧ (∃ κ ..., κ v = u) ∧ ...ncard < ...ncard ∧ ∀ g ...`).
With F = G - u, J = G - u - v and O the Aut(F)-orbit of v in F: the second set has m·|O|
elements, all of them ordered J-pairs, out of 2 s(J, G). So (i) says s(J, G) < m·|O|, i.e.

    e_ZZ > m·(j_F(J) - |O|) + e_00      (Claim 4(b)).

Hence in the leaf every hole-swapping pair has e_ZZ <= m(j_F - |O|) + e_00, or an
automorphism of J that changes a G-degree. In the class of Claim 6 with j_F = 1 the first
alternative fails, so there Aut(J) does not preserve 1_A + 1_C: the leaf removes the rigid
part of the hole-swapping base and keeps its Γ-twist.
(b) The leaf also negates: some pair {u, v} has a 2-card with a unique copy in G and
Aut(G - u - v) factorising through the two stabilisers. A pair with a unique 2-card and
trivial Aut(G - u - v) is such a pair. So in the leaf **no pair has a unique and rigid
2-card**. The diameter-2 control below fails exactly this (one pair tested), so it is not
in the leaf, although it satisfies the leaf's first three conjuncts, R1, and the hypotheses
of Theorem 9.

Read by hand, not compiled. Not determined: what the triple-window, phantom and mate
conjuncts say about tight non-swapping pairs; whether (H2), e_00 = 0, (R) or (S) can hold
for a graph of the leaf.

### Claim 14 (Kirkpatrick-Klawe-Corneil: which part transfers)

TR Thm 3.7: a tree T with strictly pseudo-similar u, v is a chain
<Y^0_1..Y^0_t, Y^1_1..Y^1_t, ..., Y^{i+1}_1..Y^{i+1}_{h-1}> of rooted trees with
Y^j_k ≅* Y^0_k, t > 1, u = y^0_t, v = y^i_h. So T is a **window of a t-periodic chain**. The
proof locates the partner by uniqueness of a copy: Cor 3.6 gives |X_1| = |X_s| > |X_j| for
the blocks strictly between u and v, and by Cor 2.6 the rooted tree (T, u) has a unique
branch of size |X_s|, namely X_s. Thm 3.8 (no three mutually strictly pseudo-similar
vertices) is this uniqueness.

1. *The window structure* transfers completely: it is Kocay's open orbit (Claim 1) and
   needs no tree hypothesis.
2. *Uniqueness of the copy* does not transfer as a theorem. In a tree it comes from sizes
   of branches along the unique u-v path. In a graph it is hypothesis (H2), a deck condition
   that nothing in the leaf is known to imply. In diameter 2 no geodesic carries the chain:
   of the consecutive pairs of the cycle only {c_1,c_2}, {c_L,c_1}, {c_{L-1},c_L} are J-pairs.
3. *"No three"* corresponds to 𝒴_J(F) = {a, y}. It fails for general graphs (digest A6, A8).
4. *Rigidity along a long chain* transfers as Proposition 11.
5. Thm 5.1 (T - u ≅ T - v and T - N[u] ≅ T - N[v] force similarity) has no analogue here.

## 4. Sanity tests

**The symmetric-adjacency step** is Claim 5(b),(d): one unordered pair, one bit, fixed by
the degree read from a card. Theorem 10 uses in addition the symmetric Schur complement and
T1. Claims 1-4, 7(a), 7(d), 8(a) hold for any relational structure.

**Stockmeyer's tournaments** pass Claims 1-4 and the count in Claim 7. They leave at the
named step: the out-degree of the deleted vertex is not a deck quantity, the arc between x'
and y'' is free, and each family doubles. Theorem 9 for tournaments ends with "H is G, or G
with the arc between x and y reversed", which is the recorded shape of G_p and G_p* (digest:
an isomorphism except on one pair). Whether Stockmeyer's tournaments for p >= 8 have
repeated cards or are tight is **UNVERIFIED**. Theorem 10 fails twice more: T1 and the
square.

**Kocay's 3-uniform hypergraphs.** The degree is a deck quantity, but after transport the
n - 2 triples through {x', y''} are undetermined, with one linear condition. They leave at
the same step, by dimension.

## 5. Controls (hand-built graphs; output as printed)

- `check_tower.py` (L = 3, 4, 5). X: 21 vertices t_i, u_i, w_i (i mod 7), edges t_i t_{i+1},
  t_i u_i, u_i t_{i+1}, u_i w_i, w_i t_{i+3}, w_i w_{i+1}; |Aut X| = 7. G = X plus pendant c_j
  at t_{j-1}. For L = 4 (n = 25): twin-free, Aut(G) = Aut(F) = Aut(J) = 1, G - c_4 ≅ G - c_1,
  J-pairs exactly {c_1,c_2}, {c_1,c_4}, {c_3,c_4}; the members of I and II are isomorphic to G,
  those of III and IV have a twin pair and a different deck. L = 3: triangle. L = 5: path.
- `check_tower_diam2.py`. X on Z_13 x {a, b}: Paley graph on the a_i, its complement on the
  b_i, a_i ~ b_{i+r} for r in {0,1,3,9}; |Aut X| = 39. C_0 has 10 vertices, D = {1}, L = 4,
  n = 30. Output: G and its complement have diameter 2; Aut(G) = Aut(F) = Aut(J) = 1; no
  twins; deg x = deg y = 11 and 25 other vertices have degree 10, 11 or 12 (R1); the J-pairs
  are exactly the three windows. So the hypotheses of Theorem 9(i) are compatible with the
  leaf's first three conjuncts and with R1, at n = 30. The pair (a_0, b_5) has a unique 2-card
  with trivial automorphism group, so this graph is not in the leaf (Claim 13(b)).
- `check_card_rigid.py`. For the card F of both graphs: the only two vertices with
  isomorphic cards are c_1, c_3, and every card F - v has trivial automorphism group. So
  hypotheses (i), (ii) of Theorem 9'' hold for both.
- `check_spectral.py`. On both graphs r_A = r_C to 1e-14 (x, y are not similar). In the
  pendant control all 23 eigenvalues of J are simple, so (S) holds; in the diameter-2
  control 2 of the 9 eigenvalues in the support of 1_A are multiple, so (S) fails there.
  The square identity of Claim 5(e) is confirmed exactly (sympy) on four pairs of the
  pendant control.

## 6. Outcome

Proved on paper, with exact hypotheses:
1. **Theorem 9.** A repeated pair with a non-swapping card map, exactly three induced copies
   of G - x - y, and (R): G is reconstructible. For L >= 4 nothing else is assumed; for L = 3,
   n >= 8 and twin-free. No degree gap. **Theorem 9'** replaces "three copies" by m = 2,
   e_00 = 0 and 𝒴_J(F) inside the orbits of a and y. **Theorem 9''** has hypotheses on the
   card F alone: if every automorphism of every card F - v fixes N_F(v), then every
   twin-free hypomorph is F extended along a removal-similar pair of F; so if F has only
   one such pair, n >= 8 and G is twin-free, G is reconstructible. Both controls qualify.
2. **Theorem 10.** e_00 = 0, 𝒴_J(F) inside the orbits of a and y, and simple walk spectrum of
   J on the support of 1_A: G is reconstructible (given T1). Covers non-swapping pairs.
3. **Claims 5-7.** If no J-pair avoids the F-vertices, every hypomorph is G(A', C', eps) with
   J + A' ≅ J + C' ≅ F; round 35's normal form without the degree gap (Claim 6); in the tight
   case three explicit Γ-types.
4. **Claim 8.** A tight graph whose descended pair in F is tight and not hole-swapping has no
   hole-swapping hypomorph.
5. **Claims 2, 4(b).** Deck invariants attached to the descent: depth, and e_ZZ - e_00.
6. **Proposition 11.** In a marked tower, (R) holds once l >= 3 + log_2 |Aut(X)_{C_0}|.

Answers to the three questions.
1. The deck determines F, hence the deck of F, but not the marked structure (F; a, y). It
   determines the set 𝒴_J(F) that contains the marks when e_00 = 0, and in general only the
   number e_ZZ - e_00.
2. depth is a strictly decreasing deck invariant with base "hole-swapping", but the
   induction has no step (Claim 3) and the base is the hardest case (Proposition 11). The
   orbit length l is not a function of the pair. "Hole-swapping" is a deck property under
   the hypotheses of Claim 8(c), Theorem 9 or Theorem 10; in general this is open, first at
   L = 3.
3. From trees: the window structure and the long-chain rigidity transfer; uniqueness of the
   copy and "no three" become the hypotheses (H2) and 𝒴_J(F) = {a, y}.

**Missing statements (fully quantified).**
- **MS1 (the 2-card descends).** For all graphs G, H on n >= 4 vertices with the same deck,
  every card type F of multiplicity >= 2 and every graph J on n - 2 vertices: the number of
  pairs {u, v} with G - u ≅ G - v ≅ F and G - u - v ≅ J is the same for G and H. Claim 4(b)
  gives this number minus e_00. No route without e_00 = 0.
- **MS3 (two towers through one card; the card-rigid regime).** For every graph F
  satisfying (ii) of Theorem 9'' and ordered pairs (a, y), (u, v) of removal-similar vertices
  of F not equivalent under Aut(F) and exchange: F + N_(a,y) and F + N_(u,v) do not have the
  same deck, or are isomorphic. By Theorem 9''(a) and Lemma T this is exactly
  reconstructibility of the twin-free graphs on n >= 8 vertices having a card F with (ii) of
  multiplicity >= 2. By Claim 5(a), a failure with F - v not isomorphic to F - y needs a copy
  of F - y in F + N_(a,y) away from both F-vertices.
- **MS2 (the Γ-twist).** For every graph J, sets A, C ⊆ V(J) with J + A ≅ J + C, eps in {0,1}
  and t in Aut(J): if G(tA, C, eps), or G(tA, A, eps), or G(tC, C, eps) has the deck of
  G(A, C, eps), then it is isomorphic to G(A, C, eps). For A in Aut(J)·C this is round 35's
  missing statement. Under (H2) it is equivalent to reconstructibility of G(A, C, eps)
  (Claim 7). Proved here under (R) or (S); under (M) it can fail to be automatic only for
  L <= k_0 + 2.

The leaf: nothing here closes any part of it. R1 is compatible with all hypotheses used
(second control), but (H2), e_00 = 0, (R) and (S) are not derived from the leaf, and
Claim 13 shows that the leaf excludes rigid 2-cards, which is where (R) is cheapest.

## 7. Continuation

1. Decide (H2) / e_00 = 0 against the leaf. By Claim 13(b) a leaf graph has no unique rigid
   2-card, and its conjunct `¬ ∃ u, ∀ j, ...` gives every vertex u a neighbour y and a
   non-neighbour y' such that G - u - y, respectively G - u - y', is also the 2-card of a pair
   of the other adjacency (read by hand). The concrete question: for a repeated non-twin
   pair of a leaf graph, is there a J-pair disjoint from the F-vertices? If the leaf forces
   one, Claim 5(a) names the structure (J with four one-vertex extensions F, F, T_1, T_2
   inside G), and Claim 5(e) restricts T_1, T_2 spectrally.
2. MS2 at L = 3 under (M): X, p, C_0, C_1, C_2 with twist classes
   S_{01} \ B_1 / S_{12} and the triangle of J-pairs; for family III (s in B_0 not in B_1)
   the third card G - c_2 requires some g in Aut(X) with g{C_0, C_2} = {C_1, s C_1}. This is the smallest case where the shift p adds structure to
   round 35's double-coset problem.
3. Theorem 10 without (S): with multiple eigenvalues the identities
   |P_μ 1_A'| = |P_μ 1_A| and <P_μ 1_A', P_μ 1_C'> = <P_μ 1_A, P_μ 1_C> still hold for every μ;
   they say that the pairs (1_A', 1_C') and (1_A, 1_C) have the same Gram matrix in every
   eigenspace. Combine with the matching identities of round 35 (double_coset Claim 6),
   which also extend to the two-point form because only J + A' ≅ F was used.
4. Remove (M) from Proposition 11: |Aut(G_j)| is non-increasing in j as soon as Aut(G_j)
   fixes the end vertex c_j, so all but log_2 |Aut(G_{j_0})| windows of a tower satisfy the
   first half of (R). Missing: a statement for the given j.
