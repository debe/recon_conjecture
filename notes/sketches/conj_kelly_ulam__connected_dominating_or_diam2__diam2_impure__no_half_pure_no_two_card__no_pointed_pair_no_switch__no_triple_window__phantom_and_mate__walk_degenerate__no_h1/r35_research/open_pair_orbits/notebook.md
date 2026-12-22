# Round 35b, line A: open pair-orbits of a card map

Status: paper sketch. Nothing here is checked, and nothing is compiled in Lean. No part of the
frozen leaf is closed. Outcome type: **precise stopping point**, with one small side lemma on
paper (Claim 7) and an explicit description of what a counterexample would need.

## 1. What was read

- `r35_plan/research_brief.md`, `notes/literature/r35_repeated_card_sources.md` (the digest),
  `deep/ideas/r35/{triage,i1,i2,i5,i6}.md`, and `notes/literature/card_maps_beyond_counts.md`
  sections 2.1 and 2.2.
- **No primary source was opened in this sitting.** Kocay 1984b (Thm 3.1, the remark below it,
  Thm 3.3, Example 4.1) is used only as summarised in the digest, section A1. Kocay's 3-graphs
  are used only as summarised in `card_maps_beyond_counts.md` 2.2 (read there from Cooper and
  Okur, arXiv:2312.16152v2). Stockmeyer's Census II is used only through the digest.
- One new item, **abstract only**: J. A. Aravind and S. Monikandan, *A Reduction of the
  Reconstruction Conjecture using Domination and Vertex Pair Parameters*, arXiv:2601.00620
  (Jan 2026). The abstract says they define pair counts dv, dav (non-adjacent and adjacent
  pairs, classified by common and exclusive neighbours) and argue they are reconstructible for
  connected graphs on at least 12 vertices with domination number at least 3. This overlaps
  Claim 7 below. The paper text was not read: **UNVERIFIED**.
- Used as stated in the brief and not re-derived: Kelly's lemma, the edge count and the degree
  sequence from the deck. The reversal lemma is re-derived in Claim 3.

## 2. The argument

### Definitions

G is a graph on V, |V| = n >= 3. x != y, and theta : G - x -> G - y is an isomorphism. p is
the permutation of V with p = theta off x and p(x) = y. So p preserves adjacency of every pair
that avoids x. Put a = p^-1(x), F = G - x, N = N_G(x), d = |N|, eps = [x ~ y].

Let l >= 2 be the length of the p-cycle of x and c_i = p^i(x), so c_1 = y, c_{l-1} = a,
c_l = x. Let V' be the complement of that cycle; p(V') = V'.

P is the partial map {u,v} -> {pu,pv} on unordered pairs, defined on the pairs that avoid x.
Its image is the set of pairs that avoid y. A **pair-orbit** is a component of the functional
digraph of P. P is injective, so a component is a cycle (**closed**) or a directed path
(**open**) from a pair with no preimage (a pair containing y) to a pair with no image (a pair
containing x). Adjacency is constant on every pair-orbit, because P preserves it.

### Claim 1 (normal form: the full list of pair-orbits)

The pair-orbits are exactly:
- (a) closed: the orbits of <p|V'> on the pairs inside V';
- (b) for d' = 1, ..., l-1 the **difference orbit** O_d' = { {c_i, c_{i+d'}} : 1 <= i <= l-d' },
  from {y, c_{1+d'}} to {c_{l-d'}, x};
- (c) for v in V' the **cross orbit** O_v = { {c_i, p^{i-1} v} : 1 <= i <= l }, from {y, v} to
  {x, p^{l-1} v}.

There are n - 1 open orbits. Each contains exactly one pair at x, as its last element, and the
map (open orbit) -> (its end {x,b}) is a bijection onto the pairs at x. The first-return map of
i6 is r(c_i) = c_{l-i} on the cycle and r = p^l on V'.

*Proof.* P shifts the index of a cycle vertex by one and applies p on V'. A pair with a vertex
on the cycle reaches a pair containing c_l = x after finitely many steps, so it lies in an open
orbit; a pair inside V' never does. The pairs listed in (b) and (c) are P-chains by direct
computation, they start at a pair containing c_1 and end at a pair containing c_l, and they
partition the pairs that meet the cycle: (b) has sum_{d'} (l - d') = l(l-1)/2 pairs and (c)
has l|V'|. The count of open orbits is (l - 1) + (n - l). QED.

Consequence (Godsil-Kocay parametrisation, secondary in the digest): the graphs having p as a
filled card map are exactly the 2-colourings of the pair-orbits. In coordinates: a graph X on
V' with p|V' in Aut(X); a set D in {1..l-1} (c_i ~ c_j iff |i-j| in D); a set C' in V'
(N(c_i) cap V' = p^{i-1} C').

### Claim 2 (rigidity: F, the card map and the degree determine G)

Every open orbit except O_{l-1} = { {x,y} } contains a pair of F. Hence G is determined by
F, the triple (a, y, pi) with pi = p restricted to F - a (an isomorphism F - a -> F - y), and
the bit eps; and eps = d - deg_F(a). Explicitly N = pi(N_F(a)) + eps*{y}.

*Proof.* O_d' with d' <= l-2 contains {c_1, c_{1+d'}}, which avoids x. O_v contains {c_1, v}.
O_{l-1} is the single pair {x,y}. The formula is the statement that the end of each open orbit
has the colour of its predecessor {a, u} -> {x, pu}. The degree gives |N| = d. QED.

**Where 2-uniform symmetric adjacency enters.** The only open orbit invisible in F is one
pair, so one number (the degree) fixes it.
- 3-uniform hypergraphs: the triples {x, y, c}, c not in {x,y}, are each a one-element open
  triple-orbit (the image of {x, a, p^-1 c} is {y, x, c}, which already contains x). So F and
  the card map leave n - 2 free bits, a subset of V - {x,y}, and the degree gives one linear
  condition on them. Claim 2 is false for 3-graphs.
- Tournaments: the arc between x and y is one free bit, and the score of x is not a function
  of the deck (digest, Stockmeyer consequence 2). Claim 2 fails at "eps = d - deg_F(a)".

### Claim 3 (reversal, and what it does not reach)

The reflection R : c_i -> c_{l+1-i} maps each difference orbit O_d' onto itself. Hence R is an
automorphism of G[cycle] exchanging x and y. p itself is an automorphism of G iff D = l - D and
p^l C' = C'.

*Proof.* R{c_i, c_{i+d'}} = {c_{l+1-i-d'}, c_{l+1-i}}, again of difference d'. This step uses
that a pair is unordered. For the second statement, p is an automorphism iff N is r-invariant
(x ~ b iff y ~ pb iff x ~ rb), and r is c_i -> c_{l-i} on the cycle and p^l on V'. QED.

**Escapes.** For arcs the open orbits are indexed by signed differences and R exchanges d' with
-d'. For triples on the cycle the open orbits are indexed by the shape (j-i, k-j) and R
exchanges (d1, d2) with (d2, d1). A 2-set on a line has no chirality; an ordered pair and a
3-set do. This is the exact step where both known counterexample families leave the reversal
lemma.

**Degeneration.** If x and y are similar through p, the open pair-orbits are the cut-open
<p>-orbits and carry no information beyond "p is an automorphism". So a theorem phrased only
in open pair-orbits and covering every non-twin repeated card would contain reconstruction for
every graph that has an automorphism moving a vertex to a non-twin. I know no such theorem
(**UNVERIFIED** that none exists).

### Claim 4 (the extension problem, exactly)

Let F be a graph, N' a subset of V(F), and F + N' the graph with a new vertex x' joined to N'.

(i) F + N' has a vertex y' != x' with (F + N') - y' isomorphic to F iff there are a', y' in
V(F) and an isomorphism pi' : F - a' -> F - y' with N' - y' = pi'(N_F(a')). (a' = y' is
allowed; then pi' is an automorphism of F - y'. pi' = identity gives x' a twin of y'.)

(ii) For G = F + N with x the new vertex: F + N' is isomorphic to G iff N' lies in
Aut(F) * N_z for some z with G - z isomorphic to F, where N_z = t_z(N_G(z)) for any fixed
isomorphism t_z : G - z -> F. For z = y and t_y = p^-1 this is the inverse triple
(y, a, pi^-1): N_y = pi^-1(N_F(y)) + eps*{a}.

*Proof.* (i) Given a card map q : (F + N') - x' -> (F + N') - y', put a' = q^-1(x') and
pi' = q on F - a'; the proof of Claim 2 gives N' - y' = pi'(N_F(a')). Conversely, given pi',
the map pi' extended by a' -> x' is an isomorphism F -> (F + N') - y', because a' ~ u iff
pi'(u) is in N'. The bit [x' ~ y'] plays no role in (i). (ii) If psi : F + N' -> G is an isomorphism, put z = psi(x'); then
t_z psi|F is an automorphism of F carrying N' to N_z. Conversely t_z^-1 extended by x' -> z
is an isomorphism F + N_z -> G. QED.

So with A(F) the set of triples (a', y', pi') of (i): **the hypomorphs of G containing the
card F are among the graphs F + (pi'(N_F(a')) + eps'{y'}), (a',y',pi') in A(F),
eps' = d - deg_F(a')**, and when F has multiplicity 2 in the deck, such a graph is isomorphic
to G iff its N' is Aut(F)-equivalent to the set of (a, y, pi) or of (y, a, pi^-1). This is the
general form of the brief's double-coset case (S a S or S a^-1 S).

### Claim 5 (the deck in extension form)

With G = F + N and H = F + N' on the same V, x the new vertex in both: G and H have the same
deck iff the multisets of isomorphism types of (F - v) + (N - v) and of (F - v) + (N' - v),
v in V(F), are equal. If they are equal then:
- |N| = |N'|;
- N and N' contain the same number of vertices of each F-degree;
- e(F[N]) = e(F[N']).

*Proof.* The cards at x coincide. The first consequence is the edge count. For the second,
the degree multisets of G and H agree, so with n_k = |N cap {deg_F = k}| the numbers
n_{k-1} - n_k agree for all k, and induction from k = 0 gives n_k = n'_k. The third is the
number of triangles through x, which is s(K3, G) - s(K3, F). QED.

### Claim 6 (how H sits against the pair-orbits of p)

Let Delta = N symmetric-difference N'. For b != y, the open pair-orbit of p ending at {x, b}
is monochromatic in H iff b is not in Delta. (Corrected after the referee report: the orbit
ending at {x, y} is the single pair {x, y} and is monochromatic whatever H does. Witness:
G the path a-x-y-b, N' = {a, b}.) So H is G with the end pair of the open orbits in
Delta recoloured, and by Claim 5 Delta has equally many elements of N and of N' - N **inside
every F-degree class**. p is a card map of H iff Delta is empty.

*Proof.* G and H agree off x, each open orbit has exactly one pair at x (Claim 1), and for
b != y the orbit ending at {x, b} has a further pair, which lies in F (Claim 2). The
balance is Claim 5. If p is a card map H - x -> H - y then Claim 2 for H gives N' - y = N - y,
and the degree gives N' = N. QED.

Comparison with Stockmeyer (digest, consequence 1): there Delta is a single orbit end (the
antipodal arc). For graphs a single recoloured end changes the edge count, so if N' != N then
|Delta| >= 2 and Delta is balanced. That is all the pair-orbits of p say about H: p orders the potential
neighbours of x into orbit ends, but H is a colouring of the pair-orbits of its own map q, and
p and q are related only through F (both restrict to elements of A(F)) and through Claim 5.

### Claim 7 (side lemma: pair-difference profile; non-twin transfer, weak form)

For a pair {t,t'} let D(t,t') = (N(t) symmetric-difference N(t')) - {t,t'}, and let
tw_k^adj(G), tw_k^non(G) be the numbers of adjacent and of non-adjacent pairs with |D| = k.
Twins (true or false) are the pairs with k = 0.

**Statement.** If n >= 8 and G, H have the same deck, then tw_k^adj and tw_k^non agree on G
and H for every k. The same holds with D replaced by the common neighbourhood, or by any set
of the form {w : phi(t~w, t'~w)} with phi symmetric.

*Proof.* For w outside the pair, D_{G-w}(t,t') = D_G(t,t') - {w}. So a pair with |D| = j
is counted with |D| = j in n-2-j cards and with |D| = j-1 in j cards:

    S_j := sum_w tw_j(G - w) = (n-2-j) tw_j(G) + (j+1) tw_{j+1}(G),   0 <= j <= n-3,

separately for adjacent and non-adjacent pairs. S_j is a function of the deck. The system is
bidiagonal with non-zero coefficients in the n-1 unknowns tw_0..tw_{n-2}, so its kernel is
spanned by ((-1)^k C(n-2,k))_k. If the profiles of G and H differ by c times that vector
with c != 0, then one of the two graphs has tw_k >= C(n-2,k) for all even k, hence at least
2^{n-3} pairs. But there are at most C(n,2) pairs, and 2^{n-3} > C(n,2) for n >= 8. QED.

Sanity: the recurrence was checked numerically on one hand-built graph (C4 with pendants at
two adjacent vertices, n = 6), all j, both adjacency classes. Symmetric adjacency is **not**
used: the same proof works for tournaments (phi a function of the two arcs). It
is a counting statement and concludes nothing about isomorphism, so it does not conflict with
the sanity test. Novelty **UNVERIFIED**; see Aravind-Monikandan above.

**Corollary (non-twin transfer, weak form).** Let n >= 8. Call {u,v} removal-similar if
G - u is isomorphic to G - v. The number of removal-similar pairs is sum_T C(m_T, 2) over card
types T, a deck invariant; every twin pair is removal-similar; tw_0 is a deck invariant. So
the number of removal-similar **non-twin** pairs is a deck invariant. In particular:
- if G has a repeated non-twin card, so has every hypomorph H (for some card type);
- if G has no twins at all, neither has H, and then every repeated card type of G is repeated
  in H at a non-twin pair, i.e. H's triple (a', y', pi') in Claim 4 is not a twin extension.

This is the triage's rank-3 obligation `repeated_card_nontwin_transfer` in a weaker form: it
does not give the same card type when G has twins elsewhere.

## 3. Outcome

**Stopping point.** No theorem of the form "the deck forces F + N' isomorphic to F + N" was
obtained, for all repeated non-twin cards or for any single-open-orbit class. What is on paper:

1. Claims 1-3: the complete list of pair-orbits, rigidity of G from (F, card map, degree), and
   the reversal, with the exact steps that fail for tournaments and 3-graphs.
2. Claims 4-6: the extension problem is exactly a question about A(F), the one-point partial
   automorphisms of F. A counterexample needs:
   - a graph F and two triples (a,y,pi), (a',y',pi') in A(F) such that N' is not
     Aut(F)-equivalent to the set of any triple arising from a vertex z of G with G - z
     isomorphic to F (for multiplicity 2: neither (a,y,pi) nor its inverse);
   - Delta balanced in every F-degree class, |Delta| >= 2, e(F[N]) = e(F[N']);
   - the multiset equality of Claim 5 for the n - 1 remaining cards;
   - for n >= 8, equal pair-difference profiles (Claim 7).
3. **Why the method cannot exclude this.** Everything derived from p (pair-orbits, rigidity,
   reversal, degree) is a statement about the single triple (a,y,pi). The brief's screen is the
   hand-built witness: F = C4 plus one pendant vertex, J = C4, and the rotations by 1 and by 2
   give two triples in A(F) whose extensions are non-isomorphic, both with the reversal
   symmetry, the same degree data and the same repeated card. They are separated only by the
   cards at vertices of the C4, i.e. by Claim 5. On those cards p induces only two-point
   partial maps (G - v - x -> G - pv - y). This is an explanation, not a proof of
   impossibility: no way was found to use such a map on an unlabelled card.

**Missing statement.** For F and (a,y,pi), (a',y',pi') in A(F) with eps, eps' fixed by a
common d: if the multisets {[(F - v) + (N - v)] : v in V(F)} and {[(F - v) + (N' - v)]} agree,
then N' is in Aut(F) * N_z for some z with (F + N) - z isomorphic to F. By Claim 4(ii) this is
equivalent to the repeated-card case of the conjecture; no smaller lemma was isolated.

**Kocay's 3-graphs, exactly.** (a) Claim 2 fails: n - 2 one-element open orbits {x,y,c},
against one degree condition. (b) Claim 3 fails: shapes (d1,d2) and (d2,d1) are different
orbits. (c) In the pair as read in `card_maps_beyond_counts.md` 2.2, X and Y share the apex
card, and the apex links differ by re-matching four residue classes, which keeps every vertex
degree of the link. The link of a vertex is a graph there and a set here; for a set the
strongest first-order condition is the balance of Claim 6. Whether Kocay's pairs have a
repeated card is still **UNVERIFIED**, so (a) and (b) are statements about the method, not
about that family.

## 4. Continuation

The one new mechanism is Claim 7's positivity argument: any statistic of a small vertex set S
that restricts to cards (the traces N(w) cap S of the outside vertices) has a deck-determined
distribution once the kernel vectors are larger than the population. The next step is the
joint version for pairs (four trace letters; the kernel is the polynomials in differences, and
a lower bound on their l1-norm is needed, 2^N fails already for three letters) and then for
S = {x,y} union a few orbit ends, to ask whether the profile of the removal-similar pair
itself transfers to H with the same card type. Separately, Lauri 1993's reported dichotomy
(digest A7) matches the descent F - a isomorphic to F - y of Claim 2 and should be read.

---

# Second sitting (after the referee report)

Status unchanged: paper sketch, nothing checked, nothing compiled. Claim 6 above is corrected
in place (b != y). This sitting adds the source record for Claim 7, Lemma T, Proposition 8,
the reading of the frozen leaf for twins, and the answer to "does the new invariant tie H's
triple to G's".

## 5. What was read in this sitting

- **Kostochka and West**, *On reconstruction of graphs from the multiset of subgraphs obtained
  by deleting l vertices*, arXiv:2004.05527v1. **Part**: section 2, pp. 5-6 (pdftotext of the
  arXiv PDF).
  - Lemma 2.3 (attributed to Manvel, *Some basic observations on Kelly's conjecture for
    graphs*, Discrete Math. 8 (1974)): the sum over the k-deck of the number of degree-j
    vertices is sum_i a_i C(i,j) C(n-1-i, k-1-j), a_i = number of degree-i vertices of G.
    Cor 2.4: the degree list follows by back-substitution once the top values are known.
  - Example 2.5 (Manvel): forests of stars G, H with Delta(G) = k, Delta(H) = k-1 and the
    same k-deck, on (k+2) 2^{k-2} vertices. This is the alternating-binomial kernel vector
    realised by graphs; it needs exponentially many vertices.
  - Theorem 2.9 (Taylor, Discrete Math. 79 (1990) 207-213): for n >= g(l) (about e*l) the
    degree list is l-reconstructible. The survey says it comes from "more thorough use of
    Lemma 2.3"; Taylor's proof was not read.
  - The survey has no statement on pairs, codegrees or twins (text search).
- **Aravind and Monikandan**, arXiv:2601.00620v1. **Part, through a machine summary of the
  HTML** (I did not read the HTML line by line).
  - Their Theorem 1 quotes Gupta, Mangal and Paliwal (Discrete Math. 272 (2003) 291-296, per
    the referee; **secondary**): pv(G,i) and pav(G,i), the numbers of non-adjacent and
    adjacent pairs with exactly i paths of length two between them, are reconstructible for
    all i in [0, n-2]. No hypothesis is stated in the theorem.
  - dv(G,k1,k2,k3), dav(G,k1,k2,k3): non-adjacent, adjacent pairs with k1 common neighbours
    and k2, k3 exclusive neighbours. Theorem 13 is the four-term recurrence
    sum_i dv(G - v_i, k1,k2,k3) = (n-2-k1-k2-k3) dv(G,k) + (k1+1) dv(G,k1+1,..) +
    (k2+1) dv(G,..,k2+1,..) + (k3+1) dv(G,..,k3+1). Theorem 15 solves it downward for
    connected G with domination number >= 3; the top level vanishes exactly because no pair
    dominates. Cor 14 (k2 = k3) merges two terms without justification.
  - Twins and |N(u) symmetric-difference N(v)| are not mentioned.
- The frozen leaf's Lean statement (`python3 tools/desk.py status <leaf>`), read by hand.

**Novelty of Claim 7, settled as far as the opened sources go.**
- The recurrence is the |D| = k2 + k3 marginal of Aravind-Monikandan Thm 13.
- The back-substitution and the "kernel needs exponentially many objects" fact are Manvel's
  (Lemma 2.3 and Example 2.5 of the survey), for vertices and degrees.
- The codegree variant is known (GMP 2003, secondary).
- What I did not find stated: the pair-difference (twin) marginal for every graph with n >= 8,
  with positivity replacing the hypothesis gamma >= 3. It is a small variation of known
  arguments. Novelty stays **UNVERIFIED**: GMP, Manvel and Taylor primaries were not opened.

## 6. Claims of this sitting

### Lemma T (twin-free transfer)

**Statement.** Let n >= 8 and let G, H be graphs on n vertices with the same deck. Suppose G
has no twin pair (no u != v with N(u) - v = N(v) - u), and G - x is isomorphic to G - y for
some x != y. Then H has no twin pair, and there are x' != y' in H with H - x' and H - y' both
isomorphic to G - x and with x', y' not twins.

*Proof.* By Claim 7 the profile difference is c * ((-1)^k C(n-2,k)) in each adjacency class,
and c = 0 for n >= 8. At k = 0 this gives tw_0^adj(H) = tw_0^adj(G) = 0 and the same for
non-adjacent pairs, so H has no twin pair. The type F = G - x has multiplicity at least 2 in
the common deck, so H has two vertices x' != y' with cards isomorphic to F. They are not
twins because H has none. QED.

Lean shape (not compiled; `card`, `Hypomorphic` as in `Recon.Basic`):

    forall n, 8 <= n -> forall G K : SimpleGraph (Fin n), Recon.Hypomorphic G K ->
      (forall u v, u != v -> exists w, w != u /\ w != v /\ not (G.Adj u w <-> G.Adj v w)) ->
      forall x y, x != y -> Nonempty (Recon.card G x ≃g Recon.card G y) ->
      exists x' y', x' != y' /\ Nonempty (Recon.card K x' ≃g Recon.card G x) /\
        Nonempty (Recon.card K y' ≃g Recon.card G x) /\
        exists w, w != x' /\ w != y' /\ not (K.Adj x' w <-> K.Adj y' w)

The whole content is "tw_0 = 0 is a deck property for n >= 8". Symmetric adjacency is not
used. The proof needs the full chain k = 0..n-2 of Claim 7, not only k = 0.

### Proposition 8 (joint profile, conditional) and same-type transfer

For a pair {t,t'} put k = |D|, c = number of common neighbours, r = number of common
non-neighbours outside the pair, k + c + r = N := n - 2. For one adjacency class let
T_G = sum over pairs of a^k b^c o^r. Then sum_w T_{G-w} = (d/da + d/db + d/do) T_G, so
P = T_H - T_G is a homogeneous integer polynomial of degree N killed by d/da + d/db + d/do.

**Lemma 8a.** If P != 0 is such a polynomial, then ||P||_1 >= 2^{N - deg_a P}, and the same
for b and o.
*Proof.* Write P = sum_k a^k P_k(b,o) and let k* = deg_a P. The coefficient of a^{k*} in the
derivative is (d/db + d/do) P_{k*} = 0, so P_{k*} is a non-zero integer multiple of
(b - o)^{N-k*} (the two-letter kernel of Claim 7), of l1-norm at least 2^{N-k*}. QED.

**Proposition 8.** Let n >= 8, G and H with the same deck, L = log2(n(n-1)). If the joint
profiles (adjacency, k, c) of G and H differ, then G has, in one adjacency class, a pair with
|D| >= n-2-L, a pair with at least n-2-L common neighbours, and a pair with at least n-2-L
common non-neighbours. In particular, if Delta(G) < n-2-L or delta(G) > L+1, then the joint
profile is a deck invariant, and so is the number of twin pairs of each degree.
*Proof.* ||P||_1 <= 2 * (number of pairs) <= n(n-1), so Lemma 8a gives deg_a P, deg_b P,
deg_o P >= N - L. A monomial of P with a-degree k comes from a pair of G or of H with
|D| = k; the three two-letter marginals agree by Claim 7, so the maxima are attained in G.
A pair with c common neighbours has degree at least c; a pair with r common non-neighbours
has degree at most n-2-r+1. A twin pair of degree e and adjacency bit beta is a pair with
k = 0, c = e - beta. QED.

Lemma 8a is far from sharp and I could not prove an unconditional exponential bound. The
referee's witness (X-1)(Y-1)(X-Y), i.e. (a-o)(b-o)(a-b) with norm 6 < 8, shows 2^N is false
for three letters. What the method gives without conditions: P is divisible by
(a-b)(b-o)(a-o) once n >= 8 (each merge of two letters is a two-letter marginal).
**Open:** is min ||P||_1 over non-zero P of degree N at least gamma^N for some gamma > 1?

**Corollary 8b (same card type, conditional).** Let n >= 8, Delta(G) < n-2-L or
delta(G) > L+1, and let F = G - x have multiplicity m >= 2. Suppose F is the only card type
of multiplicity >= 2 with e(F) edges. Then the number of twin pairs with card F is the same in
G and H, hence so is the number of non-twin pairs with card F. If x, y are non-twins with
G - x, G - y isomorphic to F, then H has non-twins x', y' with cards isomorphic to F.
*Proof.* A twin pair of degree d = e(G) - e(F) has two isomorphic cards with e(F) edges, so
its card type is F in G and in H. So tw_F = tw_0 at degree d, which is a deck invariant by
Proposition 8; and C(m,2) is a deck invariant. QED.

**Where the general same-type statement stops.** If G has a twin pair with card type T2 and
a non-twin pair with card type F, e(T2) = e(F), nothing here excludes an H with the roles of
T2 and F exchanged. A pair statistic that records the card type is not inherited by cards
((G - w) - t is a card of G - t, but which card depends on w and not on a finite label of w),
so the recurrence method does not apply to it. Missing statement: for every card type T, the
number of twin pairs {t,t'} with G - t isomorphic to T is a deck invariant.

### The frozen leaf and twins

Read from the leaf's Lean statement, by hand. **Twin-freeness is not forced by any clause I
could identify**; it is undecided whether the class contains graphs with twins. Exactly:
- A twin pair u, v gives e_u - e_v in the integral-H1 lattice (twins have equal degrees and
  equal walk vectors). The last clause (no involutive automorphism antisymmetric on H1) does
  not exclude the transposition (u v): antisymmetry on all of H1 would need H1 inside
  Z(e_u - e_v), and the walk_degenerate clause says H1 has rank at least 2.
- The "no_switch"-type clause (exists u != v with a card isomorphism G-u -> G-v sending v
  to u, a strict count inequality, and Aut(G-{u,v}) preserving G-degrees) is satisfied in its
  first part by every twin pair. So a twin pair u, v of a graph in the class must fail the
  count inequality or have an automorphism of G-{u,v} that changes a G-degree.
- The clause with "every induced copy of G-{u,v} is at {u,v}^c" and the factorisation
  g = (g h) h^-1 says, for twins, that Aut(G-{u,v}) fixes the common trace C. So for a twin
  pair in the class, G-{u,v} has a second induced copy in G or Aut(G-{u,v}) moves C.
- I did not find a twin consequence of the phantom, mate, triple-window or walk clauses, and
  I did not build a graph of the class with twins (that would need all clauses checked).
So Lemma T applies to the leaf only on its twin-free part, and whether that is all of it is
open.

### Does the invariant tie H's triple (a', y', pi') to G's?

**Answer: only through numerical conditions; no structural tie was found.** What is proved:

**Claim 9 (extension form of Claim 7).** For N a subset of V(F), beta in {0,1}, k >= 0 put
- A_{beta,k}(N) = number of t in V(F) with [t in N] = beta and |(N sym-diff N_F(t)) - t| = k;
- B_{beta,k}(N) = number of pairs {t,t'} of F with adjacency bit beta, |D_F(t,t')| = k and
  exactly one of t, t' in N.
If F + N and F + N' have the same deck and n >= 8, then for all beta, k

    A_{beta,k}(N) + B_{beta,k-1}(N) - B_{beta,k}(N)
        = A_{beta,k}(N') + B_{beta,k-1}(N') - B_{beta,k}(N').

*Proof.* In G = F + N: D_G(x,t) = (N sym-diff N_F(t)) - t, with adjacency bit [t in N]; and
for t, t' in F, D_G(t,t') = D_F(t,t') plus x exactly when N contains one of t, t'. So
tw_k^beta(G) = A_{beta,k}(N) + B_{beta,k-1}(N) + (number of F-pairs with bit beta and
|D_F| = k) - B_{beta,k}(N). Apply Claim 7. QED.

Consequences for a twin-free G (k = 0): N' is not N_F(t) or N_F(t) + t for any t (no twin
extension, so H's triple has D_H(x', y') non-empty), and N' contains exactly one vertex of
every twin pair of F, as N does. In the exchange case (a = y, N - y = alpha C with alpha in
Aut(J), J = F - y), for t = alpha s in J: |D_G(x,t)| = |D_F(y,s)| + [eps != 1_C(alpha s)]
with adjacency bit 1_C(s). So the A-part depends on alpha only through how alpha^-1 C meets
the level sets of s -> (1_C(s), |D_F(y,s)|): a "Hamming distance to the trace" analogue of the
degree-class balance of Claim 5.

**Why it does not tie the triples.** Claim 9 is symmetric in all pairs. It does not see which
pair is removal-similar, because removal-similarity of {x,y} survives in a card G - w only
when w is fixed by the card map p (then p is a card map of G - w between x and y). For a twin
pair every w is fixed, which is exactly why twins are countable by Claim 7 and non-twin
removal-similar pairs are not. A statement that would tie the triples, and that I could not
prove or refute: the value |D(x,y)| (or the joint profile) of the removal-similar pairs of
card type F is the same multiset in G and H.

### Theorem 10 (the joint pair profile is pinned by one row; diameter 2)

Added late in the sitting; it supersedes the conditions of Proposition 8 for the leaf class.

For an ordered pair (t,t') with adjacency bit beta put k1 = |N(t) - N[t']|,
k2 = |N(t') - N[t]|, c = number of common neighbours, r = n-2-k1-k2-c, and
T^beta_G = sum over ordered pairs of a1^k1 a2^k2 b^c o^r. Let G, H have the same deck.

(i) P = T^beta_H - T^beta_G satisfies P(a1,a2,b,o) = P(a1-b, a2-b, 0, o-b), and the same with
any other letter in the role of b. So P is determined by its part of b-degree 0.
(ii) Let n >= 8. If every non-adjacent pair of G has a common neighbour, then T^0_H = T^0_G.
If every adjacent pair of G has a common non-neighbour, then T^1_H = T^1_G.
(iii) Let n >= 8. With a1 = a2 = a (letters D, common, neither): P(a,b,o) = P(0, b-a, o-a).
So the joint (|D|, codegree) profile is determined by the deck and the twin row, and if G has
no twin pair in class beta then the joint (|D|, codegree) profile of class beta agrees.

*Proof.* (i) Deleting an outside vertex w lowers exactly one of the four exponents by one,
so sum_w T_{G-w} = (d/da1 + d/da2 + d/db + d/do) T_G, and P is killed by that operator. Then
d/ds P(a1+s, a2+s, b+s, o+s) = 0, so P is translation invariant; put s = -b.
(ii) The number of non-adjacent pairs with c = 0 is a deck invariant for n >= 8 (Claim 7 with
D replaced by the common neighbourhood; also GMP 2003, secondary). It is 0 in G, so 0 in H.
Then T^0_G and T^0_H have no monomial of b-degree 0, so the b-free part of P is 0 and P = 0
by (i). For adjacent pairs use the letter o and the common non-neighbourhood.
(iii) is (i) for three letters, and Lemma T's argument for the row a = 0. QED.

The recurrence in (i) was checked numerically on one hand-built 8-vertex graph. Prior art:
(i) is Aravind-Monikandan Thm 13; they pin by the top level (no dominating pair, gamma >= 3).
Pinning by the b-row or o-row under diameter 2, and by the twin row, I did not find stated
(**UNVERIFIED** novelty, same caveat as Claim 7). Symmetric adjacency is not used.

**Corollary 10a (leaf class).** Under the leaf's hypothesis that G and its complement have
diameter at most 2, and n >= 8: the multiset over ordered pairs (t,t') of
(adjacency, deg t, deg t', codegree) is the same for every H with the same deck. In
particular the number of twin pairs of each degree is a deck invariant, and Corollary 8b holds
in the leaf class without its condition on Delta and delta: if F is the only repeated card
type with e(F) edges and G has non-twins x, y with cards F, then H has non-twins x', y' with
cards isomorphic to F.
*Proof.* A non-adjacent pair at distance 2 has a common neighbour; an adjacent pair is at
distance 2 in the complement and so has a common non-neighbour. deg t = k1 + c + beta. QED.

In extension form (Claim 9 refined, same proof): for G = F + N in the leaf class the multiset
of (1_N(t), deg_F(t), |N cap N_F(t)|) over t in V(F), corrected by the F-pairs whose degrees
and codegree change with N, is the same for N'. This is again a sum over all pairs.

## 7. Outcome of the second sitting

- Proved on paper: Lemma T (n >= 8, twin-free G); Lemma 8a, Proposition 8 and Corollary 8b
  (joint profile and same-type transfer under a degree bound and an edge-count separation of
  repeated card types); Claim 9; Theorem 10 and Corollary 10a (in the leaf class the full
  pair profile by adjacency, both degrees and codegree is a deck invariant for n >= 8, and
  Corollary 8b needs only the edge-count separation).
- Not obtained: same-type transfer in general; an exponential lower bound for the three-letter
  kernel; twin-freeness of the leaf; any structural relation between (a,y,pi) and (a',y',pi').
- The stopping point of section 3 stands. The new invariants are additional necessary
  conditions of the same kind as the degree balance (sums over all vertices or pairs).

## 8. Continuation

The one place where card maps and pair counts meet is the fixed-point set of p: for w fixed by
p, the card G - w keeps the removal-similar pair. A statistic of a removal-similar pair that
counts only p-fixed outside vertices (twins being the extreme case Fix(p) = everything) is the
natural next object; the first test is whether "number of removal-similar pairs whose card map
fixes all but j vertices" obeys a recurrence for small j (j = 0 is Claim 7). Independently,
the three-letter l1 bound is a clean self-contained question whose positive answer would make
the full Aravind-Monikandan profile unconditional for large n.
