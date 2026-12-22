# r36 line "odd_order": the chirality statement CS when Aut(K) has odd order

Status: **sketch**. Nothing here is checked, nothing was formalised, no part of the frozen leaf
is closed. "Paper proof" means an argument written out in this file and reviewed by nobody.
Three explicit hand-built structures were computed as controls (`check_controls.py` in this
directory: a 4-vertex and an 8-vertex tournament, one 19-vertex graph). No enumeration of
graphs or tournaments, no sampling.

## 1. What I read

Repository files, in full: `CLAUDE.md` §1–3, `docs/lean-first.md`, `r36_chirality/brief.md`,
`r35_research/double_coset/notebook.md` (all of it, sections 6–9 closely), `referee.md`,
`referee_2.md`, `notes/literature/r35_repeated_card_sources.md`.

No new primary source was opened in this line. Literature facts used, with reading level:
- **Kelly's lemma** and **Kocay's lemma** (products of subgraph counts), in their coloured
  form. Both are re-argued below (Claims 1 and 4), so nothing is imported.
- **Kocay 1984b, Thm 3.1** (one open orbit of a card map). Read in full in round 35; here it
  is used only through r35 Claim 12(b), which carries its own proof.
- **Stockmeyer's tournament A_n** ("i → j iff the odd part of j − i is ≡ 1 mod 4"; J. Graph
  Theory 1 (1977) 19–25). The definition is quoted from memory: **UNVERIFIED as a citation.**
  Only the 4-vertex tournament with the arcs listed in Claim 7 (checked by hand and by the
  script) and the 8-vertex tournament defined by this rule in the script are used, so nothing
  depends on the citation.
- One standard web search (2026-12-22) for a parity statement of the kind of Theorem 2 found
  none; it returned only the known orders of Stockmeyer's families (2^n + 1, 2^n + 2 in the
  1977 paper; 2^n and 2^m + 2^n in Census II, per McKay arXiv:2102.01942 and the abstract of
  arXiv:2110.06158; search-snippet level). Whether Theorems 2, 10, 11 are in the literature:
  **UNVERIFIED.**
- **UNVERIFIED, not used:** Weinstein 1975 (coloured reconstruction); whether Kocay's 3-graph
  pairs can be presented as CS data.

## 2. Definitions

X = (K; A, C) is a bicoloured graph on V, n = |V|, Γ = Aut(K), D = A Δ C. X̄ = (K; C, A).
For U ⊆ V, X[U] = (K[U]; A ∩ U, C ∩ U). A bicoloured graph Q is **achiral** if Q ≅ Q̄ (an
automorphism of the underlying graph exchanges the two classes; the identity counts when the
classes are equal) and **chiral** otherwise. X is **Kelly-achiral** if X and X̄ have the same
ordered-coloured deck. s(Q, X) is the number of U with X[U] ≅ Q; s(R, K) the number of U with
K[U] ≅ R. The same words are used for coloured tournaments.

Fact O: if σ is an automorphism of a structure exchanging two *distinct* sets, σ has even
order (an odd power of σ still exchanges them, and σ^{ord σ} = 1 does not).

## 3. Claims

### Claim 1 (parity lemma; no hypothesis on Γ, on connectivity, or on A ∈ Γ·C)

Let X be Kelly-achiral. Then for every graph R on fewer than n vertices,

  #{U ⊆ V : K[U] ≅ R and X[U] chiral} is even.

*Paper proof.* Kelly's double count holds for bicoloured graphs: for |Q| < n,
(n − |Q|)·s(Q, X) = Σ_z s(Q, X − z), so s(Q, ·) is a function of the deck. Also
s(Q, X̄) = s(Q̄, X). Hence s(Q, X) = s(Q̄, X) for all |Q| < n. The sets U with K[U] ≅ R and
X[U] chiral are partitioned by the coloured type of X[U]; the chiral types come in pairs
{Q, Q̄}, Q ≇ Q̄, with equal counts. ∎

**Corollary 1a.** If moreover |Aut(R)| is odd, then s(R, K) ≡ s(R, K − D) (mod 2).
*Proof.* If U meets D then A ∩ U ≠ C ∩ U, and by Fact O no automorphism of K[U] exchanges
them, so X[U] is chiral. If U misses D, X[U] is achiral. So the even number of Claim 1 is
s(R, K) − s(R, K − D). ∎

**Corollary 1b (cards).** Let A ≠ C and |A| = |C| (so |D| ≥ 2). Every card type F of K with
|Aut(F)| odd has even multiplicity in the deck of K. In general, for every card type F the
number of v with K − v ≅ F and X − v achiral has the parity of the multiplicity of F; summing,
#{v : X − v achiral} ≡ n (mod 2).
*Proof.* R = F has n − 1 > n − |D| vertices, so s(F, K − D) = 0. ∎

**Corollary 1c (odd order).** Let |Γ| be odd, A ≠ C, |A| = |C|, X Kelly-achiral. Then every
vertex z satisfies one of: (α) Aut(K − z) has even order; (β) z has a pseudo-similar mate, and
the set {v : K − v ≅ K − z} is a union of an even number of Γ-orbits. If that set is a union
of an odd number of Γ-orbits (for instance z has no mate), an odd number of the coloured cards
at its vertices have an automorphism exchanging their two colour classes.
*Proof.* Γ-orbits have odd size, so an odd number of orbits gives odd multiplicity. ∎

Remark. Claim 1 is elementary: its finest form says that for a chiral type Q the number
s(Q, X) + s(Q̄, X) is even, which is immediate from s(Q, X) = s(Q̄, X). The content of the
corollaries is the supply of types that are chiral for a reason independent of A and C (an odd
automorphism group), so that a count of *uncoloured* subgraphs is forced to be even.

**Theorem 1d (exactly stated subcase of odd-order CS; paper argument).** Let K be any graph
and A ≠ C with |A| = |C| (for instance A ∈ Γ·C). If K has a card type F with |Aut(F)| odd and
odd multiplicity, then (K; A, C) and (K; C, A) have different ordered-coloured decks. When |Γ|
is odd this holds as soon as some vertex z has no pseudo-similar mate and Aut(K − z) has odd
order; in particular when K is card-rigid at one vertex (then Aut(K − z) = Γ_z and
removal-similar implies similar), which contains regular K. Unlike card-rigidity, the
hypothesis allows K − z to have new automorphisms and non-extending card maps, as long as
there is no new involution. The same conclusion holds, by Corollary 1a and Claim 4, if some
graph R on fewer than n vertices with |Aut(R)| odd has s(R, K) + s(R, K − D) odd (for
instance a proper induced subgraph with odd group that occurs an odd number of times in K and
whose every copy meets A Δ C), or if some disconnected graph on n vertices with odd group
occurs an odd number of times as a spanning subgraph of K.

Symmetric adjacency: **not used anywhere in Claim 1.** It holds verbatim for coloured
tournaments, digraphs and k-uniform hypergraphs.

### Theorem 2 (tournaments; the sanity test, with a different outcome than the brief assumed)

Let (T; A, C) be a Kelly-achiral coloured tournament on n ≥ 1 vertices with A ≠ C. Then
A Δ C = V(T) (the classes are complementary) and n is a power of 2. Moreover every tournament
R with 1 ≤ |R| < n occurs an even number of times as a subtournament of T.

*Paper proof.* An automorphism of a tournament has odd order (an involution would reverse the
arc between two exchanged vertices). So Corollary 1a applies to every R, and summing over the
types with k vertices: C(n, k) ≡ C(n − d, k) (mod 2) for 0 ≤ k < n, d = |D| ≥ 1. As polynomials
over F_2: (1 + x)^n + x^n = (1 + x)^{n−d}, i.e. (1 + x)^{n−d}·((1 + x)^d + 1) = x^n. By unique
factorisation in F_2[x], the power of 1 + x on the left must be trivial: d = n. Then
(1 + x)^n = 1 + x^n over F_2, which holds iff n is a power of 2. With D = V, K − D is empty and
Corollary 1a gives s(R, T) even. ∎

**Corollary 2a (tournament analogue of CS, with the orbit hypothesis; paper argument).** If T is a
tournament, A ∈ Aut(T)·C and A ≠ C, then (T; A, C) and (T; C, A) have different decks.
*Proof.* Otherwise A = V − C by Theorem 2. If gC = A then gA = V − gC = C, so g exchanges two
distinct sets and has even order (Fact O). ∎

**Consequences for the sanity test.**
- The premise "if the argument works for tournaments it is wrong" does not apply to CS as
  stated: the tournament analogue of CS is a consequence of the same parity lemma. What fails
  for tournaments is CS **without** A ∈ Aut(T)·C (Claim 7), and Theorem 2 predicts exactly the
  parameters of that failure: 2^k vertices, complementary classes. Stockmeyer's A_n with the
  classes Even/Odd has these parameters.
- The task text says Stockmeyer's tournaments are vertex-transitive in many cases. I could not
  confirm this and the smallest case contradicts it: B_2, C_2 (Claim 7) have score sequence
  (3,2,2,2,1). A vertex-transitive tournament is regular, hence card-rigid (in T − z the
  in-neighbours of z are the vertices of score (n − 3)/2), and for it the analogue of CS is
  immediate.
- So the tournament test is discriminating only for an argument that does not use
  A ∈ Aut(K)·C. Claim 1 does not use it and is consistent with Claim 7 because it yields a
  parity constraint, which Stockmeyer's example satisfies (script: type multiplicities 4, 6,
  2+2).

**Why graphs are harder than tournaments here.** The proof of Theorem 2 needs "every induced
substructure has an odd automorphism group". For graphs every 2-subset has an involution.
Symmetric adjacency does not enter a step of the argument; it removes its hypothesis.

### Claim 3 (the case |A| = |C| = 1 is the general case one level up; the symmetric step)

Let K′ be a graph, A′, C′ ⊆ V(K′), ε ∈ {0,1}, and K = K′ + a + c with N(a) − c = A′,
N(c) − a = C′, a ~ c iff ε = 1. Then:
(i) (K; {a}, {c}) is Kelly-achiral iff A′ ∈ Aut(K′)·C′ **and** (K′; A′, C′) is Kelly-achiral;
(ii) (K; {a}, {c}) is achiral iff (K′; A′, C′) is achiral.

*Paper proof.* Cards are matched within equal class sizes. The card (K − a; ∅, {c}) can only
match (K − c; ∅, {a}) of the reversed structure: an isomorphism K − a → K − c with c ↦ a, i.e.
α ∈ Aut(K′) with αC′ = A′ (r35 Claim 1a). The card at c gives the inverse condition. For
z ∈ V(K′), an isomorphism K − z → K − w exchanging a and c restricts to K′ − z → K′ − w
exchanging the traces; conversely such a map extends by a ↔ c **because the pair ac is
unordered** (ε is preserved). (ii) is the same with z omitted. ∎

So CS for (K′; A′, C′) is equivalent to: "in K′ + a + c, if the deck of the pointed pair (a, c)
equals that of (c, a), some automorphism exchanges a and c", with **no orbit hypothesis on
a, c**: the hypothesis A′ ∈ Aut(K′)·C′ of CS is exactly the pair of cards at a and c. The
subcase |A| = |C| = 1 *with* a ∈ Aut(K)·c is a proper subfamily (Claim 5), not a simpler
problem.

*Tournaments.* The step fails at the arc ac, and the two sides come apart: the one-vertex
tournament statement is trivially true for n ≥ 3 (the arc between the two coloured vertices is
a chiral 2-vertex coloured subtournament), while the general statement without the orbit
hypothesis is false (Claim 7).

### Claim 4 (parity for spanning disconnected subgraphs; a condition on K alone)

Let X be Kelly-achiral with A ≠ C. For every **disconnected** graph F on n vertices, the number
of spanning subgraphs F′ of K with F′ ≅ F and (F′; A, C) chiral is even. In particular, if
|Aut(F)| is odd, the number of spanning subgraphs of K isomorphic to F is even. Example:
F = F_1 ⊔ K_1 with F_1 on n − 1 vertices, no isolated vertex and |Aut(F_1)| odd; then the
number of (not necessarily induced) copies of F_1 in K is even.

*Paper proof.* Write a coloured disconnected Y on n vertices as Y_1 ⊔ Y_2, both parts on fewer
than n vertices. Kocay's product identity for coloured subgraph counts reads
sub(Y_1, X)·sub(Y_2, X) = Σ_Z c(Y_1, Y_2; Z)·sub(Z, X), where c counts the pairs of subgraphs of
Z of types Y_1, Y_2 whose union is Z. Terms with |Z| < n and the left side are deck functions
(Kelly for subgraph counts); the only Z on n vertices is Y, with c ≥ 1. So sub(Y, X) is a deck
function, sub(Y, X) = sub(Y, X̄) = sub(Ȳ, X), and the pairing of Claim 1 applies. If |Aut(F)| is
odd every copy is chiral by Fact O, since a spanning copy meets D. ∎

### Claim 5 (one-vertex case with the orbit hypothesis: a pseudo-similar pair in a rooted graph)

Let g ∈ Γ, c_i = g^i c, a = c_1 ≠ c_0 = c. The two cards of (K; {a}, {c}) at a and c match
those of the reversed structure iff c_1 and c_{−1} are removal-similar in the rooted graph
(K, c_0). The pair (a, c) is exchangeable iff c_1 and c_{−1} are similar in (K, c_0). So in a
failure of CS with |A| = |C| = 1, (c_1, c_{−1}) is a **pseudo-similar pair of the rooted graph
(K, c_0)**, and Kocay's open-orbit structure (r35 Claim 12b) applies to the card map
p = ψ⁻¹g : K − c_{−1} → K − c_1, which fixes c_0.

*Paper proof.* The cards match iff there is ψ : K − a → K − c with ψ(c) = a (Claim 3). Given
ψ, p = ψ⁻¹g maps K − c_{−1} → K − c_0 → K − c_1 and c_0 ↦ c_1 ↦ c_0. Conversely from such p put
ψ = g p⁻¹. If h ∈ Γ fixes c_0 and maps c_{−1} to c_1, then hg⁻¹ maps (c_1, c_0) to (c_0, c_1);
conversely if e exchanges c_0 and c_1 then eg fixes c_0 and maps c_{−1} to c_1. ∎

### Example 6 (explicit control: |Aut K| = 3, and the cards of the orbit do not decide)

K″ has vertices d_i (i ∈ {0,1,2,3}) and e_{ij} (i ≠ j), with edges d_i e_{ij}, e_{ij} e_{ji}, and
the triangles e_{ij} e_{jk} e_{ki} for (i, j, k, l) an even permutation. 16 vertices, 30 edges.
Aut(K″) ≅ A_4 acting naturally on the d_i (argument: an automorphism permutes the degree-3
vertices d_i by some σ; e_{ij} is the neighbour of d_i with two neighbours attached to d_j, so
e_{ij} ↦ e_{σi σj}; the triangles force σ even). K = K″ + pendant c_i at d_i for i = 0, 1, 2.
19 vertices, connected, Aut(K) = ⟨(d_0 d_1 d_2)⟩ of order 3. Take C = {c_0}, A = {c_1}.
- Orbit hypothesis holds, no exchanging automorphism (odd order).
- The cards at c_0, c_1 match: (0 1 3) ∈ A_4 maps d_0 ↦ d_1 and fixes d_2 (Claim 5: c_1, c_2 are
  pseudo-similar in (K, c_0)). The card at c_2 matches itself: (0 1)(2 3) is an automorphism of
  K − c_2 exchanging c_0 and c_1.
- `check_controls.py` Part B: |Aut K″| = 12 (all even on the d_i), |Aut K| = 3, **3 of 19
  coloured cards match** (exactly the three above). The cards at d_3 (multiplicity 1, group of
  order 3) and at five further orbits (multiplicity 3, trivial group) have odd group and odd
  multiplicity, so Theorem 1d applies to this K without any card-rigidity check.

Reading: with |Aut K| = 3 and a one-vertex pair, every condition coming from the cards of the
⟨g⟩-orbit of c can hold. A proof of odd-order CS has to use cards outside the orbit. In this
family a failure of CS is a graph K″ whose cards realise the transposition (d_0 d_1) fixing d_2
while Aut(K″) realises only even permutations: a pointed-graph reconstruction failure.

### Claim 7 (explicit failure of the analogue without the orbit hypothesis, for tournaments)

T = A_2: vertices 1, 2, 3, 4, arcs 1→2, 1→3, 2→3, 2→4, 3→4, 4→1. A = {2, 4}, C = {1, 3}.
- Cards of (T; A, C), by hand (e = A-vertex, o = C-vertex): delete 1: transitive e > o > e;
  delete 2: 3-cycle on (o, o, e); delete 3: 3-cycle on (o, e, e); delete 4: transitive
  o > e > o. Exchanging the colours and the cards 1 ↔ 4, 2 ↔ 3 gives the same list. So
  (T; A, C) is Kelly-achiral.
- Aut(T) is trivial (scores 2, 2, 1, 1; the arcs 1→2 and 3→4 forbid the two possible swaps).
  So (T; A, C) is chiral, and A ∉ Aut(T)·C.
- n = 4 = 2², A Δ C = V, type multiplicities 4, 6, 2 + 2: all as Theorem 2 requires.
- Adding v_0 with out-neighbourhood A, respectively C, gives two 5-vertex tournaments with
  equal decks; in one the score-1 vertex beats the score-3 vertex (4→1), in the other the
  score-3 vertex beats the score-1 vertex (2→3). So they are not isomorphic.
Script Part A confirms: 4 of 4 coloured cards match, |Aut| = 1, no exchanging automorphism.

Second control (script Part C): the 8-vertex tournament with i → j iff the odd part of j − i is
≡ 1 mod 4, classes Even/Odd. Output: 8 of 8 coloured cards match, |Aut| = 1, no exchanging
automorphism, and for every k = 1..7 every subtournament type on k vertices has even
multiplicity (k = 7: 2, 2, 2, 2; k = 6: 2, 2, 4, 4, 4, 4, 4, 4; k = 3: 20, 36). This is the
prediction of Theorem 2 on a structure where it is not visible by hand.

So for digraphs the statement "Kelly-achiral implies achiral" is false without the orbit
hypothesis. For graphs that statement follows from reconstruction of coloured graphs; a proof
of it for graphs must use symmetric adjacency, or else A ∈ Aut(K)·C.

### Claim 8 (what a failure of odd-order CS must look like)

Let |Γ| be odd, A ∈ Γ·C, A ≠ C, X Kelly-achiral, with card maps φ_z : X − z → X̄ − πz and
τ_z = φ_z ∪ (z ↦ πz). Then:
- N1. τ_z A = C and τ_z C = A for every z (size count of r35 Claim 8; this is the only use of
  the orbit hypothesis in this notebook, apart from Corollary 2a, Claim 5 and the converse in
  Corollary 10a), and no τ_z is
  in Γ. K is card-rigid nowhere.
- N2. For every z there is a set W_z ∋ z (the open orbit of φ_z, or {z} if πz = z) such that
  τ_z restricts to an automorphism of K − W_z exchanging A − W_z and C − W_z (r35 Claim 12b).
- N3. Every vertex has a pseudo-similar mate or a card with an involution (Corollary 1c); every
  odd-group card type has even multiplicity; s(R, K) ≡ s(R, K − D) mod 2 for every R with odd
  group; every disconnected spanning F with odd group occurs an even number of times in K
  (Claim 4).
- N4. A ≠ V − C (otherwise g exchanges A and C).
- N5. If |A| = 1: c_1, c_{−1} are pseudo-similar in (K, c_0) (Claim 5).
- N6. If |Γ| = 3, |A| = |C| = 1 and K has no pseudo-similar vertices: with O = {c_0, c_1, c_2}
  the orbit of c, **every** card K − z has an automorphism exchanging two of the vertices of
  O − z, although Aut(K) only rotates O. (For z ∉ O the three coloured cards along Γz are,
  after applying g^{−i}, (K − z; c_{1−i}, c_{−i}), i = 0, 1, 2, and an odd number of them are
  achiral by Corollary 1b. For z = c_2 the cards at c_0, c_1 are chiral by their class sizes,
  so the card at c_2 is achiral.) So the cyclic orientation of the triple O is an invariant of
  K that no card of K retains. Example 6 has this property at the three cards of O and at no
  other card.

### Claim 9 (connected types suffice)

Let X be a bicoloured graph on n vertices. If s(Q, X) = s(Q̄, X) for every **connected** coloured
Q on fewer than n vertices, then X is Kelly-achiral.

*Paper proof.* sub(Q, X) denotes the number of not necessarily induced coloured subgraphs of
type Q. (1) For connected Q, sub(Q, X) = Σ m(Q, Q⁺)·s(Q⁺, X) over the types Q⁺ on |Q| vertices
containing Q as a spanning subgraph; these are connected and m(Q̄, Q̄⁺) = m(Q, Q⁺). So sub(Q, X)
= sub(Q̄, X). (2) By induction on k < n, the same holds for every Z on k vertices: for
disconnected Z = Z_1 ⊔ Z_2 use Kocay's identity sub(Z_1, X)·sub(Z_2, X) = c·sub(Z, X) +
Σ_{|Y| < k} c(Z_1, Z_2; Y)·sub(Y, X), where all other terms are bar-symmetric by induction.
(3) Induced counts are obtained from the sub-counts on the same number of vertices by
inversion over edge supersets. So s(Q, X) = s(Q̄, X) for all |Q| < n, and for |Q| = n − 1 this
is equality of the decks. ∎

### Theorem 10 (two components: the half-swap is the only alternative, and it needs two failures)

Let K_1, K_2 be connected graphs on disjoint vertex sets, X_i = (K_i; A_i, C_i), n_i = |K_i|,
J = K_1 ⊔ K_2. Let P = (J; {A_1 ⊔ A_2, C_1 ⊔ C_2}) and P′ = (J; {A_1 ⊔ C_2, C_1 ⊔ A_2}) as
*pair-coloured* graphs (isomorphisms may exchange the two classes globally; marked deck as in
r35 Claim 7).
(a) Every pair-coloured graph with the marked deck of P is isomorphic to P or to P′.
(b) P ≅ P′ iff X_1 or X_2 is achiral.
(c) If P and P′ have the same marked deck and P ≇ P′, then X_1 and X_2 are both chiral and
both Kelly-achiral. Conversely, if both X_i are Kelly-achiral, P and P′ have the same marked
deck.

*Paper proof.* (a) Let P* have the marked deck of P. Its underlying graph has the deck of J,
so it is disconnected, and Kelly's component count (downward induction on the size of a
connected pair-coloured type, every component having fewer than |J| vertices) gives the same
multiset of pair-coloured components. So the components of P* are X_1 or X̄_1, and X_2 or X̄_2;
up to the global exchange this is P or P′.
(b) P = {X_1, X_2}, P′ = {X_1, X̄_2} ≅ {X̄_1, X_2}; compare multisets.
(c) Write s_i(R) for the number of U ⊆ V(K_i) with X_i[U] ≅ R and δ_i(R) = s_i(R) − s_i(R̄), so
δ_i(R̄) = −δ_i(R). Let Q, Q′ be connected coloured graphs with |Q| + |Q′| < n_1 + n_2 and let N,
N′ be the numbers of U with P[U], P′[U] of pair-coloured type [Q ⊔ Q′]. Such a U has two
components. If both lie in K_1 the colours agree in P and P′. If both lie in K_2 they are
exchanged, which does not change the pair-coloured type. If U_i ⊆ K_i, the condition in P is
(t_1, t_2) ∈ T := {(Q, Q′), (Q′, Q), (Q̄, Q̄′), (Q̄′, Q̄)} and in P′ it is (t_1, t̄_2) ∈ T, where
t_i is the type of X_i[U_i]. So N − N′ = Σ_{(R,R′) ∈ T} s_1(R)·δ_2(R′). T is closed under barring
both entries; an orbit {(R, R′), (R̄, R̄′)} contributes δ_1(R)·δ_2(R′). Hence equal marked decks
give
  (E1) δ_1(Q)·δ_2(Q) = 0 for connected Q with 2|Q| < n_1 + n_2 (the cases Q′ ≅ Q, Q′ ≅ Q̄);
  (E2) δ_1(Q)·δ_2(Q′) + δ_1(Q′)·δ_2(Q) = 0 otherwise.
Assume both X_i chiral and n_1 ≤ n_2. Then δ_2(X_2) = 1. For connected Q with |Q| < n_1, (E2)
with Q′ = X_2 gives δ_1(Q) + δ_1(X_2)·δ_2(Q) = 0. If δ_1(X_2) = 0 then δ_1(Q) = 0. Otherwise
n_1 = n_2 and X_1 ≅ X_2 (then δ_1(X_2) = 1, δ_2 = δ_1) or X_1 ≅ X̄_2 (then δ_1(X_2) = −1,
δ_2 = −δ_1); both give 2δ_1(Q) = 0. By Claim 9, X_1 is Kelly-achiral. Now δ_1(X_1) = 1 and
δ_1(Q) = 0 for every connected Q ≇ X_1, X̄_1. For connected Q with |Q| < n_2 and Q ≇ X_1, X̄_1,
(E2) with Q′ = X_1 gives δ_2(Q) = 0; for Q ≅ X_1 (possible only if n_1 < n_2), (E1) gives
δ_2(X_1) = 0. By Claim 9, X_2 is Kelly-achiral. Converse: for z ∈ K_1 the card
[X_1 − z, X_2] of P is isomorphic to the card [X_1 − πz, X̄_2] ≅ [X̄_1 − πz, X_2] of P′ by the
card map of X_1; for z ∈ K_2 use the card map of X_2. ∎

**Corollary 10a (degree-gap class, two components; closes the gap noted by the r35 referee).**
Let G have two vertices x, y of degree δ, no other vertex of degree δ − 1, δ, δ + 1, and let
J = G − x − y have exactly two components K_1, K_2, with traces A_i = N(x) ∩ K_i,
C_i = N(y) ∩ K_i. If G is not reconstructible, then both (K_i; A_i, C_i) are chiral and
Kelly-achiral, and the only other graph with the deck of G is the half-swap
G′ = G(A_1 ⊔ C_2, C_1 ⊔ A_2, ε). Conversely, if both are chiral and Kelly-achiral and
A_i ∈ Aut(K_i)·C_i for one i, then G′ has the deck of G and G′ ≇ G.
*Paper proof.* By the degree argument of r35 Claim 7 in the referee's form (r35 Theorem 14,
second part), a graph with the deck of G is J + x + y with some traces, the same ε and the
same marked deck; isomorphism of such graphs is isomorphism of the pair-coloured graphs. Apply
Theorem 10. For the converse the W-cards match by Theorem 10(c), and the two cards with
|E| − δ edges match because (K_i; A_i) ≅ (K_i; C_i) for one i. ∎

**Corollary 10b (a reconstructible class, paper argument).** In the setting of 10a, G is
reconstructible if one of the components K_i has a card type with odd automorphism group and
odd multiplicity among the cards of K_i (Corollary 1b: a chiral Kelly-achiral (K_i; A_i, C_i)
has A_i ≠ C_i and |A_i| = |C_i|). The repeated card G − x ≅ G − y is not used.

No hypothesis of the frozen leaf is used in 10a, 10b; whether the leaf admits such G is not
examined here.

### Theorem 11 (three or more components: the marked deck decides)

Let P = (J; {A, C}) be a pair-coloured graph whose underlying graph J has k ≥ 3 connected
components K_1, …, K_k, X_i = (K_i; A ∩ K_i, C ∩ K_i). Every pair-coloured graph with the marked
deck of P is isomorphic to P. Consequently a graph G with two vertices x, y of degree δ, no
other vertex of degree δ − 1, δ, δ + 1, and G − x − y with at least three components is
reconstructible (degree-gap reduction of r35 Theorem 14, second part). This extends r35
Theorem 14 from J = kK to arbitrary components; the repeated card is not used.

*Paper proof.* As in Theorem 10(a), a pair-coloured graph P* with the marked deck of P has the
same pair-coloured components, so P* is obtained from P by exchanging the two classes on the
components K_i, i ∈ F, for some F ⊆ {1..k} ("flip F"); flip F and flip F^c give isomorphic
results. Put s_i, δ_i as in Theorem 10, σ_i(R) = s_i(R) + s_i(R̄), δ_F = Σ_{i∈F} δ_i. For connected
Q, Q′ with |Q| + |Q′| < |J| count the U with P[U] of type [Q ⊔ Q′]. Pairs of pieces inside one
component are flip-invariant. For pieces in K_i, K_j, i < j, the count is
Σ_{(R,R′)∈T} s_i(R)·s_j(R′) = ¼Σ_T σ_i(R)σ_j(R′) + ¼Σ_T δ_i(R)δ_j(R′) (the mixed terms cancel over the
orbits of T under barring both entries). A flip multiplies δ_i by ε_i = ±1 and fixes σ_i. So
equality of the counts for P and P* reads
  (E2′) δ_F(Q)·δ_{F^c}(Q′) + δ_F(Q′)·δ_{F^c}(Q) = 0,  (E1′) δ_F(Q)·δ_{F^c}(Q) = 0 (case Q′ ≅ Q or Q̄),
which for k = 2, F = {2} are (E1), (E2). Suppose neither δ_F nor δ_{F^c} vanishes on all
connected types. Let m, m′ be the largest sizes of connected Q_0, Q_0′ with δ_F(Q_0) ≠ 0,
δ_{F^c}(Q_0′) ≠ 0, and m ≥ m′ without loss of generality. Q_0 fits in a component K_i, i ∈ F,
and Q_0′ in a component K_j, j ∉ F, so m + m′ ≤ n_i + n_j < |J| **because there is a third
component**. If Q_0′ ≅ Q_0 or Q̄_0, (E1′) is violated at Q_0. Otherwise (E2′) forces
δ_{F^c}(Q_0) ≠ 0, so m = m′ and again (E1′) is violated at Q_0 (2m < |J|). Hence, say, δ_F
vanishes on all connected types. By downward induction on the size, the multiset
{X_i : i ∈ F} is closed under bar: at the largest size n_max occurring in F, δ_F(Q) is the
number of i ∈ F with X_i ≅ Q minus the number with X_i ≅ Q̄; these components then cancel in
δ_F and can be removed. So flip F reproduces P up to isomorphism. ∎

The proof shows where two components differ from three: for k = 2 the pair
(Q_0, Q_0′) = (X_1, X_2) has |Q_0| + |Q_0′| = |J| and no card contains both pieces intact.

**Corollary 11a (complements).** Marked decks and pair-coloured isomorphism commute with
complementation, and the degree gap is complement-invariant. So Theorems 10 and 11 and
Corollaries 10a, 10b hold with "components of G − x − y" replaced by "components of the
complement of G − x − y".

**Corollary 11b (diameter 2; paper argument).** Let G have diameter at most 2, two vertices
x, y of degree δ, and no other vertex of degree δ − 1, δ, δ + 1. If J = G − x − y is
disconnected, then G is reconstructible. The same holds if the complement of G has diameter at
most 2 and the complement of J is disconnected.
*Paper proof.* Let A, C be the traces of x, y on W = V(J); |A| = |C| since deg x = deg y. Two
vertices in different components of J are non-adjacent and have a common neighbour, which is x
or y. Hence every vertex of W lies in A ∪ C, and a vertex of A − C and a vertex of C − A lie in
the same component. As |A − C| = |C − A|, either A = C, or all of (A − C) ∪ (C − A) lies in one
component K_1 and every other component lies in A ∩ C. In both cases every component other
than K_1 has equal classes, so exchanging the classes on any set of components gives a
pair-coloured graph isomorphic to P. By the component count of Theorem 10(a) every
pair-coloured graph with the marked deck of P arises this way, and the degree-gap reduction
(r35 Theorem 14, second part) finishes. ∎

Only the component count is needed for 11b, not the identities (E1′), (E2′). The structural
step is the one in `referee_2.md`. The frozen leaf's Lean statement (read only) contains
`G.Connected ∧ Gᶜ.Connected ∧ ∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`, so both diameter
hypotheses of 11b are leaf hypotheses. The degree gap is **not** a hypothesis of the leaf, so
11b closes nothing of the leaf as stated.

**Consequence for the motivation of CS (a finding that changes the plan).** The brief derives
CS from the half-swap case J = K_1 ⊔ K_2. For a graph of diameter ≤ 2 with deg x = deg y that
case is empty: by the proof of 11b one of the two components lies inside A ∩ C, so
A_2 = C_2 = V(K_2) and the half-swap graph G(A_1 ⊔ C_2, C_1 ⊔ A_2) **is** G. No degree gap is
needed for this observation. So inside the leaf a failure of CS cannot be turned into a
half-swap pair, and CS is not a consumer-facing statement for the leaf. Inside the leaf and
the gap class what remains is J and its complement both connected, which is not a chirality
question. CS keeps its meaning only for graphs of diameter ≥ 3 in the gap class
(Corollary 10a).

Control for the identities (`check_delta.py`): one hand-built two-component structure
(6 + 5 vertices, both components chiral); N − N′ computed by brute force over the vertex
subsets agrees with (E1), (E2) on 60 pairs (Q, Q′), 56 of them with non-zero right side.

### Claim 12 (the parity conditions as one identity over F_2; what the method cannot reach)

For a bicoloured graph X let 𝒥 be the set of pairs (M, σ), M ⊆ V, σ a fixed-point-free
involution of M that is an automorphism of K[M] and preserves A ∩ M and C ∩ M; let ℐ be the
same with σ exchanging A ∩ M and C ∩ M (the empty involution lies in both). Put
w_J(M, σ) = #{v ∉ M : N(v) ∩ M is σ-invariant} and w_I(M, σ) = #{v ∉ M ∪ D : N(v) ∩ M is
σ-invariant}. If X is Kelly-achiral, chiral and |Aut X| is odd, then in F_2[x]

  Σ_{(M,σ) ∈ 𝒥} x^{|M|}(1 + x)^{w_J} + Σ_{(M,σ) ∈ ℐ} x^{|M|}(1 + x)^{w_I} = x^n.

*Paper proof.* The coefficient of x^k on the left counts the pairs (U, τ), |U| = k, τ² = 1,
τ ∈ Aut(X[U]), plus the pairs with τ an exchanging involution of X[U]: split τ into its
support M and its fixed points, which can be any set of vertices whose neighbourhood in M is
σ-invariant (and which avoid D in the exchanging case). Modulo 2 the first number is
#{U : |Aut X[U]| odd} and the second is #{U : X[U] achiral, |Aut X[U]| odd}, because a group,
and a coset closed under inversion, has as many elements of order ≤ 2 as its size modulo 2.
Their sum is #{U : |Aut X[U]| odd, X[U] chiral}, which is even for k < n by Claim 1 applied
type by type, and is 1 for k = n. ∎

For a tournament only M = ∅ occurs and the identity is (1 + x)^n + (1 + x)^{n−d} = x^n, which
is Theorem 2. For a graph the non-empty partial involutions enter, and I found no reason why
the identity should fail when |Aut K| is odd. Setting x = 1: the number of pairs in 𝒥 with
w_J = 0 plus the number of pairs in ℐ with w_I = 0 is odd.

### Hypergraphs

Claim 1 and Claim 4 hold verbatim for coloured k-uniform hypergraphs, and give only parity
constraints there, so they cannot contradict Kocay's pairs. Claim 3 has no direct analogue: for
3-graphs the traces of a and c are link graphs and the triples through both a and c form an
extra set. Whether Kocay's pairs give Kelly-achiral chiral vertex-coloured 3-graphs: UNVERIFIED.

## 4. Outcome

**Paper proofs of exactly stated subcases and of two statements around CS, and a precise
stopping point for the full odd-order case. The full odd-order case, and also |Aut K| = 3, was
not obtained.**

1. **Theorem 2 / Corollary 2a (tournaments).** A Kelly-achiral coloured tournament with A ≠ C
   has complementary classes and 2^k vertices; so the tournament analogue of CS, with the
   orbit hypothesis, follows, and without it the only failures have Stockmeyer's parameters
   (Claim 7, hand-checked on 4 vertices; script on 8 vertices). The tournament test therefore
   does not rule out an argument for CS; it rules out an argument that ignores A ∈ Aut(K)·C.
2. **Theorem 1d (odd order, subcase).** CS holds (the decks differ) whenever K has a card type
   with odd automorphism group and odd multiplicity; for odd |Aut K|: one vertex without
   pseudo-similar mate whose card has no involution. Contains the card-rigid case. Elementary.
3. **Theorems 10 and 11 (the consumer, degree-gap class).** If G − x − y (or its complement)
   has at least three components, G is reconstructible; if G has diameter ≤ 2 and G − x − y is
   disconnected, G is reconstructible (Corollary 11b). If G − x − y has exactly two components,
   the only other candidate is the half-swap, and it is a counterexample iff both components
   are chiral and Kelly-achiral (and one satisfies the orbit hypothesis). This supplies the converse that the r35 referee marked
   as unproven and settles r35 continuation item 2 on paper. Corollary 10b gives a
   reconstructible class from Theorem 1d.
   **Inside the frozen leaf (diameter ≤ 2 for G and its complement) the half-swap case is
   empty**: one component lies in A ∩ C and the half-swap graph is G itself. CS is therefore
   not needed for the leaf through the route of the brief.
4. **Claim 3.** CS is equivalent to its pointed-pair form on K + a + c without orbit
   hypothesis; the step uses that ac is unordered, and the two forms come apart for
   tournaments.
5. **Example 6 / Claim 5.** With |Aut K| = 3 and |A| = |C| = 1 all conditions from the cards
   of the orbit can hold (19 vertices; 3 of 19 cards match). A proof has to use the other
   cards.

**Where symmetric adjacency is used.** Claim 3 (the pair ac) and the degree-gap reduction
behind 10a, 11 (card degrees). Claims 1, 4, 9, 12 and Theorems 2, 10, 11 as statements about
coloured structures do not use it. For the parity method it is the *absence* of symmetric
pairs that makes tournaments tractable.

**Stopping point (missing statement, fully quantified).** For every connected graph K with
|Aut(K)| odd and all A ≠ C in one Aut(K)-orbit of subsets, (K; A, C) and (K; C, A) have
different ordered-coloured decks. After Theorem 1d it remains open only for those K in which
every card type with odd automorphism group has even multiplicity (class N3 of Claim 8: every
vertex has a pseudo-similar mate or a card with an involution). N3 is not exotic: the
asymmetric spider with legs 1, 2, 3 has trivial group and an involution on each of its seven
cards (checked by hand), and I expect that decorations of that kind can be attached to a graph
with |Aut| = 3 (not constructed). A sufficient statement the
parity method would need there: some chiral coloured type Q on fewer than n vertices, or some
disconnected spanning type, occurs together with its mirror an odd number of times in X. That
is stronger than CS; Claim 12 states it as one identity over F_2 and I found no reason for it
to hold or fail for odd |Aut K|.

## 5. Continuation

1. Re-aim the round. For the leaf, in the gap class, the remaining case is J = G − x − y
   connected with connected complement (Corollaries 11a, 11b); it is the marked-deck statement
   of r35 §3 for such J, not CS. CS for connected K is the target only for the gap class
   outside diameter 2, where the two-component consumer needs **both** components to fail
   (Corollary 10a), so a hypothesis on one component suffices (for instance Corollary 10b).
   Have 11b refereed first: it is short and decides whether CS should stay on the agenda.
2. Class N3 with |Aut K| = 3 and |A| = 1: combine Claim 5 (Godsil–Kocay shape of (K, c_0)) with
   Corollary 1c at the vertices of the open orbit and with the bipartition counts given by
   Kocay's identity (for a ∈ U, c ∉ U the pair of rooted types of K[U], K[V − U] is balanced
   against its mirror).
3. Referee Theorem 2 and Theorems 10, 11 first; they are short and the consumer statement
   depends on r35's degree-gap reduction. Check Theorem 2 against Stockmeyer's text and
   Kocay 1985 (J. Graph Theory 9, 473–476) before it is quoted anywhere.
4. Lovász-type expansion at level n (derived only in outline, re-derive before use): for a
   Kelly-achiral X, |Aut X| minus the number of exchanging automorphisms equals an alternating
   sum, over the **connected** spanning subgraphs F of K, of the colour-preserving minus the
   colour-exchanging embeddings of F into the complement of K. Disconnected F cancel by
   Claim 4.
