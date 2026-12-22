# r35b line B: counting relative to the repeated card

Paper research (Lean-first suspended for this round by the brief). Nothing here is checked.
Every statement below is a sketch. "Proof" means a paper proof written out in this file.

Outcome in one paragraph: the Müller/ACKR counting argument does go through relative to the
card F, with all F-cards of G handled at once, and gives the explicit bound
`2^(d-1) * |Aut G| > c * |Aut F|` (Theorem R). Its hypothesis is an edge-deck statement at
the F-card vertices (hypothesis (R) below), not a vertex-deck statement. The vertex deck does
not supply it by any argument found here, and the repeated card makes the link harder, not
easier: it costs the factor c in the bound and it is exactly what prevents locating x inside
the other cards. The line's stated premise (Kelly's lemma gives the marked k-deck of (F, N))
is false; an explicit 8-vertex graph shows it (Claim 2).

## 1. What I read

Local files only; no new external source was opened in this line.

- `r35_plan/research_brief.md` (binding brief), `notes/literature/r35_repeated_card_sources.md`
  (digest; used: C1 ACKR bearing, the Stockmeyer out-degree remark, A1 Kocay 1984b open orbit),
  `notes/literature/groups_and_harmonic.md` (S1 ACKR Thm 2.1 and Cor 2.4 with proof idea, S2
  Nash-Williams lemma, S5 Maynard-Siemons, open gap 4), `deep/ideas/r35/triage.md`, `i4.md`.
- ACKR Cor 2.4 is not used as a citation: its inclusion-exclusion proof is redone in full in
  the proof of Theorem R, for several subsets at once.
- Standard facts used without re-reading a source, marked where used: Kelly's lemma; the edge
  form of Kelly's lemma; "the degree sequence is edge-reconstructible for m >= 4" (UNVERIFIED
  here; only Corollary E depends on it); Tutte/Kocay "the number of disconnected spanning
  subgraphs of each type is reconstructible" (UNVERIFIED; used only in a remark).

## 2. The argument

### 2.0 Notation

F is a graph on n-1 vertices, Γ = Aut(F). For B ⊆ V(F), F + B is F plus one new vertex x_B
joined to B. G = F + N with new vertex x, d = |N|. H is a graph with the same deck.

- U_G = {u ∈ V(G) : G − u ≅ F}, c = |U_G|. Every u ∈ U_G has degree d = e(G) − e(F).
- For u ∈ U_G fix an isomorphism φ_u : G − u → F and put M_u = φ_u(N_G(u)), a d-subset of V(F).
  Then G ≅ F + M_u. Another choice of φ_u replaces M_u by γM_u with γ ∈ Γ. Take φ_x = id, M_x = N.
- For B ⊆ V(F): i_G(B) = Σ_{u ∈ U_G} #{g ∈ Γ : gB ⊆ M_u}. It does not depend on the φ_u.
- The same for H: U_H, ψ_u, M'_u, i_H.
- Rooted edge cards at F-card vertices: 𝔈_F(G) is the multiset, over pairs (u, v) with
  u ∈ U_G and v ∈ N_G(u), of the rooted isomorphism type of (G − uv, u).

### Claim 1 (what Kelly's lemma gives relative to F)

For every graph Q on at most n−1 vertices, the number t_Q(N) of subsets S ⊆ V(F) with
G[S ∪ x] ≅ Q (an unrooted isomorphism) is the same for N and for N'.

Proof. t_Q(N) = s(Q, G) − s(Q, F), where s counts induced copies: the copies of Q in G are
those inside G − x = F and those through x. s(Q, G) = s(Q, H) by Kelly's lemma (|V(Q)| < n),
and F is the same graph on both sides. ∎

In terms of marked structures: t_Q(N) = Σ_v m_N(Q − v, N_Q(v)), the sum over representatives
v of the Aut(Q)-orbits on V(Q), where m_N(R, M) is the number of S with (F[S], N ∩ S) ≅ (R, M).
Kelly gives the sums over root orbits, not the single terms. The deck enters here and only here.

### Claim 2 (the marked k-deck of (F, N) is not a function of the deck and F)

There are a graph X on 8 vertices and non-twin vertices x, y with X − x ≅ X − y =: F such that
the two presentations X = F + N (new vertex x) and X ≅ F + M_y (new vertex y) have different
multisets of marked structures (F[S], N ∩ S) over 4-subsets S. So "the multiset over k-subsets
S of V(F) of the type of (F[S], N ∩ S)" is not recognizable from the deck together with F.

The graph. Vertices a0, a1, a2, b0, b2, c0, c1, c2. Edges (10):
a0a1, a1a2, a0a2, b0a0, b2a2, c0b0, c0a1, c1a2, c2b2, c2a0. Take x = b0, y = b2.
(It is Y − b1 for the 9-vertex graph Y with a_i a_{i+1}, b_i a_i, c_i b_i, c_i a_{i+1}, i mod 3.)

Proof, by hand.
- X − b0 ≅ X − b2 by the rotation i ↦ i+1: a2 ↦ a0, a0 ↦ a1, a1 ↦ a2, b2 ↦ b0, c1 ↦ c2,
  c2 ↦ c0, c0 ↦ c1. Images of the 8 edges of X − b0 (a0a1, a1a2, a0a2, b2a2, c0a1, c1a2, c2b2,
  c2a0) are a1a2, a2a0, a1a0, b0a0, c1a2, c2a0, c0b0, c0a1: the 8 edges of X − b2.
- N(b0) = {a0, c0}, N(b2) = {a2, c2}: not twins, not adjacent, both of degree 2.
- Marked count that differs: the number of 4-subsets S of non-neighbours of the root whose
  induced graph has exactly one edge.
  - Root b0: non-neighbours a1, a2, b2, c1, c2 with edges a1a2, a2b2, a2c1, b2c2. Omitting
    a1, a2, b2, c1, c2 in turn leaves 3, 1, 2, 3, 3 edges. Count 1.
  - Root b2: non-neighbours a0, a1, b0, c0, c1 with edges a0a1, a0b0, a1c0, b0c0 (c1 isolated).
    Omitting a0, a1, b0, c0, c1 in turn leaves 2, 2, 2, 2, 4 edges. Count 0.
- Hence no automorphism of X maps b0 to b2 (pseudo-similar pair), and with G = H = X, the
  first presentation rooted at b0 and the second at b2, the marked 4-decks differ although the
  decks are equal. ∎

Script cross-check (one explicit graph, no enumeration of graphs):
`r35_research/relative_deck/pseudosimilar_marked_deck.py`. It reports |Aut X| = 1, marked
k-decks equal for k = 1, 2, 3 and different for k = 4, 5, 6. X has a pendant vertex and is not
claimed to lie in the leaf class; the claim is about what Kelly's lemma provides in general.

### Claim 3 (the repeated card is what hides x in the other cards)

Let u ∈ U_G and w ≠ u. Then (G − w) − u is isomorphic to a card of F, namely F − φ_u(w).
So in every card G − w, each of the c − 1 or c vertices of U_G − w passes the test "its removal
leaves a card of F". With c ≥ 2 the vertex x is never singled out by that test.

Proof. φ_u restricts to an isomorphism (G − u) − w → F − φ_u(w). ∎

Consequence for the standard two-card argument. Call w ∈ V(F) anchored if every induced
embedding F − w → F is the restriction of an element of Γ. If w is anchored, G − w ≇ F, and
some isomorphism G − w → H − w' maps x to x', then its restriction F − w → F − w' extends to
g ∈ Γ with g(N − w) = N' − w' and gw = w', and |N| = |N'| gives gN = N'. This is the
Bollobás-type argument. Claim 3 says its rooting hypothesis cannot be obtained from "removal
leaves a card of F" when the card F is repeated. Also, for a non-twin pair the vertex y of
Claim 4 is never anchored: the embedding ψ^{-1} : F − y → F of Claim 4 extends to no element of
Γ, since an extension g would give N_F(y) = g^{-1}N_F(z) = ψ(N_F(z)), the twin case.

### Claim 4 (self-similarity as a parametrisation of N)

Let y ∈ U_G, y ≠ x, and θ = φ_y : G − y → F. Put z = θ(x) ∈ V(F) and ψ = θ^{-1} restricted to
F − z. Then ψ : F − z → F − y is an isomorphism, N − y = ψ(N_F(z)), and y ∈ N iff
deg_F(z) = d − 1. x and y are twins iff ψ(N_F(z)) = N_F(y).

Proof. θ maps (G − y) − x = F − y onto F − θ(x) = F − z and N_G(x) − y onto N_F(z). The last
two statements are |N| = d and N_G(y) − x = N_F(y). ∎

So every admissible N' comes from a triple (y', z', ψ') with ψ' ∈ Iso(F − z', F − y'). This is
the amalgam form behind the double-coset criterion of triage rank 1. It bounds the candidates
by Σ |Iso(F − z, F − y)| over ordered pairs with F − z ≅ F − y, which is never smaller than the
orbit count used in Theorem R, so it does not improve the bound there.

### Claim 5 (representations and automorphisms)

For u ∈ U_G: M_u ∈ ΓN iff u ∈ Aut(G)·x. Also Γ_N ≅ Aut(G)_x. Hence
#{u ∈ U_G : M_u ∈ ΓN} · |Γ_N| = |Aut G|. If G ≇ H, no M'_u lies in ΓN.

Proof. If gN = M_u with g ∈ Γ, then φ_u^{-1} g on G − x, extended by x ↦ u, is an automorphism
of G. Conversely an automorphism α with αx = u gives g = φ_u α|_{G−x} ∈ Γ with gN = M_u. The
case u = x gives Γ_N ≅ Aut(G)_x. The product is orbit-stabiliser. If gN = M'_u then
ψ_u^{-1} g extended by x ↦ u is an isomorphism G → H. ∎

### Theorem R (Müller/ACKR bound relative to a card, all F-cards at once)

Let G, H be graphs on n vertices and F a graph on n−1 vertices with U_G ≠ ∅, d ≥ 1. Assume
- (R0) e(H) = e(G) and |U_H| = |U_G| = c;
- (R) i_G(B) = i_H(B) for every B ⊆ V(F) with |B| ≤ d − 1.

If 2^(d−1) · |Aut G| > c · |Aut F|, then G ≅ H.

Equivalent form of the bound, by Claim 5: 2^(d−1) > (c / c_x) · |ΓN|, where c_x = |Aut(G)·x|
and |ΓN| = |Γ : Γ_N|. With all F-card vertices similar it is ACKR's 2^(d−1) > |Γ|/|Γ_N|. With
a pseudo-similar pair (c = 2, c_x = 1) it is 2^(d−2) > |Γ|/|Γ_N|.

Proof. Suppose G ≇ H. Fix x ∈ U_G and N = M_x.
1. i_G(N) = Σ_u #{g : gN = M_u} = |Γ_N| · #{u : M_u ∈ ΓN} = |Aut G| and i_H(N) = 0 (Claim 5).
2. For A ⊆ N let a_G(A) = #{(u, g) ∈ U_G × Γ : g^{-1}M_u ∩ N = A}, and a_H(A) likewise with
   M'_u. For fixed (u, g) and Z = g^{-1}M_u ∩ N,
   Σ_{A ⊆ B ⊆ N} (−1)^{|B−A|} [B ⊆ Z] = [Z = A]. Since [B ⊆ g^{-1}M_u] = [gB ⊆ M_u], summing
   over (u, g) gives a_G(A) = Σ_{A ⊆ B ⊆ N} (−1)^{|B−A|} i_G(B), and the same for H.
3. By (R) all terms with B ≠ N cancel in the difference:
   a_G(A) − a_H(A) = (−1)^{d−|A|} (i_G(N) − i_H(N)) = (−1)^{d−|A|} |Aut G|.
4. So a_G(A) ≥ |Aut G| for each of the 2^(d−1) sets A ⊆ N with d − |A| even. Each pair (u, g)
   is counted for exactly one A, so 2^(d−1) |Aut G| ≤ Σ_A a_G(A) = c |Γ|. ∎

Corollary R' (Nash-Williams form). Under (R0), (R) and G ≇ H: for every A ⊆ N with d − |A|
odd there are at least |Aut G| pairs (u, g) ∈ U_H × Γ with g^{-1}M'_u ∩ N = A. With A = N − v:
for every v ∈ N, H ≅ F + ((N − v) ∪ {w}) for some w ∉ N. H is G with one edge at x moved.
Proof: step 3 with the odd sign gives a_H(A) ≥ |Aut G|. ∎

### Claim 6 (hypothesis (R) is an edge-deck statement)

(a) 𝔈_F(G) = 𝔈_F(H) (non-empty) implies (R0) and (R). (b) Conversely (R0) and (R) imply
𝔈_F(G) = 𝔈_F(H).

Proof. The rooted type of (G − uv, u) is that of (F + (M_u − φ_u v), new vertex), and
(F + B, x_B) ≅ (F + B', x_B') as rooted graphs iff B' ∈ ΓB. So 𝔈_F(G) is the multiset of
Γ-orbits of the sets M_u − m (u ∈ U_G, m ∈ M_u): the Γ-1-deck of the M_u, pooled over u.
- (a) Equal non-empty multisets have equal edge counts e(G) − 1 = e(H) − 1 and equal sizes
  c_G d = c_H d. For |B| = d − 1: #{g : gB ⊆ M} = |Γ_B| · #{m ∈ M : M − m ∈ ΓB}, so i_G(B) is
  |Γ_B| times the multiplicity of the orbit ΓB in 𝔈_F(G). For |B| < d − 1, with
  j_B(T) = #{g : gB ⊆ T}: (d − |B|) · #{g : gB ⊆ M} = Σ_{m ∈ M} j_B(M − m) (count pairs (g, m)
  with m ∈ M − gB), and j_B is constant on Γ-orbits, so i_G(B) is a function of 𝔈_F(G).
- (b) The first formula in (a), read backwards. ∎

### Claim 7 (minimum degree: (R) is a statement about unrooted spanning subgraph counts)

If d = δ(G), then for every B ⊆ V(F) with |B| ≤ d, i_G(B) equals inj(F + B, G), the number of
edge-preserving bijections V(F + B) → V(G) (non-edges may go to edges).

Proof. Let π be one, π(x_B) = u. π maps F onto a spanning subgraph of G − u, so
e(F) ≤ e(G) − deg(u) ≤ e(G) − d = e(F). Hence deg(u) = d, π|_F is an isomorphism F → G − u
(so u ∈ U_G), and φ_u π|_F ∈ Γ maps B into M_u. Conversely each (u, g) with gB ⊆ M_u gives
such a π. ∎

So when the repeated card is at vertices of minimum degree, (R) says: for every B with
|B| ≤ d − 1 the graph F + B has the same number of copies as a spanning subgraph in G and H.
For |B| = d − 1 these are exactly the edge cards G − uv with u ∈ U_G.

### Corollary E (edge reconstruction; uses two standard facts)

Let G have m ≥ 4 edges, x a vertex of minimum degree d ≥ 1, F = G − x, c = |U_G|. If
2^(d−1) |Aut G| > c |Aut F|, then every H with the same edge deck is isomorphic to G.

Proof. Edge-Kelly ((m − e(Q)) · s(Q ⊆ G) = Σ_e s(Q ⊆ G − e)) gives inj(Q, G) = inj(Q, H) for
every Q with fewer than m edges, so for Q = F + B with |B| ≤ d − 1. δ(H) = d because the
degree sequence is edge-reconstructible for m ≥ 4 (standard, UNVERIFIED here). Claim 7 applies
to G and, with the same proof, to H (taking B = ∅ shows U_H ≠ ∅ and |U_H| = c). So (R0) and
(R) hold and Theorem R applies. ∎
Novelty not claimed: this is Nash-Williams' lemma for the spanning subgraph F ∪ K_1 with the
count of embeddings done by Claim 7. I did not search the edge-reconstruction literature for it.

### Claim 8 (why the Müller step has no vertex-deck analogue: the poset is a flag complex)

For a bijection π : V(G) → V(H) let D_π be the graph on V(G) with uv an edge iff exactly one of
uv ∈ E(G), π(u)π(v) ∈ E(H) holds. Let I(D; t) be the independence polynomial. If G and H have
the same deck, then
Σ_π I(D_π(G,H); t) − Σ_π I(D_π(G,G); t) = (|Iso(G,H)| − |Aut G|) · t^n.

Proof. S is independent in D_π iff π|_S is an induced embedding of G[S] in H. So the
coefficient of t^k on the left is (n−k)! Σ_{|S|=k} (emb(G[S], H) − emb(G[S], G)), with
emb(G[S], ·) = |Aut G[S]| · s(G[S], ·). It vanishes for k < n by Kelly's lemma. ∎

Reading. In the edge setting the set of edges on which π agrees is one subset of E(G), the
structure is a Boolean interval, and Möbius inversion returns non-negative counts of maps
with a prescribed agreement set (step 2 above). In the vertex setting the sets on which π
agrees are the independent sets of D_π, an arbitrary flag complex with no largest element.
Its Möbius number is I(D_π; −1), which has no sign and vanishes whenever D_π has an isolated
vertex (in particular for every automorphism). No count of maps is bounded below.
Relative to F the structure is Boolean again: for π = g ∪ (x ↦ x') with g ∈ Γ, D_π is a star
at x with leaf set N Δ g^{-1}N', and step 2 of Theorem R is Möbius inversion on the sets
{x} ∪ S. But Kelly's identity sums over all π. Restricting it to maps that carry F to an
F-card is exactly a count of spanning copies of F + B (Claim 7), which Kelly's lemma does not
give: F + B has n vertices.

### 2.9 Where symmetric adjacency and the deck enter; the failing settings

- Theorem R, Corollary R' and Claims 5 and 6 use no property of graphs. They hold for any
  finite group Γ acting on a set X_F and extension data N ⊆ X_F: tournaments (X_F = V(F), N
  the out-neighbourhood) and 3-uniform hypergraphs (X_F = pairs of V(F), N the link of x).
  By the brief's sanity test they cannot by themselves decide the vertex problem, and they do
  not claim to: the deck enters only through (R).
- The step that must use symmetric 0/1 adjacency is therefore the missing implication
  "same vertex deck ⇒ (R)" (statement (M) below). It is false in the failing settings:
  - Tournaments (Stockmeyer, digest §Stockmeyer, derived item 1): N' = N Δ {antipode}, so
    |N'| ≠ |N| and (R0)/(R) fail before any counting.
  - 3-uniform hypergraphs (Kocay): degrees are deck-visible, so for any non-reconstructible
    pair with a common card F that satisfies the bound, Theorem R forces (R) to fail at some
    B with |B| ≤ d − 1. Whether Kocay's pairs satisfy the bound: UNVERIFIED (not computed).
- The graph-specific feature available for (M): the extension data N is a subset of V(F), the
  same set that indexes the cards G − w, and (G − uv) − v = G − v, so each edge card at u is a
  one-vertex extension of a vertex card. For 3-graphs N is a set of pairs and there is no
  such correspondence. I found no argument that turns this into (M).
- Claim 7 uses only edge counting and holds for hypergraphs as well.

## 3. Outcome

**Proved on paper (sketch status):** Theorem R with Corollary R', Claims 1–8, Corollary E
(the last modulo the cited degree-sequence fact).

Strongest claim, exact hypotheses: G, H on n vertices, F on n−1 vertices, U_G ≠ ∅, d ≥ 1,
e(G) = e(H), |U_G| = |U_H| = c, and i_G(B) = i_H(B) for all B ⊆ V(F) with |B| ≤ d − 1
(equivalently 𝔈_F(G) = 𝔈_F(H)). Then 2^(d−1) |Aut G| > c |Aut F| implies G ≅ H.

Coverage of the round's problem: none unconditionally. Hypothesis (R) is not known to follow
from the vertex deck. Under the edge deck and minimum degree it does (Corollary E).

**Obstruction found (explicit):** the premise of this line, that Kelly's lemma makes the
marked k-deck of (F, N) recognizable, is false (Claim 2, the 8-vertex graph X, k = 4). What
Kelly gives is Claim 1. Claim 3 shows the repeated card is the cause: every F-card vertex
looks like x in every other card. In the counting it costs the factor c (c/c_x in orbit form).
The self-similarity (Claim 4) parametrises N but gives no count that beats |ΓN|.

**Stopping point, missing statement (M).** For graphs G, H on n ≥ 3 vertices with the same
deck and a graph F with U_G ≠ ∅:
`{ (G − uv, u) : u ∈ U_G, v ∈ N_G(u) } = { (H − uv, u) : u ∈ U_H, v ∈ N_H(u) }`
as multisets of rooted isomorphism types. When the F-cards sit at minimum-degree vertices, (M)
is equivalent to: for every B ⊆ V(F) with |B| = d − 1, F + B has equally many spanning copies
in G and in H (Claims 6, 7). (M) is a rooted piece of "the vertex deck determines the edge
deck", which follows from the reconstruction conjecture and is not known otherwise as far as
the repository's notes go (UNVERIFIED against the literature). No small-n test of (M) is
meaningful: it holds whenever G ≅ H.

What I tried for (M) and where each attempt stops:
- Kocay's lemma with the pair (F, R), R on at most n−1 vertices: gives one linear relation per
  R among the counts s(F + B ⊆ G), summed over all embeddings R − w → F. The sum over
  embeddings is the variable-ground-set problem again, and F − y → F has at least two
  embeddings by Claim 4.
- Tutte/Kocay disconnected spanning subgraphs: applies only when F + B is disconnected. In the
  leaf class (G and complement connected of diameter 2) F is connected, so never for B ≠ ∅.
- Recursion through the cards of the edge cards: the vertex deck gives the pooled multiset
  ⊎_e deck(G − e), not the individual decks. This is the linear kernel of
  `groups_and_harmonic.md` E2.
- Locating x by degree (x the unique minimum-degree neighbour of v): gives rooted cards
  (G − v, x) for v ∈ N, on the ground set F − v. Passing to (F, N − v) needs the attachment of
  v, which is the original problem for the pair (G − uv, v).

## 4. Most promising continuation

Attack (M) only in the minimum-degree case, where it is an unrooted statement about the c·d
edge cards at the F-card vertices, and use Corollary R' as the target: assuming G ≇ H,
(M) fails, so look for a deck-visible quantity that distinguishes F + (N − v) from every
F + B that H supplies. The complement gives the dual bound 2^(n−2−d) |Aut G| > c |Aut F| at a
maximum-degree repeated card, with non-edges in place of edges. If the leaf's hypotheses can
be shown to force anchored vertices of F outside {y, z} together with a rooting of x other
than "removal leaves a card of F" (Claim 3 rules that one out), the two-card argument after
Claim 3 would finish without any counting; that is a question about the leaf class, not about
counting.
