# Round 36, line "relevance": how much the chirality statement CS decides

Status: **sketch**. Nothing here is checked and no part of the frozen leaf is closed. "Paper
proof" means an argument written out in this file and not yet reviewed. One piece
(Proposition 8 and the distance part of Proposition 9) also compiles locally in Lean; that
is a development artifact, not a result (§3, "Formal artifact"). Controls:
`check_relevance.py` in this directory (one exhaustive check of a multiset identity, three
named or hand-built structures) and `check_pinned_witness.py` (one hand-built graph on 20
vertices, one on 19). No graph enumeration or sampling.

Short answer, in three lines:
1. In the degree-gap class with G − {x, y} = K1 ⊔ K2 the equivalence with CS holds in an
   exact per-graph form (Theorem 5): G fails to be reconstructible iff **both** bicoloured
   components are chiral and Kelly-achiral and at least one has A_i ∈ Aut(K_i)·C_i.
2. With three or more components the class is reconstructible outright (Theorem 7).
3. **Inside the frozen leaf CS decides nothing.** The leaf's diameter clause forces every
   component of G − {x, y} but one into N(x) ∩ N(y) (Proposition 8), so at most one component
   is chiral and the half-swap is the identity. The class CS would close lies in the sibling
   branch `…__dominating_edge_impure` (Proposition 9). The form that survives the diameter
   clause is CS with pinned vertex colours (Theorem 13, Witnesses 13a, 13b).

## 1. What I read

Repository files, read in full:
- `CLAUDE.md` §1–3, `docs/lean-first.md`, `r36_chirality/brief.md`.
- `r35_research/double_coset/notebook.md` (Parts I and II), `referee.md`, `referee_2.md`,
  `check_halfswap.py`.
- `r35_research/open_pair_orbits/notebook.md` (both sittings), `referee.md`, `referee_2.md`.
- The frozen leaf's record and Lean statement (`desk.py status <leaf>`), and by
  `desk.py status` the records of its ancestors, of `conj_kelly_ulam__disconnected` and its
  children, and of the sibling branch `…__dominating_edge_impure` down to its frozen leaves
  `…__walk_degenerate__no_h1` and `…__walk_degenerate__h1_cyclic__no_rgd_conn` (status and
  English statement of every step on the way; Lean text only for the two `no_h1` leaves).
- `notes/literature/card_maps_beyond_counts.md` §2.1 (Stockmeyer, as read there from
  Egrot–Hirsch arXiv:2008.01327v4) and the construction in
  `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2/t1_stockmeyer_check.py`
  ("as recalled, UNVERIFIED against the paper").

No primary literature was opened in this line. Literature facts used:
- Kelly's lemma and "a graph on at least 3 vertices is connected iff at least two cards are
  connected". Both are checked steps on `main`
  (`conj_kelly_ulam__disconnected__kelly_induced_count`,
  `…__connected_recognizable`), for uncoloured graphs. I use the coloured versions, whose
  proof is the same double count; they are **not** checked.
- McKay's verification for n ≤ 13 (as cited in CLAUDE.md §2; not re-read). Used only in
  Remark 6e.
- r35 Theorem 10 (pair-profile invariance, n ≥ 8, both diameters ≤ 2) and Lemma T: refereed
  **sketches**. Theorem 10 is used in Theorem 11 only. Lemma T is not used.
- Weinstein 1975 (coloured reconstruction equivalent to uncoloured): **UNVERIFIED**, not used.

## 2. Definitions

- **Ordered-bicoloured graph** (L; P, R): a finite graph with two vertex subsets. An
  isomorphism maps first class to first class and second to second. A **type** is the
  isomorphism class of a connected one. 𝒯 is the set of types. The **bar** of t = [(K; A, C)]
  is t̄ = [(K; C, A)].
- μ(L; P, R) ∈ ℕ^𝒯 is the multiset of types of the components. It is a complete invariant.
  Bar extends to ℕ^𝒯. For M ∈ ℕ^𝒯, orb(M) = {M, M̄}.
- t is **achiral** if t = t̄, **chiral** otherwise. X_t is the multiset
  {μ(K − z; A − z, C − z) : z ∈ K} (the ordered-coloured deck). t is **Kelly-achiral** if
  X_t = X_t̄ (= the multiset of the M̄, M ∈ X_t). t is **in-orbit** if A ∈ Aut(K)·C.
- CS (brief): K connected, in-orbit, Kelly-achiral ⟹ achiral. **CS₀** is CS without
  "in-orbit". A **CS counterexample** is a connected, in-orbit, chiral, Kelly-achiral t.
- **Swap-coloured graph** 𝔍 = (J; {A, C}): an ordered-bicoloured graph up to exchanging the
  two classes; it corresponds to orb(μ(J; A, C)). Its **deck** is the multiset of the
  swap-coloured graphs (J − z; {A − z, C − z}). The **swap class** of a type t is [t] = {t, t̄}.
- G(A, C, ε): the graph on W ⊔ {x, y} inducing J on W with N(x) ∩ W = A, N(y) ∩ W = C and
  xy an edge iff ε = 1 (as in r35).
- **Gap pair**: x ≠ y with deg x = deg y = δ and no other vertex of degree δ − 1, δ or δ + 1.
  𝒢 is the class of graphs with a gap pair; no repeated card is assumed. 𝒢_m ⊆ 𝒢: the
  graph J = G − {x, y} has exactly m components. For G ∈ 𝒢_m with components K_1, …, K_m put
  A_i = A ∩ K_i, C_i = C ∩ K_i and t_i = [(K_i; A_i, C_i)].
- **Half-swap** of G ∈ 𝒢_2: G^hs = G(A_1 ⊔ C_2, C_1 ⊔ A_2, ε).
- RC-pair: a gap pair with G − x ≅ G − y (then A ∈ Aut(J)·C, r35 Remark 7d).

## 3. Claims

### Lemma 1 (marking; r35 Claim 7 in the referee's form, no repeated card)

Let G = G(A, C, ε) have the gap pair {x, y}, Γ = Aut(J), and let H be hypomorphic to G.
(a) H ≅ G(B, C, ε) for some B ∈ Γ·A.
(b) For B ∈ Γ·A: G(B, C, ε) is hypomorphic to G iff the swap-coloured graphs (J; {A, C}) and
(J; {B, C}) have equal decks.
(c) For arbitrary B′, C′ ⊆ W such that G(B′, C′, ε) has the degree sequence of G:
G(B′, C′, ε) ≅ G iff (J; {B′, C′}) ≅ (J; {A, C}) as swap-coloured graphs; and
deck G(B′, C′, ε) = deck G iff the swap-coloured decks agree **and** the multisets
{[(J; A)], [(J; C)]} and {[(J; B′)], [(J; C′)]} of one-coloured isomorphism classes agree.

*Paper proof.* H has the degree sequence of G: two vertices x′, y′ of degree δ and the gap.
A card has |E| − δ edges exactly at these vertices, so {H − x′, H − y′} = {G − x, G − y} as
multisets of classes; name them so that ρ : H − x′ ≅ G − x and ψ : H − y′ ≅ G − y. In a card
at a degree-δ vertex the other one is the only vertex of degree in {δ − 1, δ} (every other
vertex w has degree deg w or deg w − 1, and deg w ∉ {δ − 1, δ, δ + 1}). So ρ(y′) = y, the bit
x′y′ is ε, and after transport by ρ ∪ (x′ ↦ x) we have H = G(B, C, ε). ψ maps x to x, so its
W-part is in Γ and carries B to A. This is (a).
A card at z ∈ W has |E| − deg z ≠ |E| − δ edges, so W-cards match W-cards. In G − z and in
H − v (v ∈ W) the vertices of degree in {δ − 1, δ} are exactly the two special ones, so every
card isomorphism preserves the special pair and restricts to an isomorphism of the
swap-coloured cards; conversely such an isomorphism extends. The same degree argument shows
that every isomorphism between two graphs with this degree sequence preserves the special
pair. In (b) the cards at x and y match automatically (G(B, C) − x = G − x, and
G(B, C) − y = J + x(B) ≅ J + x(A)). In (c) they match iff the one-coloured classes do, since
the surviving special vertex is recognisable in such a card. ∎

*Where recognisability enters.* Three places, all in this lemma: (1) the hypomorph is built
on the same J with the same ε; (2) the W-cards are marked, so deck equality becomes equality
of swap-coloured decks; (3) isomorphisms preserve {x, y}, so graph isomorphism becomes
swap-coloured isomorphism. Symmetric adjacency is used in "a card at v has |E| − deg v
edges" and "a deletion lowers a degree by at most 1" (both fail for tournaments, the second
for 3-graphs; r35 referee), and in "(J; {A, C}) is unordered": exchanging x and y keeps ε.

### Lemma 2 (Kelly for swap-coloured graphs: component swap classes)

Let 𝔍, 𝔍′ be swap-coloured graphs on N ≥ 3 vertices with equal decks, 𝔍 disconnected. Then
𝔍′ is disconnected and the multisets of swap classes of the components agree. The same holds
for ordered-bicoloured graphs with types in place of swap classes.

*Paper proof.* The uncoloured decks agree, so 𝔍′ is disconnected (Kelly; checked step for
uncoloured graphs). Kelly's double count (N − |Q|)·s(Q, 𝔍) = Σ_z s(Q, 𝔍 − z) holds for a
swap-coloured Q on fewer than N vertices, where s counts the vertex subsets U whose induced
swap-coloured graph is ≅ Q; so s(Q, 𝔍) = s(Q, 𝔍′). For connected Q with q vertices, U lies in
one component, hence s(Q, 𝔍) = #{components of swap class Q} + Σ_{components L, |L| > q}
s(Q, L), and s(Q, L) depends only on the swap class of L. Downward induction on q, starting
at the largest component size of either graph (all components have fewer than N vertices). ∎

### Lemma 3 (cancelling a chiral component)

Let u ∈ 𝒯 be chiral and X a finite multiset of elements of ℕ^𝒯. If the multisets
{orb(M + u) : M ∈ X} and {orb(M̄ + u) : M ∈ X} are equal, then X = X̄.

*Paper proof.* For N ∈ ℕ^𝒯 with N(ū) ≥ 1 put N↑ = N − ū + u. orb(M + u) = orb(N + u) iff M = N
or M + u = N̄ + ū, i.e. M = N or (N(ū) ≥ 1 and M = N̄ − u + ū, the bar of N↑). Write X(N) for
the multiplicity of N in X and g(N) = X(N) − X(N̄), so g(N̄) = −g(N). Count the members of
both multisets in the class of N + u.
- N(ū) = 0: X(N) = X(N̄), so g(N) = 0.
- N(ū) ≥ 1 and bar(N↑) ≠ N: X(N) + X(bar(N↑)) = X(N̄) + X(N↑), so g(N) = g(N↑).
- N(ū) ≥ 1 and bar(N↑) = N: X(N) = X(N̄), so g(N) = 0; also N↑ = N̄, so g(N↑) = −g(N) = 0.
In every case with N(ū) ≥ 1, g(N) = g(N↑), and N↑ has one ū fewer. Induction on N(ū) gives
g = 0. ∎

Control: `check_relevance.py` Part A, exhaustive over 32508 families X on five abstract types
(380 satisfy the hypothesis): no violation. This checks the algebra, not a graph statement.

### Theorem 4 (two components, swap-coloured)

Let t_1, t_2 be chiral types with underlying connected graphs K_1, K_2. The swap-coloured
graphs t_1 ⊔ t_2 and t_1 ⊔ t̄_2 have equal decks iff t_1 and t_2 are both Kelly-achiral.

*Paper proof.* Put X_i = X_{t_i}. Every M ∈ X_i has total size |K_i| − 1. The decks are
- D = {orb(M + t_2) : M ∈ X_1} ⊎ {orb(M + t_1) : M ∈ X_2},
- D^hs = {orb(M + t̄_2) : M ∈ X_1} ⊎ {orb(M̄ + t_1) : M ∈ X_2}
  = {orb(M̄ + t_2) : M ∈ X_1} ⊎ {orb(M̄ + t_1) : M ∈ X_2}.
"If" is clear. "Only if":
*Case [t_1] ≠ [t_2].* A member orb(M + t_2), M ∈ X_1 or X̄_1, never equals a member
orb(M′ + t_1), M′ ∈ X_2 or X̄_2: equality would put t_1 or t̄_1 (size |K_1|) into M (total
size |K_1| − 1). So the two parts of D and D^hs agree separately, and Lemma 3 with u = t_2
gives X_1 = X̄_1, with u = t_1 gives X_2 = X̄_2.
*Case t_2 = t_1 = t.* Then |K_1| = |K_2| = k, X_1 = X_2 = X, and all M have only components
with fewer than k vertices. For such M, N and u, v ∈ {t, t̄}: orb(M + u) = orb(N + v) iff
(M, u) = (N, v) or (M, u) = (N̄, v̄). Normalising the big component to t (possible because
t ≠ t̄), D corresponds to X ⊎ X and D^hs to X̄ ⊎ X̄. So X = X̄.
*Case t_2 = t̄_1.* Then X_2 = X̄_1; the same normalisation gives D ↔ X̄_1 ⊎ X̄_1 and
D^hs ↔ X_1 ⊎ X_1. So X_1 = X̄_1. ∎

No symmetric adjacency is used in Lemmas 2–3 and Theorem 4; they hold for any coloured
structures with components.

### Theorem 5 (task 1: the exact statement in 𝒢_2)

Let G ∈ 𝒢_2 with gap pair {x, y}, J = K_1 ⊔ K_2, K_i connected, t_i = [(K_i; A_i, C_i)].
(a) Every graph hypomorphic to G is isomorphic to G or to G^hs.
(b) If G^hs has the degree sequence of G (i.e. |A_i| = |C_i|): G^hs ≅ G iff t_1 or t_2 is
achiral.
(c) deck(G^hs) = deck(G) iff [t_1 or t_2 is achiral] or [t_1 and t_2 are Kelly-achiral and
t_1 or t_2 is in-orbit]. The implication "⇐" needs no gap.
(d) G is **not** reconstructible iff t_1 and t_2 are both chiral and Kelly-achiral and at
least one of them is in-orbit. If {x, y} is an RC-pair, "at least one" can be replaced by
"both", so: G is not reconstructible iff both components are CS counterexamples.

*Paper proof.* (a) By Lemma 1, H ≅ G(B, C, ε) with equal swap-coloured decks on the same J.
By Lemma 2 the swap classes of the components agree, so the component types of
(J; B, C) are t_1 or t̄_1 on a copy of K_1 and t_2 or t̄_2 on a copy of K_2. Up to the global
exchange this is t_1 ⊔ t_2 or t_1 ⊔ t̄_2, and by Lemma 1(c) (direction ⇐, which only needs the
swap-coloured isomorphism) H ≅ G or H ≅ G^hs.
(b) By Lemma 1(c), G^hs ≅ G iff t_1 + t̄_2 ∈ {t_1 + t_2, t̄_1 + t̄_2} in ℕ^𝒯, iff t_2 = t̄_2 or
t_1 = t̄_1.
(c) "⇒". Equal decks give equal degree sequences, so |A_i| = |C_i| and Lemma 1(c) applies
with (B′, C′) = (A_1 ⊔ C_2, C_1 ⊔ A_2). If no t_i is achiral, Theorem 4 makes both
Kelly-achiral. Write α_i = [(K_i; A_i)], κ_i = [(K_i; C_i)]. The condition on the cards at
x and y is {{κ_1, κ_2}, {α_1, α_2}} = {{κ_1, α_2}, {α_1, κ_2}}. Either {κ_1, κ_2} = {κ_1, α_2},
so κ_2 = α_2, or {κ_1, κ_2} = {α_1, κ_2}, so κ_1 = α_1. And α_i = κ_i means in-orbit.
"⇐", explicit maps. Let φ_z : (K_1 − z; A_1 − z, C_1 − z) ≅ (K_1 − πz; C_1 − πz, A_1 − πz) and
ψ_z likewise on K_2. For z ∈ K_1 the map φ_z ∪ id_{K_2} ∪ (x y) is an isomorphism
G − z → G^hs − πz; for z ∈ K_2 the map id_{K_1} ∪ ψ_z ∪ id_{x,y} is one. If g_2 ∈ Aut(K_2),
g_2 A_2 = C_2, then id ∪ g_2⁻¹ maps G − x = J + y(C_1 ⊔ C_2) to G^hs − x = J + y(C_1 ⊔ A_2)
and id ∪ g_2 maps G − y to G^hs − y; if g_1 C_1 = A_1, then g_1 ∪ id ∪ (y ↦ x) maps G − x to
G^hs − y = J + x(A_1 ⊔ C_2) and g_1⁻¹ ∪ id ∪ (x ↦ y) maps G − y to G^hs − x. (Each check is
one line: x ~ w in G iff the image of x is adjacent to the
image of w in G^hs.) If some t_i is achiral, G^hs ≅ G.
(d) (a), (b), (c). With an RC-pair, {κ_1, κ_2} = {α_1, α_2}, and then κ_2 = α_2 forces
κ_1 = α_1 and conversely. ∎

**K_1 ≅ K_2 versus K_1 ≇ K_2.** The statement is the same. The proof differs only inside
Theorem 4 (cards at K_1 and at K_2 can be confused only when [t_1] = [t_2]) and in the
"crossed" RC case K_1 ≅ K_2 with A_1 ∈ Iso·C_2, A_2 ∈ Iso·C_1, where the in-orbit property of
the single components is not given by G − x ≅ G − y alone; (d) shows it is given by
deck(G^hs) = deck(G).

**Verdict on r35 notebook §6.4.** Both heuristics now have a paper argument in the gap class (sketch) and are
sharpened. "A deck-invisible half-swap needs a Kelly-achiral non-achiral component": it needs
**both** components Kelly-achiral and chiral, and one in-orbit. The "iff" (cards separate G
from G^hs iff the reversal is visible in counts of total size < |W|): true in the form "iff
some component is Kelly-chiral, or neither is in-orbit"; the deck-equal direction needs no
gap, the separating direction needs the marking of Lemma 1.

### Corollary 6 (class level; odd order; the converse)

(a) CS ⟹ every graph in 𝒢_2 is reconstructible. (No repeated card is needed: by (d) a
non-reconstructible G ∈ 𝒢_2 contains an in-orbit, chiral, Kelly-achiral component.)
(b) CS for odd |Aut(K)| ⟹ every G ∈ 𝒢_2 is reconstructible that has an RC-pair and some
|Aut(K_i)| odd, or has |Aut(K_1)| and |Aut(K_2)| both odd.
(c) (Converse, partial.) Let t = (K; A, C) be a CS counterexample, k = |K|, a = |A|,
d(w) = deg_K(w), c(w) = [w ∈ A] + [w ∈ C], s(w) = d(w) + c(w). Then K and its complement Kᶜ
are connected, and t^c = (K; Aᶜ, Cᶜ), t^g = (Kᶜ; A, C), t^gc = (Kᶜ; Aᶜ, Cᶜ) are CS
counterexamples. For t′ among these four and ε ∈ {0, 1} let D(t′, ε) = t′ ⊔ t′ + x + y with
bit ε. If D(t′, ε) has the gap, it is in 𝒢_2 with an RC-pair and is **not reconstructible**
(Theorem 5(d)), on 2k + 2 vertices. The gap holds for
- D(t^gc, 1) if 2a < k (degrees k + 1 − s ≤ k, δ = 2(k − a) + 1 ≥ k + 2);
- D(t^g, 1) if 2a > k (degrees k − 1 − d + c ≤ k, δ = 2a + 1 ≥ k + 2);
- if 2a = k (δ = k + 1 in all four): D(t^gc, 1) if s ≥ 2 everywhere; D(t^g, 1) if d ≥ c
  everywhere; D(t, 1) if s ≤ k − 1 everywhere; D(t^c, 1) if d − c ≤ k − 3 everywhere.
So the only CS counterexamples for which this sketch does not produce a counterexample to the reconstruction
conjecture are the **exceptional** ones: 2a = k and K has a pendant vertex outside A ∪ C, a
pendant vertex in A ∩ C, a vertex of degree k − 2 in A ∩ C and a vertex of degree k − 2
outside A ∪ C. (For 2a = k the four conditions are exactly the gap conditions of the four
variants: δ = k + ε, the W-degrees lie in [1, k + 1], and ε = 0 gives a stronger condition
than ε = 1. Doublings t ⊔ t̄ have the same degrees. So within doublings of one counterexample
nothing more is available.)
(d) Exact equivalences. For a connected, in-orbit, chiral t and ε such that D(t, ε) has the
gap: **D(t, ε) is reconstructible iff t is not Kelly-achiral**, i.e. iff CS holds at t. So CS
for the t that admit a gap is equivalent to the reconstructibility of the doubled graphs
D(t, ε) with a gap. For the whole class: "every graph in 𝒢_2 is reconstructible" ⟺ "there is
no pair t_1, t_2 as in Theorem 5(d) whose union has the gap" ⟸ CS, and ⟹ CS for all
non-exceptional t (through t, t^c, t^g, t^gc). So CS is not an auxiliary statement that is
easier than reconstruction: outside the exceptional family it **is** the reconstruction
conjecture for the doubled graphs, which have 2|K| + 2 vertices.

*Paper proof.* (a), (b) from Theorem 5(d): with an RC-pair both components of a
non-reconstructible G are CS counterexamples, in particular the one of odd order; without
an RC-pair one of them is, and both have odd order.
(c) If Kᶜ were disconnected, Lemma 2 (ordered version) applied to (Kᶜ; A, C) and
(Kᶜ; C, A), which have equal decks, would give t = t̄. The four variants have the same card
isomorphisms and the same automorphism group. In D(t′, ε) every W-degree is deg_{t′} + c′ and
δ = 2a′ + ε; the listed inequalities are |degree − δ| ≥ 2. K′ is connected, so Theorem 5
applies. ∎

**Remark 6e.** With McKay's verification (n ≤ 13, cited from CLAUDE.md) and Theorem 5
(sketch), a non-exceptional CS counterexample has 2k + 2 ≥ 14, so k ≥ 6. Exceptional ones
need k even; k = 2 is excluded (Kᶜ disconnected) and so is k = 4 (K = P4 would need A ∩ C to
contain a pendant and a middle vertex with a = 2, so A = C). So on this basis every CS
counterexample has k ≥ 6. Exceptional ones have k ≥ 8: for k = 6 the six vertices are
p, q ∈ A ∩ C (degrees 1, 4), p′, q′ ∉ A ∪ C (degrees 1, 4), a′ ∈ A − C, c′ ∈ C − A. From gC = A,
deg a′ = deg c′ = d. If d ∉ {1, 4}, degrees force g to fix p, q and exchange a′, c′, so g
exchanges A and C. Degree sequences (1, 1, 1, 1, 4, 4) and (1, 1, 4, 4, 4, 4) are not
realised by a connected graph (in the first the two degree-4 vertices would need six
pendant neighbours or four common ones; in the second the four degree-4 vertices span at
most 6 edges and the pendants add 2, but 9 edges are needed).
**Remark 6f (true cases of CS, immediate).** CS₀ holds when K or Kᶜ is disconnected
(Lemma 2), and when K is card-rigid at some vertex, e.g. K regular: the card map at that
vertex extends to an automorphism, and |A| = |C| forces it to exchange A and C (r35 Claim 8).
In-orbit alone gives achiral when A ∩ C and A ∪ C are Aut(K)-invariant: g with gC = A then
maps C − A onto A − C and A − C onto C − A. So a CS counterexample has an automorphism of K
moving A ∩ C or A ∪ C; in particular C is not the complement of A.
So G ∈ 𝒢_2 is reconstructible as soon as one component is regular or card-rigid somewhere.
**Meaning.** The brief's sentence "a failure of CS gives two non-isomorphic graphs with equal
decks once x and y are recognisable" is right, and outside the exceptional family
recognisability can always be arranged. A construction of a non-exceptional CS
counterexample is therefore a disproof of the reconstruction conjecture, and CS (non-
exceptional part) is a consequence of it.

### Theorem 7 (three or more components: unconditional)

Let 𝔍, 𝔍′ be swap-coloured graphs with equal decks, 𝔍 with m ≥ 3 components. Then 𝔍 ≅ 𝔍′.
Consequently every G ∈ 𝒢_m, m ≥ 3, is reconstructible. This extends r35 Theorem 14 from
J = kK to arbitrary components (r35 §9 item 2).

*Paper proof.* By Lemma 2 both have the same multiset of component swap classes. For chiral
classes fix a representative t; let n_t, n_t̄ be the numbers of components of type t, t̄ and
d_t = n_t − n_t̄. n_t + n_t̄ is known; it remains to find (d_t) up to one global sign.
For a two-component swap-coloured graph Q = orb(a + b) let P(Q) be the number of unordered
pairs of components {i, j} with orb(t_i + t_j) = Q. Every pair of components omits a vertex
(m ≥ 3), so |Q| < N and Kelly's count s(Q, ·) is a deck invariant. A set U inducing Q meets
one or two components. So s(Q, 𝔍) = Σ_{Q′} P(Q′)·c_Q(Q′) + Σ_i e_Q([t_i]), where c_Q(Q′) is
the number of U inside a fixed pair of components of joint class Q′ that meet both, and
e_Q([t_i]) the number inside one component; e_Q depends only on the swap class. c_Q(Q′) = 0
if |Q′| < |Q| and c_Q(Q′) = [Q′ = Q] if |Q′| = |Q|. Downward induction on |Q| determines all
P(Q). For chiral classes with representatives t ≠ u: P(orb(t + u)) − P(orb(t + ū)) =
d_t d_u; and P(orb(t + t)) = C(n_t, 2) + C(n_t̄, 2) gives d_t². All products d_t d_u determine
(d_t) up to a global sign. For G ∈ 𝒢_m apply Lemma 1. ∎

**Remark 7a (marked separators; why the pair of equal degrees is the only delicate case).**
Let X be a set of vertices of G whose degrees are pairwise at distance ≥ 2 and at distance
≥ 2 from every degree outside X, and let G − X be disconnected with at least 3 vertices.
Then G is reconstructible. *Paper proof.* As in Lemma 1, a hypomorph has the same special
degrees, every special vertex is recognisable in every card at a non-special vertex, and
the cards at non-special vertices are the cards of the graph G − X with one ordered colour
class N(x) − X per x ∈ X (the graph on X is read from any such card). Lemma 2 in its ordered
form, with |X| colours, gives the component types. ∎ No exchange is possible here, so no
chirality question arises. Theorems 5 and 7 are the case of exactly two special vertices of
**equal** degree, where the colouring is only defined up to the exchange; that exchange is
the whole content of CS.

### Proposition 8 (task 3: the leaf's diameter clause removes the half-swap)

Let G satisfy the leaf's first three conjuncts (`G.Connected`, `Gᶜ.Connected`,
`∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2`), n ≥ 4, and let x ≠ y be **any** two vertices
with J = G − {x, y} disconnected, A = N(x) − y, C = N(y) − x. Then
(i) every vertex of J lies in A ∪ C;
(ii) exactly one component K_1 of J is not contained in A ∩ C;
(iii) x and y are not adjacent.
So every bicoloured component except t_1 is (K_j; K_j, K_j), which is achiral by the
identity, and every component-wise exchange of the roles of x and y gives G back or its
image under x ↔ y. The same holds for the components of the complement of J, with Aᶜ, Cᶜ
(apply the statement to Gᶜ; the three conjuncts are complement-symmetric).

*Paper proof.* (i) w and a vertex w′ of another component are non-adjacent at distance ≤ 2;
a common neighbour is not in W, so it is x or y. (ii) Suppose w_i ∈ K_i and w_j ∈ K_j, i ≠ j,
both outside A ∩ C. By (i) each is A-only or C-only, and they have a common neighbour, say
both are A-only. Every vertex outside K_i has x as its common neighbour with w_i, every
vertex outside K_j likewise with w_j, so W ⊆ A. In Gᶜ the only possible neighbour of x is y;
Gᶜ is connected, so x ~ y in Gᶜ, and every w ∈ W is at Gᶜ-distance ≤ 2 from x, hence
Gᶜ-adjacent to y: C = ∅. Then y is isolated in G, a contradiction. If all components were in
A ∩ C, then x and y would have no Gᶜ-neighbour in W and Gᶜ would be disconnected. (iii) If
x ~ y, their Gᶜ-distance ≤ 2 needs a vertex outside A ∪ C. ∎

Symmetric adjacency: distances. The statement has no deck content.

**Corollary 8a (leaf, unconditional sketch).** If G satisfies the leaf's first three
conjuncts and has a gap pair {x, y} with G − {x, y} or its complement disconnected, then G is
reconstructible. *Paper proof.* Lemma 1 and Lemma 2: a hypomorph has the same component
swap classes; all but one are one-element classes, so its swap-coloured graph is that of G
or its global exchange. For the complement use Gᶜ (gap pairs and the conjuncts are
complement-invariant). ∎ Neither CS, nor Theorem 7, nor a repeated card is used.

**Corollary 8b (CS and the leaf).** In a graph of the leaf no pair {x, y} has two chiral
components in G − {x, y} or in its complement. So Theorem 5(d) never applies with both
components chiral, and neither CS nor CS for odd order closes any part of the leaf through
the half-swap, with or without the degree gap, Theorem 10 or Lemma T. When J and its
complement are both connected, CS says nothing about reconstructing G: G(A, C) and G(C, A)
are the same graph (r35 Claim 2), and CS then only says that x and y are similar.

**Formal artifact (local compilation only).**
- Draft: `lean/Recon/Scratch/<leaf>/r36_relevance_prop8.lean` (Scratch is gitignored; a copy
  is `prop8.lean.txt` in this directory). Imports: `Mathlib` only. Mathlib declarations used:
  `SimpleGraph.two_lt_edist_iff`, `mem_commonNeighbors`, `compl_adj`, `ne_of_adj`.
- Command: `cd lean && lake env lean Recon/Scratch/<leaf>/r36_relevance_prop8.lean`. Output
  (2026-12-22): no error, no warning; `#print axioms` gives `propext`, `Classical.choice`,
  `Quot.sound` for all three theorems. Entire proofs compile, not only statements.
- `separation_side_in_common`, for any type V:

      (G : SimpleGraph V) (x y : V) (S : Set V)
      (hd : ∀ u v : V, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2)
      (hxS : x ∉ S) (hyS : y ∉ S)
      (hsep : ∀ a b : V, a ∈ S → b ∉ S → b ≠ x → b ≠ y → ¬ G.Adj a b)
      (w₁ w₂ : V) (h₁ : w₁ ∈ S) (h₂ : w₂ ∉ S) (h₂x : w₂ ≠ x) (h₂y : w₂ ≠ y) :
      ¬ G.Adj x y ∧ (∀ w : V, w ≠ x → w ≠ y → G.Adj x w ∨ G.Adj y w) ∧
      ((∀ a : V, a ∈ S → G.Adj x a ∧ G.Adj y a) ∨
        (∀ b : V, b ∉ S → b ≠ x → b ≠ y → G.Adj x b ∧ G.Adj y b))

  The separation (S, rest) of G − {x, y} replaces "components": taking S a component
  outside N(x) ∩ N(y) gives (ii). `hd` is literally the leaf's third conjunct; connectedness
  is not needed as a separate hypothesis.
- `two_lt_edist_of_private` and `compl_dominating_of_private`: with the same separation, a
  vertex a ∈ S not adjacent to y and a vertex b on the other side not adjacent to x have
  `2 < G.edist a b`, and ab is a dominating edge of Gᶜ (Proposition 9).
- Intended consumer: a future statement "gap pair, G − {x, y} disconnected, both diameters
  ≤ 2 ⟹ reconstructible" (Corollary 8a). Next missing formal lemma for that: Kelly's count
  for graphs with a marked unordered pair of vertices (Lemma 1 + Lemma 2); not attempted.

### Proposition 9 (where the class of CS sits in the reduction tree)

Let G ∈ 𝒢_2 with both t_i chiral and |A_i| = |C_i| (the only case in which Theorem 5 leaves
anything open). Then G and Gᶜ are connected, diam(G) ≥ 3, and Gᶜ has a dominating edge. G
itself has a dominating edge iff ε = 1 and A ∪ C = W. So G or Gᶜ satisfies the first three
conjuncts of the **sibling** frozen leaf
`conj_kelly_ulam__connected_dominating_or_diam2__dominating_edge_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`
(same negated clauses as our leaf; the diameter clause is replaced by "G has a dominating
edge"), and never those of our leaf.

*Paper proof.* A_i ≠ C_i and |A_i| = |C_i| give w_1 ∈ A_1 − C_1 and w_2 ∈ C_2 − A_2, and x, y
each have a neighbour in each component, so G is connected. w_1, w_2 are non-adjacent
without a common neighbour (not x, not y, none in W), so their distance is ≥ 3, w_1w_2 is an
edge of Gᶜ and every other vertex is Gᶜ-adjacent to w_1 or w_2. A dominating edge uv of G:
u, v ∈ W leaves the other component undominated; u = x, v ∈ K_1 forces K_2 ⊆ A, then
|C_2| = |A_2| gives A_2 = C_2 = K_2, excluded; so {u, v} = {x, y}. ∎

**Where a failure of CS would land (step records read with `desk.py status`).** In the
dominating-edge branch every split-off class is a checked step except two frozen leaves:
`…__dominating_edge_impure__…__walk_degenerate__no_h1` and
`…__dominating_edge_impure__…__walk_degenerate__h1_cyclic__no_rgd_conn`. A non-exceptional CS
counterexample t gives, by Corollary 6(c), a non-reconstructible graph D whose complement
has a dominating edge, with D and Dᶜ connected and diam(D) ≥ 3. Dᶜ is non-reconstructible
too, satisfies the first three conjuncts of the dominating-edge leaves and violates the
third conjunct of both diameter-2 leaves. If the split-off classes are complementary clause
by clause, as their construction suggests (I compared the Lean text only for the two
`no_h1` leaves, the rest by English statement), Dᶜ lies in the class of one of the two
frozen dominating-edge leaves. (The exchange σ of the two copies is an involutive
automorphism of D with the two fixed vertices x, y; the "rigid pair part" of the checked
step `…__h1_cyclic__rigid_conn` fails for σ, because (g, g) commutes with σ and is neither
the identity nor σ. Which of the two leaves depends on whether an involution acts by −1 on
integral H1; not examined.) So, under that reading, CS outside the exceptional family is a
necessary condition for the conjunction of the two frozen dominating-edge leaves, and no
graph produced by Corollary 6(c) is in a diameter-2 leaf.

I did not examine the remaining clauses of the sibling leaf beyond Proposition 10 below,
whose derivations do not use the diameter clause.

### Proposition 10 (leaf clauses read at a gap RC-pair; which clauses were verified)

Clause labels: the negated conjuncts of the leaf's Lean statement in order, N1 "∃ u, ∀ x y
x′ y′ …" (pure degree class), N2 "∃ u v, … ∀ T … ∀ g ∃ h" (unique copy, factorising), N3
"∃ u, ∀ j" (level half-pure), N4 "(∃ d, ∀ x, deg = d ∨ d + 1) ∧ …" (narrow two-card), N5
"∃ u v, … degree mismatch … ncard <" (asymmetric pointed pair), N6 "∃ u v, … ∃ κ …" (switch),
N7 "∃ a b : ℤ" , N8 "∃ u v w" (triple window), N9 "∃ u v, ∀ K" (phantom), N10 "∀ D" (mate),
N11 "∀ w … ∃ a b" (walk rank), N12 "∃ x, ∀ w … δ = 0", N13 "∃ τ" (H1 involution).
A graph of the leaf makes each of N1–N13 false.

Let G = G(A, C, ε) have a gap RC-pair {x, y}, Γ = Aut(J), S = Γ_C, A = aC, Ω = Γ·C. Let U be
"{x, y} is the only pair whose deletion leaves a graph isomorphic to J". Read at
(u, v) = (x, y) or (y, x):
- **N1 at u = x** is true iff there are no p, p′ ∈ {x, y} and w, w′ ∈ W with
  G − p − w ≅ G − p′ − w′ and [p ~ w] ≠ [p′ ~ w′] (pairs involving both special vertices
  cannot clash with other pairs: edge count and gap). A clash needs deg w − deg w′ = ±1.
- **N2** is true iff U and Γ = Γ_A Γ_C.
- **N4** is false for every graph with a gap pair and n ≥ 3.
- **N5** is not witnessed by (x, y): it needs deg u ≠ deg v.
- **N6** is true iff U and 1_A + 1_C is Γ-invariant. (The second set of the clause is
  {(x, y), (y, x)}; the first set is the other ordered pairs with G − {p_1, p_2} ≅ J, of even
  size, so "<" means it is empty.)
- **N9** is true if every B ∈ Ω for which G(B, C, ε) has the multiset of (degree,
  neighbour-degree-sum) of G and the same number of pairs with two-deleted graph ≅ J
  satisfies G(B, C, ε) ≅ G (and only if, when U holds). Its hypotheses force K ≅ G(B, C, ε)
  with B ∈ Ω: a pointed card (K − p_1, p_2) ≅ (G − x, y) has deg p_1 = δ by the edge count and
  deg p_2 ∈ {δ − 1, δ, δ + 1}, so p_1, p_2 are the two degree-δ vertices of K; the count 2
  gives B ∈ Ω. So if N9 is false at (x, y), some B ∈ Ω has these data and G(B, C, ε) ≇ G.
So a leaf graph with a gap RC-pair has: a clash as in N1; [not U, or Γ ≠ Γ_AΓ_C and
1_A + 1_C not Γ-invariant]; and some B ∈ Ω with b ∉ SaS ∪ Sa⁻¹S and the local data of G.

**Instances.** The two graphs of r35 `referee_2.md` (J = 3·C5 and J = 3·co-P5, n = 17), which
satisfy the first three conjuncts and have a gap RC-pair, are **not in the leaf**: N9 is
true at (x, y). `check_relevance.py` Part D: of the 15 (resp. 6) sets B ∈ Ω, 2 (resp. 1)
give the local data of G, and all of those give G(B, C) ≅ G.

**Verified:** conjuncts 1–3 in general (Proposition 8); N1, N2, N4, N5, N6, N9 at the pair
(x, y) only, as translated above. **Not examined:** N3 (it is a stronger form of N1 at
u = x), N7, N8, N10–N13, and N1–N9 at other vertices or pairs. Whether the leaf contains any
graph with a gap pair and disconnected J is **undecided**; by Corollary 8a such graphs are
reconstructible on paper in any case.

### Theorem 11 (wider, leaf, conditional on r35 Theorem 10: a recognisable separating pair)

For an ordered pair (t, t′) let q(t, t′) = (k_1, k_2, c, r) (private neighbours of t, of t′,
common neighbours, common non-neighbours) and β(t, t′) the adjacency bit. Call {x, y}
**profile-isolated** if no ordered pair (t, t′) with {t, t′} ≠ {x, y} and β(t, t′) = β(x, y)
has q(t, t′) = q(x, y) + e_i − e_j or q(y, x) + e_i − e_j for unit vectors e_i, e_j (i = j
allowed). A gap pair is profile-isolated (deg t = k_1 + c + β).

Let n ≥ 8, let G satisfy the leaf's first three conjuncts, and let {x, y} be profile-isolated
with G − {x, y} (or its complement) disconnected. Then G is reconstructible. No degree
equality and no repeated card is assumed.

*Paper proof (depends on the sketch r35 Theorem 10(ii)).* Let H have the deck of G. By
Theorem 10(ii) the multiset of (β, q) over ordered pairs is the same in H. So H has exactly
one unordered pair {x′, y′} with the profile of {x, y}, and it is profile-isolated. Let S be
the set of (β(x, y), q(x, y) − e_j) and (β(x, y), q(y, x) − e_j). In a card G − z, z ∉ {x, y},
the pair {x, y} has its profile in S, and no other pair has (its profile in G would be
q(x, y) + e_i − e_j); in G − x and G − y no pair has. The same holds in H. So the cards at
{x, y} correspond to those at {x′, y′}, every other card isomorphism maps {x, y} to {x′, y′},
and the swap-coloured graphs 𝔍_G = (G − x − y; {A, C}) and 𝔍_H have equal decks, with the same
bit. By Lemma 2 and Proposition 8 their component swap classes agree and all but one are
one-element classes, so 𝔍_H ≅ 𝔍_G and H ≅ G. For the complement use Gᶜ (profile isolation is
complement-invariant: (β; k_1, k_2, c, r) ↦ (1 − β; k_2, k_1, r, c)). ∎

This is what Theorem 10 buys in the leaf: marking without a degree gap. It does not bring CS
back, by Corollary 8b.

### Theorem 13 (the pinned form: the chirality statement that the leaf does not exclude)

**Setting.** X = {x, y} ∪ S is **degree-marked** in G: deg x = deg y = δ; the degrees of the
vertices of S are pairwise at distance ≥ 2; every degree of a vertex of X is at distance ≥ 2
from every degree of a vertex of W = V − X, and deg s is at distance ≥ 2 from δ for s ∈ S.
Assume N(x) ∩ S = N(y) ∩ S (if not, x and y are told apart by S, everything is ordered, and
Remark 7a reconstructs G when G − X is disconnected). A **pinned type** is the isomorphism
class of a connected graph K with an ordered pair (A, C) and one further class P_s per
s ∈ S; isomorphisms keep every class; the bar exchanges A and C and keeps the pins. For
G − X = K_1 ⊔ K_2 let t_i be the pinned type of K_i with A_i = N(x) ∩ K_i, C_i = N(y) ∩ K_i,
P_s = N(s) ∩ K_i, and t_i^{−s} the type with the pin of s forgotten. Chiral, Kelly-achiral
and in-orbit are read with pinned types (the group is Aut(K_i; pins)). G^hs exchanges A_2
and C_2.

**Statement.** Let |W| ≥ 3. (a) Every graph hypomorphic to G is isomorphic to G or G^hs.
(b) G is **not** reconstructible iff
1. t_1 and t_2 are chiral and Kelly-achiral,
2. t_1 or t_2 is in-orbit, and
3. for every s ∈ S, t_1^{−s} or t_2^{−s} is achiral.
With S = ∅ this is Theorem 5. With three or more components G is reconstructible
(Theorem 7 with pinned types).

*Paper proof.* Lemmas 2 and 3, Theorems 4 and 7 use only sizes, components and an involution
on types, so they hold for pinned types. Lemma 1 for X: a hypomorph H has the same degree
sequence, so a degree-marked X′ with the same degrees. Cards at vertices of W are those
whose edge deficit is not a special degree. In such a card each s ∈ S is the only vertex
with degree in {deg s − 1, deg s}, and x, y are the only two with degree in {δ − 1, δ}. So a
card isomorphism G − z → H − z′ maps s to s′ and {x, y} to {x′, y′}; hence G[X] ≅ H[X′] by the
marked bijection, and the pinned swap-coloured graphs 𝔍_G, 𝔍_H on W, W′ have equal decks.
Lemma 2 gives (a). For (b): W-cards agree iff both are Kelly-achiral or one is achiral
(Theorem 4). In G − x the vertices of S and y are still recognisable (same degree
argument), so the cards at x and y agree iff the one-coloured pinned classes do; as in
Theorem 5(c) this is "t_1 or t_2 in-orbit". In G − s the vertices of X − s are recognisable
and the pin of s is lost, both components are whole, so G − s ≅ G^hs − s iff
t_1^{−s} + t̄_2^{−s} ∈ {t_1^{−s} + t_2^{−s}, its bar}, iff t_1^{−s} or t_2^{−s} is achiral. The
card at s can only match the card at s (edge count). Conversely the listed isomorphisms
assemble a bijection of the decks. ∎

Condition 3 is new and strong: a pin that is not needed for the chirality of one of the two
components exposes the half-swap in its own card. In particular, with S = {s} one component
must be achiral as an unpinned bicoloured graph.

**Witness 13a (the leaf's first three conjuncts do not exclude the pinned configuration).**
`check_pinned_witness.py`: one hand-built graph on 20 vertices. K_1 = K_2 = the path
1 – 2 – … – 8; A_i = {1, 4, 6}, C_i = {8, 5, 3} (exchanged by the reversal); N(s_1) ∩ W =
(K_1 − {1, 4}) ∪ K_2; N(s_2) ∩ W = K_1 ∪ (K_2 − A_2); edges xy, s_1x, s_1y; no edges s_2x, s_2y,
s_1s_2. Output: G and Gᶜ connected, **both diameters 2**; degrees 8, 8, 16, 13 on x, y, s_1,
s_2 and 3, 4, 5 on W, so X is degree-marked; G − X has two components; both pinned components
chiral; K_1 becomes achiral exactly when s_1 is forgotten and K_2 exactly when s_2 is
forgotten (condition 3 holds); G^hs has the degree sequence of G and G^hs ≇ G. Exactly 2 of
the 20 cards of G and G^hs agree, the cards at s_1 and s_2. This is consistent with (b):
condition 3 holds, and the components (paths) are neither Kelly-achiral nor in-orbit.
**Witness 13b (one pin).** Same script, 19 vertices. K_1 = K_2 = the path 1 – … – 8;
A_1 = {1, 2, 3, 4, 6}, C_1 = {8, 7, 6, 5, 3} (exchanged by the reversal); A_2 = {1, 2, 3, 8},
C_2 = {4, 5, 6, 7}; N(s) ∩ W = W − {vertex 3 of K_1}; edge xy; s not adjacent to x, y. Output:
both diameters 2; degrees 10, 10, 15 on x, y, s and 3, 4, 5 on W; both pinned components
chiral; K_1 achiral once s is forgotten; G^hs ≇ G with the same degree sequence; exactly one
card in common, the card at s. (For |S| = 1 and two chiral components with |A_i| = |C_i| the
diameter clause forces s ≁ x, y and K_i − N(s) ⊆ A ∩ C; the witness satisfies both.)

So Proposition 8 has no analogue once |S| ≥ 1: with pins, a graph satisfying conjuncts 1–3 of
the leaf can carry a half-swap with two chiral components, and whether it is deck-visible is
exactly conditions 1–2, a chirality statement with pinned colours. The witnesses say
nothing about the negated clauses N1–N13 (not examined for them). By (a) and the card
counts they are reconstructible on paper.

**Unpinned CS says nothing about this class.** In the witness both components are achiral
as unpinned bicoloured graphs, so CS is vacuous for them, and by condition 3 this is the
typical situation. I tried to derive the pinned statement from CS by attaching a
recognisable gadget to every pinned vertex: the cards at gadget vertices show K whole with
one pin damaged, so the enlarged type is Kelly-achiral only if t is achiral after damaging
one pin; the reduction fails. A proof of CS that works for vertex-coloured K (pins as extra
colours kept by all maps) makes conditions 1–2 contradictory, hence closes the class of
Theorem 13, inside the leaf and outside.

### Lemma 12 (a true case of CS, found through the doubling; for the other two lines)

Let t = (K; A, C) be in-orbit, A = gC with g ∈ Aut(K), and Kelly-achiral. For w ∈ K let
c(w) be the isomorphism class of the **one-coloured** card (K − w; C − w). If membership in A
is constant on the classes of c (for instance if the one-coloured graph (K; C) has pairwise
non-isomorphic cards), then g exchanges A and C, so t is achiral.

Hence a CS counterexample has two vertices w ∈ A, w′ ∉ A with
(K − w; C − w) ≅ (K − w′; C − w′), i.e. removal-similar in (K; C); if the stabiliser of C in
Aut(K) is trivial (for instance Aut(K) of prime order), they are pseudo-similar in (K; C).
The same holds with the roles of A and C exchanged.

*Paper proof.* Kelly-achirality gives a bijection π and isomorphisms
φ_z : (K − z; A − z, C − z) → (K − πz; C − πz, A − πz). Forgetting one colour,
(K − z; C − z) ≅ (K − πz; A − πz), and g⁻¹ maps the latter onto (K − ρz; C − ρz) with
ρ = g⁻¹π. So c(ρz) = c(z). Sizes (|A| = |C|) give [z ∈ A] = [πz ∈ C] = [ρz ∈ g⁻¹C]. By the
hypothesis [z ∈ A] = [ρz ∈ A]. So [ρz ∈ A] = [ρz ∈ g⁻¹C] for all z, and ρ is onto:
A = g⁻¹C, i.e. gA = C, together with gC = A. ∎

This is the recognisable-neighbourhood mechanism of the checked step `pure_degree_class`,
read inside one component (I found it by asking what that step says about a doubled graph
D(t′, ε); the paper argument above is direct and does not depend on it). No symmetric
adjacency is used; the in-orbit hypothesis is used, so there is no conflict with the
Stockmeyer control below.

### Sanity tests (brief)

- **Tournaments.** `check_relevance.py` Part C: for Stockmeyer's T_k (construction as in
  `t1_stockmeyer_check.py`, UNVERIFIED against the paper), k = 2, 3, 4, the bicoloured
  tournament (T_k; Odd, Even) has all 2^k ordered-coloured cards in common with
  (T_k; Even, Odd) and no exchanging automorphism. So the tournament analogue of **CS₀**
  fails, and this is the mechanism of B_k, C_k (one new vertex beating Odd, resp. Even).
  It is **not** a counterexample to the analogue of CS: C is the complement of A, so
  in-orbit would be achiral; and T_k is rigid for k ≤ 4 (Part C), so T_k carries no
  in-orbit pair with A ≠ C at all. Consequence for the other lines: a proof of CS that uses
  neither the hypothesis A ∈ Aut(K)·C nor symmetric adjacency also proves the tournament
  CS₀ and is wrong.
- **Why a graph needs two pieces.** For a tournament the arc between x and y orients a
  single chiral piece (r35 Claim 2). For a graph G(A, C) = G(C, A), so a deck-invisible
  orientation needs two chiral pieces, and by Theorem 4 each of them must be Kelly-achiral
  on its own.
- **3-uniform hypergraphs.** Lemma 1 fails as stated (a deletion lowers a degree by more
  than 1); Lemmas 2–3 and Theorem 4 hold. I did not test Kocay's pairs against CS.
- Control of the modelling (Part B): the r35 component (K; {t_1}, {t_0}), |K| = 12, is chiral
  with 0 of 12 ordered-coloured cards in common with its reversal; t ⊔ t and t ⊔ t̄ have 0 of
  24 swap-coloured cards in common, as Theorem 4 predicts for a Kelly-chiral t.

## 4. Outcome

**Proof under stated hypotheses (on paper), plus a negative relevance result.**

1. Task 1 has a complete paper argument (sketch, unreviewed): Theorem 5. In the degree-gap class with two components the
   only possible second reconstruction is the half-swap, and it exists iff both components
   are chiral and Kelly-achiral and one is in-orbit (both, with a repeated card). The
   equivalence with CS is per graph, not "CS for one component": one good component suffices
   for reconstructibility. Class level: CS ⟹ 𝒢_2 reconstructible; conversely a CS
   counterexample outside the exceptional family of Corollary 6(c) gives a counterexample to
   the reconstruction conjecture on 2|K| + 2 vertices.
2. Task 2. Classes closed, all at sketch level:
   - unconditionally: 𝒢_m for m ≥ 3 (Theorem 7); 𝒢_2 with one component achiral, regular,
     card-rigid somewhere or with disconnected complement (Theorem 5, Remark 6f);
   - by CS: all of 𝒢_2 = {G : G has two vertices of equal degree δ, no other vertex of degree
     δ − 1, δ, δ + 1, and their deletion leaves exactly two components}, and its complement
     class;
   - by CS for odd |Aut(K)|: the graphs of 𝒢_2 with an RC-pair and one component of odd
     automorphism group order, or with both of odd order;
   - **in the leaf: nothing is closed by CS** (Corollary 8b). What is closed there on paper,
     without CS: gap pair with G − {x, y} or its complement disconnected (Corollary 8a), and
     for n ≥ 8 a profile-isolated separating pair (Theorem 11, conditional on Theorem 10);
   - by **pinned CS** (CS for vertex-coloured K, Theorem 13): every graph with a
     degree-marked set X = {x, y} ∪ S whose deletion leaves exactly two components. This
     class is not excluded by the leaf's first three conjuncts (Witnesses 13a, 13b).
3. Task 3. The half-swap class with two chiral components is incompatible with the leaf's
   third conjunct (Proposition 8); it lives in the dominating-edge sibling branch
   (Proposition 9). Clauses verified and not verified: Proposition 10. The two referee
   instances are outside the leaf by the phantom clause N9.

4. On CS itself, two small true cases only: Remark 6f and Lemma 12 (membership in A
   readable from the one-coloured cards of (K; C)).

Not obtained: whether the leaf contains a graph with a gap pair and disconnected J; whether
the exceptional family of Corollary 6(c) can be removed; CS in general.

## 5. Continuation

1. **Re-target the round.** CS is a statement about the dominating-edge sibling leaf and
   about the reconstruction conjecture at large (Corollary 6), not about the diameter-2 leaf.
   The form that the leaf's first three conjuncts do not exclude is Theorem 13: a
   degree-marked set X = {x, y} ∪ S with |S| ≥ 1, pinned types, and the three conditions of
   Theorem 13(b). The statement to attack is **pinned CS**: for a connected graph K with
   pinned vertex classes, A in the orbit of C under the pin-preserving automorphisms, equal
   ordered-coloured decks of (K; pins; A, C) and (K; pins; C, A) imply a pin-preserving
   automorphism exchanging A and C. It implies CS (no pins) and is not implied by it.
   Pinned CS closes, on paper: every graph with a degree-marked X = {x, y} ∪ S whose deletion
   leaves exactly two components (Theorem 13), in the leaf and outside it. Open before
   investing: whether the negated clauses N1–N13 leave any such graph in the leaf
   (Witnesses 13a, 13b were tested against conjuncts 1–3 only), and whether marking by pair
   profiles (Theorem 11) can replace the degree gaps for X.
2. **Formal candidates (Lean-first again).** Corollary 8a is a finite Kelly-count argument on
   top of checked steps (`kelly_induced_count`, `connected_recognizable`): coloured Kelly
   lemma, Lemma 1, Lemma 2, Proposition 8. Proposition 8 alone is a short distance argument
   and a natural first compile. Theorem 7 and Lemma 3 are pure multiset algebra.
3. **For the CS lines.** Use Corollary 6(c) as a filter: any proposed CS counterexample with
   2|A| ≠ |K| is a claimed counterexample to the reconstruction conjecture on 2|K| + 2
   vertices and must have |K| ≥ 6. Use Remark 6f and the Stockmeyer control as the two
   boundary conditions on a proof.
