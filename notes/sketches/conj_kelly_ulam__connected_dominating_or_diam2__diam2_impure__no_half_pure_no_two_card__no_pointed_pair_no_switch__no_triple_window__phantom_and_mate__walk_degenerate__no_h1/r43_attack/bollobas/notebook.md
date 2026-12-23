# r43 line "bollobas": the deterministic content of "almost every graph is reconstructible", confronted with D2 and the leaf

Status: **sketch**. Paper arguments only; nothing here is checked, nothing was compiled, no
graph was enumerated or sampled. Lean-first is suspended for this round by the brief.

## 0. Outcome in five lines

1. The deterministic core of Müller 1976 / Bollobás 1990 / Chinn 1971 / Farhadian 2016 is a
   two-step scheme: **anchor** vertices across cards by Kelly counts of unique subgraphs, then
   **glue** two cards along the common part, the ambiguity being a twist in Aut(G − u − v).
2. Every hypothesis of that family that I could state is contained in the two checked classes
   `pure_degree_class` (PURE) and `unique_copy_gluing` (GLUE), including the "small unique rigid
   core" hypotheses of Müller / Spinoza–West type (Claim 8). The leaf negates both classes, so
   **no graph of the leaf satisfies any Bollobás property**; this is a paper implication, not a
   probability statement.
3. Two weakenings go beyond GLUE on paper: Theorem W (Claim 5: only twists that fix a set of
   further anchored vertices must factor) and the triangle filter (Claim 6). Theorem K (Claim 7)
   handles a unique core with repeated traces. D2 enters only as a filter on the twists
   (Claim 11), through the forced sets already in the root sketch t3.
4. Explicit obstruction: for three or more holes these arguments use no symmetric adjacency and
   hold for digraphs, so they cannot close a class whose tournament analogue contains
   Stockmeyer pairs; the only graph-specific steps are the edge-count closure at two holes and
   the bit law behind PURE, and the leaf negates exactly those classes.
5. Stopping point: the weakest statement of this family that would close the leaf ("some anchored
   pair has its twist in A_u·A_v", statement (M) in §6) is equivalent to G ≅ H. The line gives
   necessary conditions on a leaf member (§5) and no reduction of D2.

## 1. What I read

| Source | Read how | Used for |
|---|---|---|
| B. Bollobás, *Almost every graph has reconstruction number three*, J. Graph Theory 14 (1990) 1–4, doi:10.1002/jgt.3190140102 | **not read** (Wiley returned 403; the Memphis repository has only the one-line abstract "The paper contains a proof of the conjecture of Harary and Plantholt, stated in the title") | everything about its proof below is **secondary**, from the next three rows |
| A. Kostochka, D. West, *On reconstruction of graphs from the multiset of subgraphs obtained by deleting ℓ vertices*, arXiv:2004.05527, §8 | full text of §8 | Thm 8.1 (Chinn), Thm 8.2 (Bollobás: for almost every graph any three cards determine G), Lemma 8.3 (Müller), Thm 8.4 (Spinoza–West). Their account: Bollobás rebuilds G from G − u and G − v up to the bit [u ~ v] and reads that bit in a third card, "invoking the uniqueness of the graphs in D_{n−3}(G)"; they remark that uniqueness in D_{n−2} seems to suffice |
| J. Asilis, X. Chen, J. Hansen, S.-H. Teng, arXiv:2509.21516 | full text of §§1–3.1 | Fact 2.3 (a unique subgraph is carried by a hypomorphism), Lemma 3.1 (anchored pair + invariant trace ⇒ isomorphic), Cor. 3.2 (= Farhadian). Their statement of Bollobás's input: in G(n, p) all induced subgraphs on n − Θ(1) vertices are asymmetric and mutually non-isomorphic |
| V. Müller, *Probabilistic reconstruction from subgraphs*, Comment. Math. Univ. Carolinae 17(4) (1976) 709–719, dml.cz/dmlcz/105731 | full text (scan, poor OCR; formulas partly illegible) | Cor. 1: almost all graphs have all subgraphs on ≥ (n/2)(1+ε) vertices asymmetric and pairwise non-isomorphic; Cor. 2 asserts without proof that such graphs are determined by those subgraphs; p. 716: every graph has a symmetric induced subgraph on about n/2 + 1 vertices |
| A. Farhadian, *Reconstruction of graphs via asymmetry*, arXiv:1611.01609 | full text of §§3–4, Thm 4, Cor. 2 | anchors, shadow graph, Prop. 1, Thm 4 |
| arXiv:2611.32711, *A classification of trees without unique subgraphs* | introduction only | its description of Bollobás's core ("unique, asymmetric subgraph on n − 2 vertices") |
| Repo: `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2/t4.md` (L1–L7, A1–A3), `notes/literature/novelty_open_core_lemmas.md`, r35 `open_pair_orbits/notebook.md` Theorem 10, the leaf statement via `desk.py status` | full | notation and what is already checked |

Not read, cited only through the above: Chinn 1971 (LNM 186), Spinoza–West (J. Graph Theory
2019), Korshunov 1971, Myrvold, Stockmeyer 1977/1981, Kocay 1987. Statements about them are
**UNVERIFIED** unless a row above covers them.

## 2. Definitions

Graphs are finite and simple, n = |V| ≥ 3. A **hypomorphism** G → H is a bijection σ : V → V(H)
with isomorphisms f_x : G − x ≅ H − σx. For u ≠ v: S = V ∖ {u, v}, F = G[S], A = Aut(F),
N_u = N(u) ∩ S, A_u = stabiliser of N_u in A (t4 notation). For K ⊆ V the **trace** of y ∈ K
on S = V ∖ K is c(y) = N(y) ∩ S.

- **U_k**: any two induced subgraphs on n − k vertices that are isomorphic have the same vertex set.
- **A_k**: every induced subgraph on n − k vertices has trivial automorphism group.
- **B_k** = U_k ∧ A_k (Müller's and Bollobás's probabilistic input, for k up to (½ − ε)n, resp. Θ(1)).
- G[S] is **unique-copy** if G[T] ≅ G[S] implies T = S (Farhadian's "anchor").
- The ordered pair (u, w), u ≠ w, is **anchored** if f_u(w) = σ(w) for every hypomorphism from G
  to any graph. The unordered pair is anchored if both orders are.
- PURE, GLUE: the predicates of the checked steps `…__pure_degree_class` and
  `…__unique_copy_gluing` (GLUE: some unique-copy pair with A = A_u·A_v).

## 3. Claims and paper proofs

### Claim 1 (the hierarchy collapses downward)
For 2 ≤ k ≤ n − 1: U_k ⇒ U_{k−1} ∧ A_{k−1}. Hence B_k ⇒ B_{k−1}, and Chinn's hypothesis U_2
gives: all cards pairwise non-isomorphic and asymmetric, and Aut(G) = 1.

*Proof.* Let φ : G[W_1] → G[W_2] be an isomorphism with |W_i| = n − k + 1 ≥ 2. For every
w ∈ W_1 the restriction is an isomorphism G[W_1 − w] → G[W_2 − φw], so U_k gives
W_1 − w = W_2 − φ(w), so W_1 − w ⊆ W_2. Two different choices of w give W_1 ⊆ W_2, hence
W_1 = W_2 (equal size). Then W_1 − w = W_1 − φ(w) gives φ(w) = w for all w. So φ is the
identity: U_{k−1} and A_{k−1}. The last sentence: U_2 ⇒ B_1, and U_1 ⇒ A_0 by the same
argument with k = 1 (A_0 says Aut(G) = 1). ∎

### Claim 2 (Kelly anchoring; = t4 A1, Asilis et al. Fact 2.3)
If G − u − v is unique-copy, then {u, v} is anchored.

*Proof.* Let (σ, f) be a hypomorphism to H. By Kelly's lemma (checked `kelly_induced_count`,
n − 2 < n) H has exactly one (n − 2)-set inducing a copy of F. Both
V(H) ∖ {σu, f_u v} = f_u(S) and V(H) ∖ {σv, f_v u} = f_v(S) induce copies, so
{σu, f_u v} = {σv, f_v u}; since σu ≠ σv, f_u(v) = σv and f_v(u) = σu. ∎

### Claim 3 (anchoring is the whole problem)
(a) If for every pair u ≠ v there is w ∉ {u, v} with f_w(u) = σu and f_w(v) = σv, then σ is
an isomorphism G → H. (b) G is reconstructible iff every H with the same deck admits a
hypomorphism in which all ordered pairs satisfy f_u(w) = σ(w). (c) If (u, w) is anchored, then
every automorphism of the card G − u fixes w, and G − w ≅ G − w′ for no w′ ∉ {u, w}.

*Proof.* (a) f_w is an isomorphism on G − w, so [u ~ v] = [f_w u ~ f_w v] = [σu ~ σv].
(b) "If": by (a), n ≥ 3. "Only if": for an isomorphism ψ take σ = ψ, f_x = ψ|.
(c) Take H = G, σ = id, f_x = id. Replacing f_u by ρ ∈ Aut(G − u) is again a hypomorphism, so
ρ(w) = w. If κ : G − w ≅ G − w′ with w′ ∉ {u, w}, then σ′ = (w w′), f′_w = κ, f′_{w′} = κ⁻¹,
f′_x = id otherwise is a hypomorphism with f′_u(w) = w ≠ w′ = σ′(w). ∎

Consequence of (c): unconditional anchoring of all pairs needs B_1. Outside B_1 the method
has to work modulo card automorphisms and repeated cards; that is what the double cosets of
t4 L6 and the pointed-card clauses T, T+, W3 of the leaf chain do.

### Claim 4 (Chinn; Bollobás's three-card form)
(a) U_2 ⇒ G is reconstructible. (b) B_2 ⇒ any three cards determine G: if G′ is any graph with
distinct u′, v′, w′ and G′ − u′ ≅ G − u, G′ − v′ ≅ G − v, G′ − w′ ≅ G − w for distinct
u, v, w, then G′ ≅ G.

*Proof.* (a) By Claim 2 every pair is anchored; Claim 3(a).
(b) Let φ_u, φ_v, φ_w be the three card isomorphisms. For x ≠ u, y ≠ v, U_2 gives:
G − u − x ≅ G − v − y iff x = v and y = u. Transport: for a ≠ u′, b ≠ v′,
G′ − u′ − a ≅ G′ − v′ − b iff a = φ_u(v) and b = φ_v(u). The pair a = v′, b = u′ satisfies
the left side trivially, so φ_u(v) = v′ and φ_v(u) = u′. Likewise φ_w(u) = u′, φ_w(v) = v′.
Now φ_u|_S and φ_v|_S are two isomorphisms F → G′ − u′ − v′; by A_2 they are equal, call it
φ. The map φ ∪ {u ↦ u′, v ↦ v′} preserves adjacency inside S (φ), between v and S (φ_u),
between u and S (φ_v), and for the pair uv (φ_w). ∎

(b) uses U_2 ∧ A_2 only, as Kostochka–West suspected; whether Bollobás's own text needs the
(n − 3)-level is **UNVERIFIED** (primary not read). (a) needs no asymmetry and no edge count.

### Claim 5 (Theorem W: only the twists fixing further anchored vertices must factor)
Let u ≠ v be an anchored pair and W ⊆ S a set with (u, w) and (v, w) anchored for all w ∈ W
(for instance: G − u − v, G − u − w, G − v − w unique-copy). If every g ∈ Aut(G − u − v) that
fixes W pointwise lies in A_u·A_v, then G is reconstructible.

W = ∅ is the checked GLUE; W = S under U_2 is Chinn (the group is trivial); Farhadian's Thm 4
is A_u = A; Cor. 3.2 of Asilis et al. is A = 1.

*Proof.* Let (σ, f) be a hypomorphism to H, S_H = V(H) ∖ {σu, σv}. Since f_u(v) = σv and
f_v(u) = σu, both f_u|_S and f_v|_S are isomorphisms F → H[S_H], and
g := (f_v|_S)⁻¹ ∘ f_u|_S ∈ A. For w ∈ W, f_u(w) = σw = f_v(w), so g(w) = w. Write g = a·b
with a ∈ A_u, b ∈ A_v. Because f_u(v) = σv, N_H(σv) ∩ S_H = f_u(N_v). Because f_v(u) = σu,
N_H(σu) ∩ S_H = f_v(N_u) = f_u(g⁻¹N_u) = f_u(b⁻¹a⁻¹N_u) = f_u(b⁻¹N_u). Put ψ = f_u ∘ b⁻¹ on
S, ψ(u) = σu, ψ(v) = σv. Then ψ is an isomorphism F → H[S_H], ψ(N_u) = N_H(σu) ∩ S_H, and
ψ(N_v) = f_u(b⁻¹N_v) = f_u(N_v) = N_H(σv) ∩ S_H. So ψ preserves adjacency on every pair
except possibly uv, and e(G) = e(H) (checked `kelly_edge_count`) settles that pair. ∎

Remark (admissible twists, t4 L7). Only twists g for which N_u and g⁻¹N_u have the same
multiset of degrees in the card G − u can occur (the degrees of the neighbours of u are
determined by the card and the degree sequence), and symmetrically at v; so "every g" may be
replaced by "every admissible g".

### Claim 6 (triangle filter; no edge count)
Let u, v, w be pairwise anchored, S₃ = V ∖ {u, v, w}, F₃ = G[S₃], and B_x the stabiliser in
Aut(F₃) of N(x) ∩ S₃. For every hypomorphism, α := (f_v|_{S₃})⁻¹ f_u|_{S₃} lies in
B_w ∩ B_u·B_v, and H is isomorphic to G with N(u) ∩ S₃ replaced by α⁻¹(N(u) ∩ S₃). Hence if
B_w ∩ B_u·B_v ⊆ B_u·(B_v ∩ B_w), G is reconstructible. By Dedekind's law this holds when
B_u ≤ B_w or B_v ≤ B_w.

*Proof.* All three f_x map S₃ onto V(H) ∖ σ{u, v, w}. α extends to
f_v⁻¹f_u ∈ Aut(G − u − v), which fixes w, so α ∈ B_w; likewise α_{vw} ∈ B_u, α_{uw} ∈ B_v, and
α_{uw} = α_{vw}α, so α = α_{vw}⁻¹α_{uw} ∈ B_u·B_v. Pull H back along f_u on V − u and
u ↦ σu: on V − u it is G − u; [σu ~ σv] = [u ~ v] and [σu ~ σw] = [u ~ w] are read in the
cards at w and v; N_H(σu) ∩ f_u(S₃) = f_v(N_u ∩ S₃) = f_u α⁻¹(N_u ∩ S₃). If α = βγ with
β ∈ B_u, γ ∈ B_v ∩ B_w, then α⁻¹N_u = γ⁻¹N_u and γ (identity on u, v, w) maps the pulled-back
graph onto G. ∎

### Claim 7 (Theorem K: a unique core with invariant traces)
Let K ⊆ V, k = |K| ≥ 2, S = V ∖ K, F = G[S]. Assume (U) F is unique-copy in G; (S) every
automorphism of F fixes every trace c(y), y ∈ K, setwise. Then for every hypomorphism
(σ, f) to H with unique copy F_H = H[S_H], K_H = V(H) ∖ S_H: σ(K) = K_H, f_x(S) = S_H for
x ∈ K, and with θ := f_{x₀}|_S and c_H(y′) := θ⁻¹(N_H(y′) ∩ S_H) each f_x, x ∈ K, restricts to
a trace-preserving isomorphism (G[K] − x, c) → (H[K_H] − σx, c_H). Consequently G is
reconstructible if (C) k = 2, or the trace-coloured graph (G[K], c) is determined by its deck
of trace-coloured cards. (C) holds when (D) the traces are pairwise distinct and k ≥ 3, and
for every colouring when k = 3.

*Proof.* Kelly's lemma gives H exactly one copy of F. A card G − x contains a copy of F iff
x ∈ K (a copy in a card is a copy in G); the same in H; so σ(K) = K_H and f_x(S) = S_H.
f_x|_S = θα_x with α_x ∈ Aut(F). For y ∈ K − x:
N_H(f_x y) ∩ S_H = f_x(c(y)) = θα_x(c(y)) = θ(c(y)) by (S), so c_H(f_x y) = c(y). This is the
statement about coloured cards. If ψ : (G[K], c) → (H[K_H], c_H) is a colour-preserving
isomorphism, θ ∪ ψ is an isomorphism G → H: inside S by θ, between K and S because
c_H(ψy) = c(y), inside K by ψ. For k = 2 the coloured decks give a colour-preserving bijection
ψ and e(G) = e(H) gives the one pair. Under (D), k ≥ 3: summing the card equalities over x
shows (k − 1)·{c_H} = (k − 1)·{c} as multisets, so the colours of H are distinct, ψ(y) := the
vertex of K_H coloured c(y) satisfies f_x(y) = ψ(y) for all x ≠ y, and a pair y, y′ ∈ K is
read in a card at a third x ∈ K. For k = 3 with a repeated colour: the card at the vertex of
the odd colour shows the pair of equal colour, the other two cards show how many of the two
equal-coloured vertices the odd one is adjacent to, and the two possibilities with one
adjacency are colour-isomorphic; with all colours equal it is reconstruction of 3-vertex
graphs. ∎

Prior art: Farhadian's Prop. 1 ("G is reconstructible if the shadow graph G/H on an anchor H
with ≤ n − 3 vertices is reconstructible") is this statement without hypothesis (S); as
written there the cards identify the anchor only up to Aut(H), which (S) repairs. Corollary
(module form): if K is a module of G with |K| = 3, G − K is unique-copy and Aut(G − K) fixes
N(K) ∖ K, then G is reconstructible.

### Claim 8 (a separating rigid unique core of any size is already GLUE)
If K with k ≥ 2 satisfies (U), (S) and (for k ≥ 3) (D), then every pair a, b ∈ K has
G − a − b unique-copy and Aut(G − a − b) = A_a = A_b. So G satisfies GLUE.

*Proof.* k = 2 is the definition. Let k ≥ 3, F′ = G − a − b, φ : F′ → G[T] an isomorphism.
φ(S) induces a copy of F, so φ(S) = S and φ|_S ∈ Aut(F) preserves all traces. For
y ∈ K ∖ {a, b}: φ(y) ∈ K and c(φy) = φ(c(y)) = c(y), so φ(y) = y by (D). Hence T = V ∖ {a, b},
and for T = V ∖ {a, b} every automorphism φ of F′ fixes K ∖ {a, b} pointwise and preserves
c(a), c(b), hence N(a) ∩ V(F′) and N(b) ∩ V(F′). ∎

So for the full deck the Müller / Spinoza–West hypotheses at any level k ≥ 2 (B_k, or one
unique rigid separating core) give nothing beyond the checked GLUE; only Theorem K with
repeated traces and Claims 5–6 leave it.

### Claim 9 (Müller's symmetric subgraph, in the notation of r35)
For x ≠ y let D(x, y) = (N(x) △ N(y)) ∖ {x, y}. Then G − D(x, y) has the automorphism
exchanging x and y. So A_k fails for every k ≥ min |D(x, y)| (with k ≤ n − 2), and A_2 fails
as soon as some pair has |D(x, y)| ≤ 2.

*Proof.* Every z ∉ D(x, y) ∪ {x, y} is adjacent to both or to neither. ∎
(Müller p. 716 states the n/2-version. In the leaf class the multiset of (|D|, codegree) is a
deck invariant for n ≥ 8 when G is twin-free, r35 Theorem 10(iii), sketch.)

## 4. Where symmetric adjacency is used; tournaments, hypergraphs; "almost all"

- **Symmetric 0/1 adjacency** enters my claims only through e(G) = e(H) deciding the single
  pair uv at two holes (Claim 5, Claim 7 with k = 2). Claims 1–3, 4, 6, 7 (k ≥ 3), 8, 9 are
  Kelly counting plus group theory and hold verbatim for digraphs with traces
  (in-neighbours, out-neighbours). In the leaf chain the graph-specific input is the bit law
  e(G − x − y) = e − deg x − deg y + [x ~ y] behind PURE and half-purity (t4 L2).
- **Tournaments.** The arc count is constant, so the two-hole closure fails: an anchored pair
  with trivial twist determines everything except the direction of uv. I recall that
  Stockmeyer's pairs on 2^k + 2 vertices differ in exactly such an arc between two added
  vertices (**UNVERIFIED**, from memory; a web search did not confirm it). For three or more
  holes the claims hold for tournaments, so Stockmeyer's tournaments have no pairwise
  anchored triple passing Claim 6 and no core as in Claim 7 with k ≥ 3: they escape by
  violating the hypotheses, not the proofs.
- **3-uniform hypergraphs (Kocay).** A card at u or v does not show the up to n − 2 edges
  through both, so two holes never suffice; the trace of a vertex is a link (a graph on S) and
  an edge inside K needs a card at a fourth vertex of K. The analogues of Claims 6–7 need
  k ≥ 4 and invariance of the links and of the traces of pairs; I did not write them out.
  Kocay's pairs must fail (U) or the group condition.
- **Not only "almost all".** Every claim is an implication about one graph with decidable
  hypotheses. The probabilistic papers supply only that B_k holds with probability → 1. The
  classes contain non-generic graphs: every regular graph is PURE (Petersen: both diameters 2,
  vertex-transitive, no unique-copy subgraph at any level), GLUE admits non-trivial
  Aut(G − u − v). Conversely the leaf lies entirely outside the generic set (Claim 10).

## 5. Confrontation with D2 and the leaf's negated clauses

**Claim 10.** Let G be in the leaf class. Then:
1. U_2 fails, hence B_k fails for all k ≥ 2, at every degree: for every degree a there are
   x, x′ of degree a and y, y′ with G − x − y ≅ G − x′ − y′, x ~ y, x′ ≁ y′,
   deg y = deg y′ + 1.
2. Every vertex u has a neighbour y₁ and a non-neighbour y₀ with deg y₁ = deg y₀ + 1 such that
   neither G − u − y₁ nor G − u − y₀ is unique-copy. So no vertex has all its two-deleted
   subgraphs unique (the stronger form of Chinn's theorem, as reported by Farhadian §6).
3. Every pair u ≠ v: G − u − v is repeated, or it is unique-copy and some automorphism of it
   moves N_u and some automorphism moves N_v (indeed A ≠ A_u·A_v). In particular no unique-copy
   two-deleted subgraph is asymmetric; and if A_2 holds, **every** two-deleted subgraph is
   repeated.
4. For every unique-copy induced subgraph F = G[S] with |S| ≤ n − 3: some automorphism of F
   moves a trace, or two vertices outside S have the same trace on S.

*Proof.* 1: U_2 makes equal types equal pairs, so U_2 ⇒ PURE; the leaf has ¬PURE; the degree
relation is the bit law. 2: unfold the negation of the half-purity clause (third conjunct of
the Lean statement): for every u there is j with a neighbour of degree j + 1 and a
non-neighbour of degree j that are both not forced; "not forced" exhibits a second pair of the
same type and the other adjacency. 3: negation of GLUE; if A_u = A then A = A_u·A_v. 4: Claim
8 and ¬GLUE. ∎

| Property | Source | Status in the leaf |
|---|---|---|
| U_2 (two-deleted subgraphs pairwise non-isomorphic) | Chinn | fails at every vertex and every degree (10.1, 10.2) |
| B_2, B_3, B_k | Bollobás, Müller | fail (10.1) |
| unique asymmetric (n − 2)-subgraph | Farhadian, Asilis et al. | fails (10.3) |
| unique rigid separating core, any order | Müller Cor. 2 / Spinoza–West type | fails (10.4) |
| U_1, A_1 (cards distinct, cards asymmetric), Aut(G) = 1 | consequences of U_2 | **not decided** by the clauses; `notes/open_core.md` records the same ("unclear how much of D-noH1 has a repeated card") |
| A_2 | Bollobás's input | not decided; if it holds, no two-deleted subgraph is unique (10.3) |
| Theorem W, triangle filter, Theorem K with repeated traces | this notebook | not negated by any clause; no member of the leaf is known to satisfy them |

**The clauses imply none of the positive properties.** The diameter hypothesis is used by no
claim of §3: anchoring and gluing do not see distances. D2 gives 2-connectedness of G and Ḡ
(t2 S1, S2, sketch), the profile invariants of r35 Theorem 10 (sums over all pairs, which
anchor nothing), and one thing that does bite, as a **filter** on twists (Claim 11).

### Claim 11 (where D2 enters the Bollobás scheme: Theorem W with a diameter filter)
Bollobás's first step, "find the missing vertex's neighbours inside the card", has a
diameter-2 form. I re-derived it independently and then found it in the root sketch t3
(D1–D4), so it is not new: (i) both diameters ≤ 2 is recognizable (t3 D1, D2: binomial moments
of the codegree distribution are Kelly sums); (ii) if y ~ x and some t ∉ {x, y}, t ≁ y, has x
as its only common neighbour with y, then f_x(y) ~ σx for every hypomorphism (in the card y
has a vertex at distance ≥ 3, so does f_x(y) in H − σx, and diam H ≤ 2 forces the missing
middle vertex to be σx); dually for a neighbour t of y whose only common non-neighbour with y
is x. These are t3's forced sets F⁺(x) ⊆ N(x), F⁻(x) ∩ N(x) = ∅, and with the level counts
they give t3's (★₂) and D5.

Combined with Claim 5: **let G have both diameters ≤ 2, u, v anchored, W as in Claim 5. For
g ∈ Aut(G − u − v) let G^g be G with N(u) ∩ S replaced by g⁻¹(N(u) ∩ S). If every g fixing W
pointwise for which G^g has both diameters ≤ 2 and N_u, g⁻¹N_u have the same multiset of
degrees in G − u lies in A_u·A_v, then G is reconstructible.**

*Proof.* In the proof of Claim 5, pulling H back along f_u on S and u ↦ σu, v ↦ σv gives
H ≅ G^g (the pair uv by the edge count). H has both diameters ≤ 2 by (i), and the degree
condition is Lemma B at u. So the twist g of any hypomorphism passes the filter, and the rest
of the proof of Claim 5 applies. ∎

The same proof admits any deck invariant as a further filter on G^g (pair profile of r35
Theorem 10, characteristic polynomial); the weakest such filter is "G^g has the deck of G",
which is (M) of §6 again. (★₂) and D5 are paper classes of t3; they are not among the clauses
of the leaf's Lean statement, so they are necessary conditions on a counterexample without
being checked hypotheses.

**What a D2 graph violating the properties looks like** (hand-built, no search):
- C₅ with one vertex doubled (a, a′ non-adjacent twins on the cycle a b c d e): both diameters
  are 2 (checked by hand, n = 6); G − a ≅ G − a′ ≅ C₅ and every other card keeps the twin
  swap, so U_1, A_1, U_2, A_2 all fail; D(a, a′) = ∅.
- Petersen: D2, regular, so PURE holds although no proper induced subgraph is unique-copy.
- The leaf members recorded in t4 §8 (n = 8, 12, 16, self-complementary with degrees
  n/2 − 1, n/2; found there by search, not re-examined here) are of type 10.1: an
  edge / non-edge collision of two-deleted subgraphs in each of the two degree classes.

**The theorem asked for.** A graph G with both diameters ≤ 2 is reconstructible if one of
(i) PURE [checked], (ii) GLUE [checked], (iii) Claim 11 (Theorem W with the diameter and
degree filter) for some anchored u, v and W, (iv) Claim 6 for some pairwise anchored triple,
(v) Theorem K with k = 3, or with (C), (vi) t3's (★₂) or D5 at some vertex. (iii)–(vi) are
sketches; only (iii) and (vi) use D2. **Exact residue of (i)–(vi) inside D2:** graphs in which
10.1–10.4 hold, every anchored pair u, v has a twist outside A_u·A_v that fixes every vertex
anchored to both, keeps both diameters ≤ 2 and keeps the neighbour degrees at u, every pairwise
anchored triple violates the inclusion of Claim 6, every unique-copy core has a moved trace or
a non-reconstructible trace-coloured hole graph, and every card has a second feasible
neighbourhood not in the card-automorphism orbit of the true one (t3 D5). Graphs
with no anchored pair at all (for example A_2 graphs of the leaf, 10.3, as far as A1 goes) are
in the residue untouched.

## 6. Stopping point

The family of statements "some anchored pair has its twist in A_u·A_v" is the end of this
line. Put, for G in the leaf class and H with the same deck:

> (M) there are u ≠ v and a hypomorphism (σ, f) with f_u(v) = σv, f_v(u) = σu and
> (f_v|_S)⁻¹ f_u|_S ∈ A_u·A_v.

(M) ⇔ G ≅ H: "⇒" is the proof of Claim 5, "⇐" takes σ = ψ, f_x = ψ| for an isomorphism ψ
(twist = identity). So the weakest Bollobás-type condition is the leaf itself; conditions
(i)–(v) are the cases in which (M) is forced by counting. What is missing is any all-n source
of anchors for graphs with 10.1–10.4; Claim 3(c) limits unconditional anchors to pairs (u, w)
with w fixed by Aut(G − u) and the card at w unrepeated. Approaches tried and stalled within the budget: weakening the group
condition by further anchored vertices (Claims 5, 6: sound, but they need anchored pairs,
which 10.2/10.3 make scarce); small unique cores with large holes (Claims 7, 8: collapses
into GLUE when traces separate, and into coloured reconstruction of the hole graph when they
do not); identifying neighbours inside a card by distance ≥ 3 under D2 (sound, but it is t3
D3–D5, and it pins only the vertices where a codegree is tight); a D2-specific anchor from
degrees, two-walk sums and codegrees along
z = p_x(y) (gives only windows deg z − deg y ∈ {−1, 0, 1} and a two-walk window of width
about deg x; this is the content of A3 and of the leaf's window clauses, nothing new).

## 7. Continuation

- Do not weaken Bollobás-type hypotheses further: by §6 the limit is the leaf, and by §4 any
  step valid for three or more holes is valid for tournaments.
- If a formal by-product is wanted: Theorem W is the checked `unique_copy_gluing` proof with
  the quantifier over g restricted to automorphisms fixing W; Claim 8 is a short containment
  lemma. Neither narrows the core.
- The one question this line leaves that is not a restatement: does the leaf force a repeated
  two-deleted subgraph at **every** pair (10.3 under A_2), and if so, is the permutation
  τ = swap ∘ P⁻¹ ∘ swap ∘ P of ordered pairs (P(x, y) = (x, σ⁻¹f_x y)), which preserves the
  type of G − x − y and whose fixed points are the anchored pairs, forced to have a fixed
  point by the bit law? A fixed point alone does not finish (the twist remains), so this is
  recorded as a question, not as a route.
