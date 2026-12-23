# Round 43, line "minimal": structure of a minimal counterexample in D2

Status: **paper sketch**. Nothing here is checked and nothing is compiled in Lean. No leaf is
closed. Outcome type: a **precise stopping point** with (i) a negative answer to "does
minimality of order help" (Claim 5), (ii) the list of what the degree-type clauses give
(Claims 1–4), (iii) one conditional structure theorem for the "codegree is a function of the
degrees" case (Theorem E, Claim 7) and (iv) one complete paper argument for a hand-built
infinite family, strongly regular graphs minus a vertex (Proposition F, Claim 8), which
depends on the refereed sketch r35 Theorem 10. No enumeration or sampling was used.

## 1. What was read

- `CLAUDE.md` §1–3, `r43_attack/brief.md`, `notes/open_core.md`.
- The leaf's Lean statement (`python3 tools/desk.py status <D-noH1>`), read by hand, and the
  English statements (desk status) of: `pure_degree_class` (Lemma P), `level_half_pure`
  (Theorem D), `two_card_narrow` (N), `pointed_pair_symmetric` (T), `pointed_pair_asymmetric`
  (T+), `unique_switch` (U), `pointed_triple_window` (W3), `slice_determined` (PC+),
  `aligned_switch_kelly4` (BS4), `walk_degree_corank_one` (DWC1), `walk_rigid_apex` (WR).
  All are **checked** on the ledger; I read statements only, not their proofs.
- `r35_research/open_pair_orbits/notebook.md`, in full (Claims 1–9, Lemma T, Proposition 8,
  Theorem 10, Corollary 10a). Theorem 10 is a refereed sketch, **not checked**.
- `notes/literature/options_combinatorial.md` O1 (the repo's reading of Brignall, Georgiou,
  Waters, *Modular decomposition and the Reconstruction Conjecture*, arXiv:1112.1509,
  J. Comb. 3 (2012) 123–134). In this sitting I fetched the ar5iv HTML only through a machine
  summary (Thm 3.2 skeleton reconstructible; Thm 4.1, Cor 4.2, Cor 4.3; Ille's Thm 2.6:
  indecomposability is recognisable). **Secondary / not read line by line.**
- McKay (n ≤ 13) as cited in `CLAUDE.md` §2. Not re-read.
- Not read: Stockmeyer, Kocay primaries (used only through the r35 digest statements quoted
  in the r35 notebook). Everything said about them below is **UNVERIFIED** beyond that.

## 2. Definitions

- **D2**: diam(G) ≤ 2 and diam(Gᶜ) ≤ 2. Equivalently: every non-adjacent pair has a common
  neighbour and every adjacent pair has a common non-neighbour.
- (G, H) is a **counterexample pair**: G in D2, H hypomorphic to G, H not isomorphic to G.
  n = |V(G)|, e = e(G), Deg(G) = set of degree values, V_b = {t : deg t = b}.
- **Alignment at x**: for x in V(G) put F = G − x, N = N_G(x), d = |N|. H has a vertex x' with
  an isomorphism ι : H − x' → F. Put N' = ι(N_H(x')) and H~ = F + N' (new vertex x joined to
  N'), so H~ ≅ H, G = F + N, and G, H~ live on the same vertex set and agree off x.
  Δ = N △ N', Δ⁺ = N − N', Δ⁻ = N' − N, f = 1_N − 1_{N'} in {0, ±1}^{V(F)}.
  **Δ = ∅ for one alignment at one x iff G ≅ H**; so in a counterexample pair every alignment
  at every vertex has Δ ≠ ∅.
- **Level** L_j = {y in V(F) : deg_F y = j}. A vertex y in N has deg_G y = j + 1, a vertex
  outside N has deg_G y = j.
- **Pair profile** (r35 Thm 10): the multiset over ordered pairs (t, t'), t ≠ t', of
  (adj, deg t, deg t', codeg(t, t')).
- **DSR** ("codegree is a function of the degrees"): there are partial functions φ_1, φ_0
  with codeg(t, t') = φ_β(deg t, deg t') for every pair, β = [t ~ t']. Strongly regular
  graphs are the regular DSR graphs.

## 3. Claims

### Claim 1 (the two degree-type clauses, decoded)

Read from the Lean statement. For a graph G in the leaf class (hence for every
non-reconstructible graph, because both classes are checked):

- (¬P) for every degree value d there are ordered pairs (x, y), (x', y') of distinct vertices
  with deg x = deg x' = d, G − x − y ≅ G − x' − y', x ~ y and x' ≁ y'.
- (¬D) for every vertex u there is j with: a neighbour y of u, deg y = j + 1, and a pair
  (x', y'), deg x' = deg u, x' ≁ y', G − x' − y' ≅ G − u − y; **and** a non-neighbour
  y* ≠ u of u, deg y* = j, and a pair (x'', y''), deg x'' = deg u, x'' ~ y'',
  G − x'' − y'' ≅ G − u − y*.

In (¬P), comparing edge counts of the common 2-card gives deg y = deg y' + 1.

### Claim 2 (typed pair census; every graph, n ≥ 3)

For a graph type J on n − 2 vertices, integers a, b and a bit ε let
N_J(a, b; ε) = #{(x, y) : x ≠ y, G − x − y ≅ J, deg x = a, deg y = b, [x ~ y] = ε}.
**N_J(a, b; ε) is a function of the deck.**

*Proof.* Put s = e − e(J). A pair counted has a + b − ε = s. Let p_a = N_J(a, s + 1 − a; 1)
and q_a = N_J(a, s − a; 0). Swapping the pair keeps J and the adjacency bit, so
p_a = p_{s+1−a} and q_a = q_{s−a}. K_a := p_a + q_a is the number of (card C with e − a
edges, vertex y of C with C − y ≅ J), a function of the deck. Then
p_{a−1} = K_{a−1} − q_{a−1} = K_{a−1} − q_{s+1−a} = K_{a−1} − K_{s+1−a} + p_{s+1−a}
= K_{a−1} − K_{s+1−a} + p_a. Since p_a = 0 for a ≥ n, downward induction gives every p_a,
then q_a = K_a − p_a. QED.

This is the invariant behind Lemma P and Theorem D (I did not open their proofs; the checked
statements match it). In alignment form: summed over all x of one degree d, the sets N and N'
meet every class {y : F − y ≅ J} equally often. For a single x this holds only when d is a
unique degree.

**Symmetric adjacency is used twice here**: the swap keeps the adjacency bit, and the degree
of the deleted vertex is read from the card (e − e(C)). Tournaments escape at both: the swap
turns x → y into y ← x, and every card of a tournament has the same number of arcs, so the
score of the deleted vertex is not a function of its card.

### Claim 3 (the hypomorph is again in D2, with the same profile; n ≥ 8)

If G is in D2, n ≥ 8 and H is hypomorphic to G, then H is in D2 and H has the pair profile of
G. In particular Deg, the number of twin pairs of each degree and adjacency, and the DSR
property with the same φ pass from G to H.

*Proof.* r35 Corollary 10a gives the profile. A graph is in D2 iff its profile has no
element (0, ·, ·, 0) and no element (1, a, b, c) with a + b − c = n (an adjacent pair has
a + b − c − 2 vertices adjacent to one of the two, out of n − 2). DSR with φ is the statement
that the profile has at most one codegree for each (β, a, b). QED (relative to Theorem 10).

### Claim 4 (what the clauses give on degrees: the complete list I can prove)

Let G be a non-reconstructible graph in D2 (so n ≥ 14 by McKay, cited).

- (a) 2 ≤ δ(G) and Δ(G) ≤ n − 3. (D2 only: a vertex of degree n − 1 is isolated in Gᶜ; if x
  has the single non-neighbour z, an edge xy needs a common non-neighbour, which can only be
  z, so z is isolated in G. Complement for δ.)
- (b) Deg(G) contains two consecutive integers. More exactly, for every d in Deg(G) there is
  b with b, b − 1 in Deg(G), an edge between V_d and V_b, a non-edge between V_d and V_{b−1},
  and isomorphic 2-cards at the two pairs. (¬P and Claim 1.)
- (c) For every vertex u there is j such that u has a neighbour of degree j + 1 and a
  non-neighbour of degree j. (¬D.) So no vertex is degree-separated, and Δ meets, at every
  alignment, at least one level in both a neighbour and a non-neighbour (r35 Claim 5
  balance).
- (d) |Deg(G)| ≤ n − 2: by ¬DWC1 the integer vectors summing to zero on every degree class
  have rank at least 2, and that rank is at most n − |Deg(G)|.
- (e) Twin census and D2 transfer to H (Claim 3).

**What I could not prove, and why.** No clause I can read forces more than two degree values,
bounds the number of degree values from above beyond (d), or relates codegrees to degrees.
Every degree-type clause is of the form "for every vertex (or degree value, or pair) there
**exists** an ambiguous witness". Existence of one ambiguous level per vertex is compatible
with any spread of the remaining degrees. I found no derivation of "almost strongly regular",
and no proof that it is underivable either: the clauses are equivalent to
non-reconstructibility inside D2 (round 42), so a non-implication proof would need a
counterexample pair. **Answer to question (1): not obtained; the provable content is (a)–(e).**

### Claim 5 (when minimality of order helps: only through a hypomorphy-preserving reduction)

**Statement.** Let (G, H) be a counterexample pair of least order n. Minimality yields a
conclusion only if one has an operation Φ on graphs with: (Φ1) |Φ(G)| < n and Φ(G) in D2;
(Φ2) G hypomorphic to H implies Φ(G) hypomorphic to Φ(H); (Φ3) Φ(G) ≅ Φ(H) implies G ≅ H
(or implies a property contradicting a clause). Then Φ(G) ≅ Φ(H) and (Φ3) applies. Nothing
else in "least order" is usable: the smaller graphs that the deck exhibits are the cards and
the k-vertex induced subgraphs, and for those the deck already gives **isomorphism** card by
card (after relabelling H so that the hypomorphism is the identity) and **equal counts**
(Kelly), which is more than reconstructibility of each of them would give.

*Audit of candidate Φ* (each fails one condition; none found that passes all three):
- Φ = a card G − v: (Φ2) holds trivially with isomorphism, (Φ3) is the conjecture.
- Φ = k-deck statements (Kelly for k-decks; Manvel / Taylor degree-list results as read in
  r35 §5; Nýdl's k-deck papers were **not read**): they compare G with H at the level of counts. Reconstructibility of a smaller graph
  S says S is determined by **its own** deck; s(S, G) = s(S, H) holds anyway. No use.
- Φ = delete one vertex of a twin pair: (Φ2) needs "the same card type is repeated at a twin
  pair in H", which is r35's open same-type transfer; and (Φ3) is reconstruction of the
  pointed graph (F, v), which is not implied by reconstruction of F.
- Φ = quotient by a module (skeleton): BGW Thm 3.2 gives Skel(G) ≅ Skel(H) outright, without
  minimality; the remaining gluing problem is their open case (hereditary orbits, |K| = n − 1)
  and does not lower the order.
- Φ = complement: preserves order.
- Upward operations (disjoint union or join with a fixed graph, lexicographic doubling) do
  not preserve hypomorphy: the cards that delete a vertex of the added part contain all of G.

- Φ = the subgraph induced on a module W (this is the one place where a stronger reading of
  "minimal" would matter: if G has least order among **all** non-reconstructible graphs, then
  G[W] is reconstructible whether or not it is in D2). (Φ3) holds when the quotient and the
  other module contents are matched, but (Φ2), "G[W] and the corresponding H[W'] have the
  same deck", is the module-content transfer and is open in BGW's residual cases. It arises
  concretely in Theorem E: in the doubly impure pattern of (E3) where N follows N(t) on every
  class, W = Δ ∪ {x} is a module of G and of H~, with contents F[Δ] + (x joined to Δ⁺) and
  F[Δ] + (x joined to Δ⁻), both of order |Δ| + 1 < n.

So **minimality contributes n ≥ 14 and nothing else that I can prove.** This is the known
reason the conjecture has no straightforward induction; it is stated here so the route is
not reopened without a concrete Φ.

### Claim 6 (Theorem R: at a vertex of unique degree the codegree row is a deck invariant)

Let G be in D2, n ≥ 8, and let x be the only vertex of degree d. Then for every alignment at
x the multisets
M(N) = {(1_N(y), deg_F y, |N ∩ N_F(y)|) : y in V(F)} and M(N') are equal, and N, N' meet every
class {y : F − y ≅ J} in the same number of vertices.

*Proof.* H~ has the degree sequence of G, and deg_{H~} x = |N'| = e − e(F) = d, so x is the
only vertex of degree d in H~ too. The ordered pairs of the profile with first degree d are
then exactly the pairs (x, y) in both graphs, with values
(1_N(y), d, deg_F y + 1_N(y), |N ∩ N_F(y)|) and the same with N'. Claim 3 gives equality.
The second statement is Claim 2 with a = d. QED (relative to Theorem 10).

Without uniqueness the same holds summed over V_d. A localised version (the row of x is a
function of the card G − x and the deck) I could not prove: the factorial moments of the row
are counts of K_{1,1,k} through x with x at an apex, and Kelly gives only apex plus leaf
positions together.

### Claim 7 (Theorem E: the DSR case)

Let n ≥ 8, G in D2 and DSR with functions φ_1, φ_0, and H hypomorphic to G. For every
alignment (x; F, N, N') with Δ ≠ ∅:

- (E1) H~ is DSR with the same φ.
- (E2) **Eigen-relation.** A_F f = Θ f, where Θ is diagonal with
  Θ_y = φ_1(d, j + 1) − φ_0(d, j) for y in L_j ∩ Δ (both values are realised there), and f
  sums to zero on every level.
- (E3) **Homogeneity.** For t in Δ ∩ L_j, b in Deg(G), β in {0, 1}, every vertex t' outside
  Δ ∪ {t} with deg_G t' = b and [t ~ t'] = β satisfies
  [t' in N] = σ_β(j, b) := φ_β(j + 1, b) − φ_β(j, b) in {0, 1}.
  Hence for every b, either V_b − Δ is N-pure (inside N or disjoint from N), or every vertex
  of Δ has, on V_b − Δ, the neighbourhood N ∩ (V_b − Δ) or its complement; in the second case
  any two vertices of Δ are twins or anti-twins on V_b − Δ.
- (E4) For t, t' in Δ⁺ at levels j, j': φ_β(j + 1, j' + 1) = φ_β(j, j') + 1. For t in Δ⁺,
  t' in Δ⁻: φ_β(j + 1, j') = φ_β(j, j' + 1).

*Proof.* (E1) is Claim 3. (E2): for y in V(F), (A_F f)(y) = |N ∩ N_F(y)| − |N' ∩ N_F(y)|
= codeg_G(x, y) − codeg_{H~}(x, y). Outside Δ both pairs have the same adjacency and the
same degrees, so the difference is 0. For y in Δ⁺ ∩ L_j it is φ_1(d, j + 1) − φ_0(d, j), for
y in Δ⁻ ∩ L_j the negative. Balance on levels is r35 Claim 5. (E3): let t in Δ⁺ ∩ L_j, so
deg_G t = j + 1 and deg_{H~} t = j; t' outside Δ has the same degree b in both graphs and
the same adjacency β to t. If t' is in N (so in N'), then x is a common neighbour of t, t' in
G and not in H~: codeg_F + 1 = φ_β(j + 1, b) and codeg_F = φ_β(j, b). If t' is outside N,
then codeg_F = φ_β(j + 1, b) = φ_β(j, b). For t in Δ⁻ the roles of G and H~ swap and the
same relation results. The dichotomy follows because σ_β(j, b) does not depend on t'. (E4) is
the same computation for two vertices of Δ. QED (relative to Theorem 10).

So in the DSR case the difference vector of **every** alignment is a level-balanced
{0, ±1} "eigenvector" of the card with a diagonal eigenvalue, and off Δ the neighbourhood of
x is read off from any single vertex of Δ. This is the analogue, for degree-determined
codegrees, of the checked Stage A of `two_card_narrow` (`extension_eigen`) and of the
eigen-hypothesis of Theorem U; it is obtained here from Theorem 10 and not from card
isomorphisms.

Non-vacuity: DSR ∩ D2 contains non-regular graphs, e.g. S − v below.

### Claim 8 (Proposition F: a strongly regular graph minus a vertex is reconstructible)

**Statement.** Let S be strongly regular with parameters (ν, k, λ, μ), ν ≥ 9, μ ≥ 2 and
ν − 2k + λ ≥ 2. Then G = S − v is reconstructible, for every vertex v.
(Hand-built instance: Paley(13) − v, parameters (13, 6, 2, 3), n = 12; and Paley(q) − v for
all prime powers q ≡ 1 mod 4, q ≥ 13.)

*Proof* (relative to Theorem 10).
1. *G is in D2, DSR and not regular.* B := N_S(v) is the set of vertices of degree k − 1 in
   G, the others have degree k; both sets are non-empty because 1 ≤ k ≤ ν − 2.
   codeg_G(t, t') = codeg_S(t, t') − [t, t' in B], so φ_1(k−1, k−1) = λ − 1,
   φ_0(k−1, k−1) = μ − 1, and φ_1 = λ, φ_0 = μ otherwise. A non-adjacent pair keeps
   μ − 1 ≥ 1 common neighbours; an adjacent pair has ν − 2k + λ common non-neighbours in S
   and keeps at least one.
2. *Completion.* Let H be hypomorphic to G and H~ = F + N' an alignment at some x ≠ v
   (F = S − v − x, N = N_S(x) − v). By Claim 3, H~ has k vertices of degree k − 1 (call the
   set B'), the others of degree k, and codegrees φ. Let S' = H~ + v with v joined to B'. S'
   is k-regular, and for t, t' in H~: codeg_{S'}(t, t') = φ_β + [t, t' in B'] = λ or μ by
   adjacency. (S' is in fact strongly regular with the parameters of S: for t in H~ the
   2-walk count k(k − 1) = Σ_{t' ≠ t} codeg_{S'}(t, t') and k(k − λ − 1) = (ν − k − 1) μ give
   codeg_{S'}(v, t) = λ or μ. This is not needed below.) Also x in B' iff x in B, because
   deg_{H~} x = |N'| = d = deg_G x.
3. *Swap rigidity.* S and S' are k-regular on the same vertex set with S − v − x = F =
   S' − v − x. For t in V(F): deg_F t = k − 1_N(t) − 1_B(t) = k − 1_{N'}(t) − 1_{B'}(t). So on
   V(F): Δ = N △ N' = B △ B', Δ⁺ = N − N' = B' − B, Δ⁻ = N' − N = B − B'.
   Suppose Δ ≠ ∅ and take t in Δ⁺ (the case Δ⁻ is symmetric). For t' in V(F) − {t}:
   codeg_S(t, t') = codeg_F(t, t') + 1_N(t') (t ~ x, t ≁ v in S) and
   codeg_{S'}(t, t') = codeg_F(t, t') + 1_{B'}(t') (t ≁ x, t ~ v in S'). Both are λ or μ
   according to the same adjacency [t ~ t'], so 1_N(t') = 1_{B'}(t') for all t' ≠ t in V(F).
   Off Δ, 1_{B'} = 1_B, hence N − Δ = B − Δ on V(F). Therefore
   N' = (N − Δ) ∪ Δ⁻ = (B − Δ) ∪ (B ∩ Δ) = B ∩ V(F) = N_S(v) − x,
   and H~ = F + (N_S(v) − x) ≅ S − x (send x to v).
4. *Orbit argument.* So for every x ≠ v: H ≅ G (some alignment at x has Δ = ∅) or
   H ≅ S − x. Suppose H is not isomorphic to G. Then S − x ≅ H for all x ≠ v. S is regular,
   so an isomorphism S − x_1 → S − x_2 maps the vertices of degree k − 1 onto each other and
   extends to an automorphism of S with x_1 → x_2. Take x_1 in N_S(v) and x_2 outside
   N_S[v]: there is g in Aut(S) with g(x_1) = x_2. If g(v) = w ≠ v, then
   G = S − v ≅ S − w ≅ H, a contradiction; so g fixes v, hence preserves N_S(v), which
   contradicts g(x_1) = x_2. QED.

Sanity check of step 1 on explicit hand-built graphs (not a search): for Paley(q) − 0,
q = 13, 17, 29, a script confirmed D2 and DSR with φ_1 = (λ−1, λ, λ), φ_0 = (μ−1, μ, μ) on
the degree pairs (low,low), (low,high), (high,high). Steps 2–4 were not machine-tested.

**What the proof uses, and the two-degree form of the gap.** Only: S is regular; pairs of S
avoiding v have codegree λ or μ by adjacency; Theorem 10. More generally let G be DSR in D2
with Deg(G) = {k − 1, k}, Lo = V_{k−1}, and S = G + v with v joined to Lo. At any alignment,
balance forces Δ⁺ ⊆ V_k ∩ N and Δ⁻ ⊆ Lo − N, all in level k − 1. If the alignment has the
pattern N − Δ = Lo − Δ (in the notation of (E3): σ_β(k−1, k−1) = 1 and σ_β(k−1, k) = 0 for
the realised β), then N' = (Lo − Δ) ∪ Δ⁻ = Lo ∩ V(F) and H~ ≅ S − x, exactly as in step 3.
Comparing the degree multiset of S − x with that of G gives |Lo| = k in both cases x in Lo,
x in V_k, so S is k-regular automatically, and if every alignment at every vertex has this
pattern, step 4 gives G ≅ H (step 4 needs H ≅ S − w at the image w of v as well). In a strongly regular S the pattern is
forced. The other pure pattern, N − Δ = V_k − Δ, gives N = V_k − x exactly, so G − x is
(k − 1)-regular and G is "a regular graph plus a vertex joined to the high class, of
non-recognisable degree"; then N' is the high class of H~ and the question is the
Aut(F)-orbit of N with no second vertex to swap with. The open part of M1 for two
consecutive degrees is therefore exactly: that second pure pattern, and the impure patterns
(a class V_b − Δ on which N follows N(t) or its complement).

Remarks. (i) Novelty **UNVERIFIED**; one web search for "vertex-deleted strongly regular
graphs are reconstructible" returned nothing specific. The classical part is step 4; the part that needs
Theorem 10 is step 2 (the hypomorph has the same codegrees). (ii) I did not determine
whether S − v already lies in a checked class. (iii) n = ν − 1 ≥ 14 needs ν ≥ 15, so for
Paley(13) the statement is covered by McKay's computation; the argument does not use it.

## 4. Answers and outcome

**(1) Regularity-like constraints from the clauses.** Proved: Claim 4 (a)–(e), Claim 2,
Claim 3. Not obtained: any bound of the form |Deg(G)| ≥ 3, |Deg(G)| ≤ C, "codegree is a
function of the degrees", or "almost strongly regular". The clauses are per-vertex existence
statements and I see no mechanism that globalises them.

**(2) Extending the regular-graph argument.** The regular argument is "the deleted vertex
is joined to the vertices of degree d − 1". Its extensions, in increasing strength:
- level and 2-card purity (Lemma P, Theorem D; checked), which Claim 2 explains;
- a vertex of unique degree: the codegree row is also pinned (Claim 6), giving necessary
  conditions M(N) = M(N') but no closed class;
- degree-determined codegrees (DSR): the eigen-relation and homogeneity of Theorem E, and a
  complete argument when G is a strongly regular graph minus a vertex (Proposition F). There
  the "recognisable deleted vertex" is v, joined to the low-degree class, and the step that
  replaces "regular" is the codegree transfer of Theorem 10 followed by swap rigidity.

**Literature obstruction for "close to regular".** Even the nearest non-regular case is not
closed in the literature as read in this repo: Kocay, *Partial automorphisms and the
reconstruction conjecture*, J. Austral. Math. Soc. Ser. A 37 (1984) 317–336 (digest B1 in
`notes/literature/r35_repeated_card_sources.md`, **part read in an earlier round**, not
re-read now) treats graphs with all degrees k except two vertices of degree k − 1 and decides
the orbit of N only under an edge-orbit condition (gcd(k_1, k_2 + 1) = 1 or k_1 = k_2). So
forcing G "almost regular" would not by itself finish; what finishes Proposition F is the
codegree rigidity, not the degree sequence.

**(3) Strongest structure theorem for a minimal counterexample pair (G, H) in D2**
(all relative to Theorem 10 where marked †):
- n ≥ 14 (McKay); 2 ≤ δ, Δ ≤ n − 3; H is in D2 †; G and H have the same typed pair census
  (Claim 2) and the same pair profile †;
- Deg(G) has between 2 and n − 2 values, contains a consecutive pair b − 1, b for every d
  as in Claim 4 (b), and no vertex is level-pure (Claim 4 (c));
- every alignment at every vertex has Δ ≠ ∅, balanced on levels; at a unique-degree vertex
  M(N) = M(N') and Δ is balanced on every 2-card class †;
- if G is DSR then every alignment satisfies (E1)–(E4) †; and G is not a strongly regular
  graph minus a vertex (with μ ≥ 2, ν − 2k + λ ≥ 2) †;
- minimality of the order adds nothing further (Claim 5).

**Exact missing statements.**
- (M1, DSR closure.) Let F be a graph and N, N' subsets of V(F) with |N| = |N'|, such that
  F + N and F + N' are in D2, have equal decks, are DSR with the same φ, and (E2)–(E4) hold.
  Then some automorphism of F maps N to N'. Proposition F is the case where one further
  vertex v completes both graphs to a strongly regular graph; the general case has no such
  second vertex, and (E3) leaves the pure classes V_b − Δ unconstrained.
- (M2, localisation of Theorem 10.) For every graph G in D2 on n ≥ 8 vertices and every x,
  the multiset {(1_N(y), deg_F y, |N ∩ N_F(y)|)} is a function of the card G − x and the
  deck. Claim 6 is the unique-degree case. With M2, (E2) would hold for every graph in the
  form "the codegree rows of x in G and H~ are equal as multisets".
- (M0, for question 1.) "A non-reconstructible graph in D2 is DSR" — no evidence either
  way; I do not propose it as a target.

## 5. Sanity tests

- **Where symmetric 0/1 adjacency is used.** Claim 2: the swap (x, y) → (y, x) keeps the
  adjacency bit, and deg x = e − e(G − x). Claim 6 and Theorem E: deg_{H~} x = d, and
  deg_G y = deg_F y + 1_N(y) with the **same** set N giving the codegree |N ∩ N_F(y)|.
  Proposition F: step 3 (a common neighbour is an unordered notion: x contributes to
  codeg(t, t') iff both are in N) and step 4 (an isomorphism of cards of a regular graph
  extends, because the deleted vertex is recognised by degrees).
- **Stockmeyer's tournaments.** Theorem 10 itself does not use symmetry (r35). The escape is
  earlier: all cards of a tournament have the same number of arcs, so the score of the
  deleted vertex is not read from its card; K_a in Claim 2 is then not a deck function, and
  an alignment need not have |N'| = |N|, so "deg_{H~} x = d" (used in Claim 6, (E2) and
  step 2 of Proposition F) is not available. The swap in Claim 2 also fails (x → y becomes
  y ← x). These are statements about the method; I did not check them against Stockmeyer's
  actual pairs (**UNVERIFIED**).
- **Kocay's 3-graphs.** An extension F + N has N a *graph* on V(F) (the link), not a set.
  The pair statistic of Theorem 10 counts single outside vertices against a pair; for
  3-graphs the edge is the triple itself, there is no separate adjacency bit and codegree,
  and (E2) has no analogue with a vertex-indexed vector f. Claim 2's zigzag needs the degree
  of y to move by exactly [x ~ y], which is a pair-degree statement for 3-graphs.
- **Not "almost every graph" only.** Theorem E and Proposition F concern DSR graphs, a class
  of density zero that contains no typical random graph; nothing probabilistic is used.
  Claim 6 (unique degree) is the generic-flavoured statement and yields only necessary
  conditions. Claims 2–5 hold for all graphs in D2 (Claim 2 for all graphs).
- **Self-check of Proposition F against a trivial case.** If S is vertex-transitive, step 4
  is vacuous in the right way: H ≅ S − x ≅ S − v = G directly.

## 6. Continuation

1. Theorem 10 is the dependency of everything marked †. It is a finite counting statement
   (a four-letter generating polynomial, translation invariance, positivity for n ≥ 8, and
   the D2 pin). It is the natural Lean obligation; Proposition F is then a short consumer
   with an explicit class (`IsSRGWith` exists in Mathlib).
2. M1 in the two-degree DSR case Deg = {k − 1, k}: (E3) and (E4) restrict φ to a few
   patterns; decide whether the "second vertex" of Proposition F can be replaced by the
   degree-class indicator (a graph with two degrees and DSR codegrees is close to a strongly
   regular graph minus or plus a vertex, or a strongly regular decomposition in the sense of
   Haemers–Higman; **UNVERIFIED**, not read).
3. M2 by the pointed version of the Theorem 10 recurrence at a vertex whose card type is
   unique in the deck (weaker than unique degree).
