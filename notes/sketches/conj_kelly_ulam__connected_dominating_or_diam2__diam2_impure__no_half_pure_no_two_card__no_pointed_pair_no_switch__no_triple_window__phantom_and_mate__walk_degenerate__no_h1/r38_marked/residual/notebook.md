# Round 38, line "residual": structure of the residual case of MDS and its interaction with the leaf

Status: **sketch**. Nothing here is checked, nothing was formalised (Lean-first is suspended
for this round by the brief), and no part of the frozen leaf is closed. "Paper proof" means
an argument written out in this file and not refereed. One control script on one hand-built
graph (`check_c5p4.py`, J = C_5[P_4], n = 22; no enumeration, no sampling) is a sanity test
of Claims A, B, C and Example X and evidence for nothing else.

Short answer to the four questions of the task.
1. **"Card-rigid nowhere" does not force symmetry; it forces the opposite.** J is not
   regular (so not vertex-transitive), and at every vertex z there is a neighbour w and a
   non-neighbour u of z in the same side, of the same mark type, with side-degrees differing
   by exactly one unit (Claim B). Each vertex is unstable in Holton's sense or lies in a
   removal-similarity class made of at least two Aut-orbits (Claim C). A large Γ is
   compatible with card-rigid nowhere only through *localised* non-rigidity: Example X
   (J = C_5[P_4], |Γ| = 320, 29 symmetrised orbitals, connected, co-connected, card-rigid
   nowhere, gap and both diameters ≤ 2 for an explicit G).
2. **What the leaf transfers to J.** The degree gap at (x, y) becomes a degree gap of J at
   δ − 1 and a bipartition W = W⁻ ⊔ W⁺ that Γ and *every* isomorphism between cards of J
   preserve (Claim A). The two diameter clauses become six incidence conditions (Claim A(f));
   the negated clauses give nothing at the pair beyond round 37.
3. **Sub-cases closed on paper.** MDS holds when some z is not typed-interlaced (Claim B;
   contains "J regular"), when a recognisable part of J has all its automorphisms induced by
   Γ and separates Ω (Claim E, Cor E1, E2; contains r35 Claim 8 and Cor 13a), and when a
   non-singleton maximal module of J is card-rigid at one of its vertices (Claim F, Cor F1).
   "Γ trivial on Ω" is vacuous (A ≠ C, A ∈ Γ·C). No contradiction was found in any sub-case.
4. **Residual missing statement:** §4, statement RMS, with the list (R1)–(R5) of what a
   counterexample must satisfy. The natural next lemma is a modular Kelly lemma (§5).

## 1. What I read

Repository files, read in full unless a range is given:
- `r38_marked/brief.md`; `CLAUDE.md` §1–3; `docs/lean-first.md`; the leaf's record
  (`desk.py status`, Lean statement and dead ends).
- `r35_research/double_coset/notebook.md` (all: Claims 1–15, Theorem 8′, N1–N5, Part II).
- `r36_chirality/relevance/notebook.md`: §2, Lemma 1, Proposition 8, Cor 8a, Propositions 9,
  10, Theorem 11 (lines 51–111, 313–345, 380–486). `r36_chirality/odd_order/referee.md`:
  headings only.
- `r37_nogap/profile_marking/notebook.md`: §2, Theorem N, Claim 7, Theorems R and K, Claims
  8, 9, §5–§7. `r37_nogap/leaf_clauses/notebook.md`: the short answer, the summary table,
  §4, §5 (lines 1–66, 812–940). Headings only of `r37_nogap/descent` and
  `r35_research/open_pair_orbits`.
- `notes/literature/r35_repeated_card_sources.md` (all).

Literature, with reading level:
- Kocay 1984b (*Graphs, groups and pseudo-similar vertices*), Thm 3.1 and the paragraph
  after it: through the digest (A1) and r35 Claim 12 only; not reopened.
- D. A. Holton, semi-stability (1973), and D. A. Holton and D. D. Grant, *Regular graphs and
  stability*, J. Austral. Math. Soc. 20 (1975) 377–384: **search-result snippets only**
  (web search 2026-12-23). Statements as quoted there: G is semi-stable at v iff
  Aut(G − v) = Aut(G)_v, iff N(v) is fixed by Aut(G − v); regular graphs are semi-stable at
  every vertex. **UNVERIFIED** beyond the snippets; used only as vocabulary in Claim C,
  whose proof is self-contained.
- Kimble, Schwenk and Stockmeyer, J. Graph Theory 5 (1981) 171–181: **secondary** (a search
  summary of Ivanov arXiv:2609.00394 credits them with asymmetric graphs in which every
  vertex has a pseudosimilar mate). **UNVERIFIED**; quoted in a remark, used in no proof.
- Lauri, Discrete Math. 267 (2003) 197–211: abstract only (as in the digest). UNVERIFIED.
- Gallai's modular decomposition theorem (T. Gallai, *Transitiv orientierbare Graphen*,
  Acta Math. Acad. Sci. Hungar. 18 (1967) 25–66): **not opened**. Used in Claim F only for
  existence ("J and Jᶜ connected ⟹ the maximal proper modules partition V(J) and the
  quotient is prime"); the uniqueness half that Claim F needs is proved here (Lemma F0).
- The "classical" unmarked form of Claim B (a vertex with no neighbour of degree one more
  than a non-neighbour makes G reconstructible) I know from the surveys; my search did not
  locate a statement to cite. **UNVERIFIED** as a citation; Claim B is proved in full.

## 2. Definitions and standing hypotheses

As in the brief and r35 §2.0: J is a graph on W, Γ = Aut(J), C ⊆ W, d = |C|, Ω = Γ·C,
A = aC, B = bC ∈ Ω, A ≠ C, ε ∈ {0,1}, G = G(A, C, ε), H = G(B, C, ε), δ = d + ε = deg x = deg y.
f = 1_A + 1_C, so deg_G(w) = deg_J(w) + f(w) for w ∈ W.

- **Gap:** no w ∈ W has deg_G(w) ∈ {δ − 1, δ, δ + 1}.
- **Marked card map at z:** an isomorphism φ : J − z → J − v with
  φ{A − z, C − z} = {B − v, C − v}; φ̂ = φ ∪ (z ↦ v) ∈ Sym(W). By the size count of r35
  Claim 8, φ̂{A, C} = {B, C}; φ is of *fix type* (φ̂A = B, φ̂C = C) or *flip type*
  (φ̂A = C, φ̂C = B). **MDS hypothesis:** a bijection π of W and a marked card map φ_z at
  every z with v = πz.
- **Card-rigid at z** (r35): every isomorphism J − z → J − v, v ∈ W, extends to Γ.
  **CRN:** card-rigid at no vertex.
- **Removal class** of z: {v : J − v ≅ J − z}; a union of Γ-orbits.
- **Sides:** W⁺ = {w : deg_J(w) ≥ δ}, W⁻ = {w : deg_J(w) ≤ δ − 2}. deg⁺(w), deg⁻(w): the
  numbers of J-neighbours of w in W⁺, W⁻. **4-type** of w in G: which of A, C contain w
  (AC, A, C, 0); in H the same with B in place of A.
- **κ_G(w)** = (side, 4-type, deg⁺, deg⁻) of w. For z ∈ W let s_z be the unit shift in the
  coordinate deg^{side(z)}. z is **typed-interlaced** (in G) if there are w ∈ N_J(z) and
  u ∈ W − N_J[z] with κ_G(w) = κ_G(u) + s_z.
- **Module:** M ⊆ W such that every vertex outside M is adjacent to all of M or to none.
  **Prime:** no module other than ∅, singletons and the whole vertex set.
- **Residual case (brief):** G in the leaf; gap (or the r37 marking, under which Claims C,
  E, F still apply and Claims A, B do not); J and Jᶜ connected; CRN; no h.e. set.

## 3. Claims

### Claim A (what the gap and the diameter clauses transfer to J)

Assume the gap for G = G(A, C, ε); for (a)–(c) A, C may be arbitrary subsets of size d.
(a) No vertex of J has J-degree δ − 1. So W = W⁻ ⊔ W⁺, and W⁺ = {deg_G ≥ δ + 2},
    W⁻ = {deg_G ≤ δ − 2}.
(b) deg_J(w) = δ ⟹ w ∈ A ∩ C. deg_J(w) = δ + 1 ⟹ w ∈ A ∪ C. deg_J(w) = δ − 2 ⟹ w ∉ A ∪ C.
    deg_J(w) = δ − 3 ⟹ w ∉ A ∩ C.
(c) W⁺ and W⁻ are Γ-invariant, and every isomorphism φ : J − z → J − v between two cards of
    J (marked or not) has side(z) = side(v) and φ(W⁺ − z) = W⁺ − v.
(d) If W⁻ ≠ ∅ and the MDS hypothesis holds, then for z ∈ W⁻ the restriction of φ_z is an
    automorphism σ of J[W⁺] with σ{A ∩ W⁺, C ∩ W⁺} = {B ∩ W⁺, C ∩ W⁺}; symmetrically for
    W⁺ ≠ ∅ and J[W⁻].
(e) If A ∈ Ω, then for every value c of (side, deg⁺, deg⁻) the numbers of vertices of
    A − C and of C − A with that value are equal.
(f) (No gap needed.) Both diameters of G are ≤ 2 iff all of:
    (1) ε = 1 or A ∩ C ≠ ∅; (1′) ε = 0 or A ∪ C ≠ W;
    (2) every w ∈ W − A has a J-neighbour in A, or ε = 1 and w ∈ C; the same with A, C
        exchanged;
    (2′) every w ∈ A has a J-non-neighbour u ≠ w in W − A, or ε = 0 and w ∉ C; the same with
        A, C exchanged;
    (3) non-adjacent w, w′ ∈ W have a common J-neighbour, or both lie in A, or both in C;
    (3′) adjacent w, w′ ∈ W have a common J-non-neighbour, or neither lies in A, or neither
        in C.

*Paper proof.* (a) deg_G(w) = deg_J(w) + f(w) with f(w) ∈ {0, 1, 2}. If deg_J(w) = δ − 1 then
deg_G(w) ∈ {δ − 1, δ, δ + 1}. If deg_J(w) ≥ δ then deg_G(w) ≥ δ, hence ≥ δ + 2; if
deg_J(w) ≤ δ − 2 then deg_G(w) ≤ δ, hence ≤ δ − 2. (b) Same computation: deg_J = δ needs
f = 2; deg_J = δ + 1 needs f ≥ 1; deg_J = δ − 2 needs f = 0; deg_J = δ − 3 needs f ≤ 1.
(c) Γ preserves deg_J. In a card, W⁺ − z = {w : deg_{J−z}(w) ≥ δ − 1} and
W⁻ − z = {w : deg_{J−z}(w) ≤ δ − 2}, because a deletion lowers a degree by 0 or 1 and no
J-degree is δ − 1; the same description holds in J − v, and φ preserves card degrees.
deg_J(z) = deg_J(v) by the edge count. (d) By (c), v ∈ W⁻ and φ_z maps W⁺ onto W⁺; it is an
isomorphism of J − z and maps marks to marks. (e) a ∈ Γ preserves sides and side-degrees and
maps C onto A, so A and C contain equally many vertices of each value c; subtract A ∩ C.
(f) List the pairs {x, y}, {x, w}, {y, w}, {w, w′} in G and in Gᶜ; a common neighbour is in
W, or is x (both ends in A), or is y (both in C). ∎

*Symmetric adjacency:* "deg_G(w) = deg_J(w) + f(w)" and "a deletion lowers a degree by 0 or
1". For a 3-uniform hypergraph a deletion lowers a degree by a codegree and (c) fails. For a
tournament the score analogue of (a)–(c) holds, but the gap is not readable from the deck
(every card loses n − 1 arcs), so the hypothesis is not available.

*Remark A1 (degree runs, no gap needed).* Let R be a maximal run of consecutive integers in
the set of J-degrees and U_R = {w : deg_J(w) ∈ R}. The same proof shows that U_R is
Γ-invariant and φ(U_R − z) = U_R − v for every isomorphism of cards. Under the gap there are
at least two runs as soon as both sides are non-empty.

### Claim B (typed interlacing; the place where the repeated card sharpens the classical criterion)

Assume the gap, A, B ∈ Ω and the MDS hypothesis (π and the maps φ_z), and let φ = φ_z,
v = πz. If z is not typed-interlaced in G, then φ extends to an automorphism of J, and some
γ ∈ Γ maps {A, C} to {B, C}. So: **if some z ∈ W is not typed-interlaced, MDS holds for
(J, C, A) and this B.** In particular a counterexample to MDS in the gap class has every
vertex typed-interlaced, and J is not regular.

*Paper proof.* Let τ be the identity on 4-types if φ is of fix type and the exchange of the
types A and C if φ is of flip type; in H the type "A" means "in B only". By Claim A(c), φ
preserves sides, and it carries the G-type t of w to the H-type τt of φw. So
κ_H^{card}(φw) = τ κ_G^{card}(w) for w ≠ z, where κ^{card} uses the side-degrees in the
card: κ_G^{card}(w) = κ_G(w) − [w ~ z]·s_z, κ_H^{card}(u) = κ_H(u) − [u ~ v]·s_z
(s_v = s_z by Claim A(c)).

*Global multisets.* M_G = {κ_G(w)}_{w∈W} is invariant under τ = exchange by Claim A(e); so is
M_H (b ∈ Γ). The numbers of vertices of each (side, deg⁺, deg⁻) are the same for G and H
(same J), and the numbers of vertices in A ∩ C and in B ∩ C with a given value are equal,
likewise outside A ∪ C and outside B ∪ C: this comes from the bijection π of the MDS
hypothesis (the only place where all cards are used), since f_G(u) = f_H(πu) is read from
|A − u| + |C − u| and (side, deg⁺, deg⁻)(u) = (side, deg⁺, deg⁻)(πu) is read from the edge
counts of the card inside and between the sides. Hence M_H = M_G = τM_G.
Also κ_H(v) = τκ_G(z): the side and side-degrees as just said, and the type by the size
count (for instance z ∈ A − C and fix type give v ∈ B − C).

*Neighbour profiles.* Let n_κ = #{w ∈ N_J(z) : κ_G(w) = κ} and n′_κ = #{u ∈ N_J(v) : κ_H(u) = κ}.
The multiset of card values at z is M_G − e_{κ_G(z)} − Σ_κ n_κ (e_κ − e_{κ−s_z}), and at v it is
M_H − e_{κ_H(v)} − Σ_κ n′_κ (e_κ − e_{κ−s_z}). φ carries the first to the second after τ, so
Σ_κ n_κ (e_{τκ} − e_{τκ−s_z}) = Σ_κ n′_κ (e_κ − e_{κ−s_z}). On each line {κ₀ + t·s_z : t ∈ ℤ} the
map (n_t) ↦ Σ_t n_t (e_t − e_{t−1}) is injective on finitely supported sequences. So
n′_{τκ} = n_κ for all κ.

*Recognition.* Put K = {κ_G(w) − s_z : w ∈ N_J(z)}. If z is not typed-interlaced, no
u ∉ N_J[z] has κ_G(u) ∈ K, so N_J(z) = {w ≠ z : κ_G^{card}(w) ∈ K}. Then
φ(N_J(z)) = {u ≠ v : κ_H^{card}(u) ∈ τK}. Every u ∈ N_J(v) has κ_H^{card}(u) = κ_H(u) − s_z ∈ τK
because n′_{τκ} = n_κ. So N_J(v) ⊆ φ(N_J(z)), and both have deg_J(z) = deg_J(v) elements.
Hence φ̂ ∈ Γ; apply r35 Claim 8. ∎

*Where the repeated card is used.* Only in Claim A(e) (A, B ∈ Γ·C), which upgrades the three
types {both, one, none} to four. With three types the proof needs no repeated card and is
the classical "recognisable neighbourhood" argument (r35 Theorem 8′ is the case "J regular",
where no pair (w, u) has degrees differing by one).

**Corollary B1.** Under the gap and A ∈ Ω, J is marked-card-rigid at z in each of these cases:
J regular; the J-degrees in each side contain no two consecutive integers; no J-neighbour
of z has J-degree one more than a J-non-neighbour of the same side and type; z ∈ W^s, J[W^s]
regular and deg^s constant on the other side (s ∈ {+, −}); no J-neighbour w of z and
non-neighbour u have deg_G(w) = deg_G(u) + 1.
**Corollary B2 (necessary conditions).** In a counterexample to MDS in the gap class, every
vertex z has a J-neighbour w and a J-non-neighbour u ≠ z of the same side and the same
4-type with deg_J(w) = deg_J(u) + 1 (hence deg_G(w) = deg_G(u) + 1), in G and likewise in H.
In particular each side that contains a vertex has two consecutive J-degrees, and no vertex
is adjacent only to vertices of minimal J-degree in their (side, type) class.

*Symmetric adjacency:* the shift by exactly one unit s_z for neighbours and by zero for
non-neighbours. For 3-graphs the shift is a codegree and the telescoping step fails; for
tournaments there are two shifts (in- and out-), and the card does not give the score of the
deleted vertex.

### Claim C (CRN: instability or a pseudo-similar mate; what the literature gives)

J is card-rigid at z iff (1) Aut(J − z) preserves N_J(z) (J is semi-stable at z, in Holton's
term) and (2) the removal class of z is one Γ-orbit. So CRN says: every vertex is unstable,
or has a pseudo-similar mate (a removal-similar vertex outside its Γ-orbit).

*Paper proof.* (⟸) Let φ : J − z → J − v. By (2) v = gz with g ∈ Γ; g⁻¹φ ∈ Aut(J − z) preserves
N_J(z) by (1), so g⁻¹φ ∪ (z ↦ z) ∈ Γ and φ extends. (⟹) Automorphisms of J − z are card maps
with v = z; and if J − v ≅ J − z by φ, the extension of φ is an automorphism mapping z to v. ∎

Consequences and limits.
- A vertex-transitive J, or any regular J, is card-rigid everywhere (degree argument; the
  Holton–Grant snippet says the same for semi-stability). So CRN excludes "highly
  symmetric" in the usual sense, and the removal classes of a CRN graph are never single
  orbits at a semi-stable vertex.
- If all vertices of J are removal-similar, J is regular (equal edge counts), hence
  card-rigid everywhere. So a CRN graph has at least two removal classes.
- Kocay's open orbit (r35 Claim 12) applies to each non-extending φ with v ≠ z. With the
  gap, the path v = w_0 → … → w_l = z lies in one side (Claim A(c)), and along a marked map
  the 4-type is constant up to the flip.
- The literature examples of "every vertex has a pseudosimilar mate" are reported to be
  asymmetric (Kimble–Schwenk–Stockmeyer, secondary, UNVERIFIED). MDS needs Γ ≠ 1 with at
  least two symmetrised orbitals on Ω, so those examples are not residual instances as they
  stand. Example X below shows how a large Γ and CRN coexist.

So question (1) of the task has a negative answer: nothing vertex-transitive-like is forced.
What is forced is Claim B (interlacing at every vertex) and, under the gap, Claim A.

### Claim E (localisation: a card decides whenever its non-rigidity is confined)

Let z ∈ M ⊊ W and assume
(i) for every marked card map φ : J − z → J − v there is γ ∈ Γ with γ|_{W−M} = φ|_{W−M}.
Then for every marked card map φ at z, with γ as in (i), the permutation ψ = γ⁻¹φ̂ is the
identity off M, maps M onto M, restricts to an isomorphism J[M − z] → J[M − ψz] that keeps
N_J(w) − M for every w ∈ M − z, and maps (A, C) to an ordered pair (B′, C′) with
{B′, C′} ∈ Γ·{B, C}, B′ − M = A − M and C′ − M = C − M.
If moreover (ii) X ↦ X − M is injective on Ω, then B′ = A, C′ = C, and γ{A, C} = {B, C}: one
matched marked card at z decides MDS for (J, C, A) and B.

*Paper proof.* γ and φ̂ are bijections of W that agree off M, so γ(M) = φ̂(M) and ψ(M) = M.
ψ = γ⁻¹φ on M − z, and γ⁻¹φ is an isomorphism J − z → J − γ⁻¹v that is the identity off M.
(B′, C′) := (γ⁻¹φ̂A, γ⁻¹φ̂C) = γ⁻¹(B, C) or γ⁻¹(C, B). Off M, ψ is the identity, so
B′ − M = ψ(A − M) = A − M, likewise for C. Under (ii), two members of Ω with the same trace off
M are equal. ∎

Special cases. M = {z}: (i) is card-rigidity at z and (ii) is automatic; this is r35 Claim 8.
If U = W − M is h.e. (r35 Claim 13), then (i) holds at every z ∈ M; so Claim E contains r35
Cor 13a, and its hypothesis is weaker: only restrictions of card maps at one vertex must be
induced by Γ, not all embeddings of J[U].

**Corollary E1 (recognisable part).** Let U ⊊ W be a union of the sets U_R of Remark A1 (under
the gap, for instance U = W⁺ or U = W⁻), U ≠ ∅. If the restriction Γ → Aut(J[U]) is onto and
X ↦ X ∩ U is injective on Ω, then MDS holds for (J, C, A) and every B.
*Paper proof.* For z ∉ U every card map at z restricts to an automorphism of J[U] (Claim
A(c), Remark A1), which is the restriction of some γ ∈ Γ. Apply Claim E with M = W − U. ∎

**Corollary E2 (what remains when (ii) fails).** Under (i) without (ii), every matched card at
z ∈ M yields a pair {B′, C′} in the symmetrised orbital of {B, C} that agrees with (A, C) off
M and whose M-part is the image of the M-part of (A, C) under a card map of J[M] at z that
keeps all outside attachments. So the difference between the two symmetrised orbitals is
confined to M.

No symmetric adjacency is used in Claim E: it is a statement about isomorphisms and a group,
valid for tournaments and hypergraphs with the same proof. Those structures escape earlier,
at the reduction of reconstruction to MDS (r35 Claim 7, r36 Lemma 1: the bit ε, the degree
of the hole), not here.

### Lemma F0 (a modular partition with prime quotient is the set of maximal proper modules)

Let 𝒫 = {M_1, …, M_k} be a partition of V(L) into non-empty modules of a graph L, k ≥ 3, with
prime quotient Q = L/𝒫. Then every module X ≠ V(L) of L lies inside one part.

*Paper proof.* I = {j : M_j ∩ X ≠ ∅} is a module of Q: for a part R missing X and r ∈ R, r is
adjacent to all of X or to none, and R is joined to each part completely or not at all, so R
is joined in the same way to all parts meeting X. Q is prime, so |I| = 1, or I is everything.
In the second case take p ∉ X, p ∈ M_i. p is adjacent to all of X or to none, so M_i is
joined in the same way to all other parts, and {j : j ≠ i} is a module of Q with k − 1 ≥ 2
elements, a contradiction. ∎

### Claim F (modules: card maps at a vertex of a module are automorphisms off the module)

Let J and Jᶜ be connected, 𝒫 = {M_1, …, M_k} the maximal proper modules of J and Q = J/𝒫 its
prime quotient (Gallai; k ≥ 4). Let |M_i| ≥ 2 and assume
(★) no M_j with j ≠ i is isomorphic to a card of J[M_i].
Then for every z ∈ M_i and every isomorphism φ : J − z → J − v:
(a) v lies in a part M_{i′} with φ(M_i − z) = M_{i′} − v, and J[M_{i′}] ≅ J[M_i];
(b) there is γ ∈ Γ with γ = φ off M_i, i.e. (i) of Claim E holds with M = M_i;
(c) J is card-rigid at z iff J[M_i] is card-rigid at z.
(★) holds for a non-singleton part of minimal size m, unless m = 2 and J has a singleton
part.

*Paper proof.* 𝒫_z = {M_j (j ≠ i), M_i − z} is a partition of W − z into non-empty modules of
J − z with quotient Q. By Lemma F0 it is the set of maximal proper modules of J − z. J − v is
isomorphic to J − z, so its maximal proper modules also form a partition with k parts.
If the part M_{i′} of v were {v}, then the k − 1 sets M_j, j ≠ i′, would be proper modules of
J − v covering it, each inside a maximal proper module, so J − v would have at most k − 1
maximal proper modules. So |M_{i′}| ≥ 2, and 𝒫_v = {M_j (j ≠ i′), M_{i′} − v} is the set of
maximal proper modules of J − v. φ maps 𝒫_z onto 𝒫_v and induces q ∈ Aut(Q).
φ(M_i − z) is a part of 𝒫_v isomorphic to a card of J[M_i]. It is not M_j with j ≠ i, i′ by
(★), and not M_i (when i ≠ i′) by size. So it is M_{i′} − v and q(i) = i′. For j ≠ i, φ gives
J[M_j] ≅ J[M_{qj}]. Follow the q-cycle i → i′ → q(i′) → … → i: all steps except the first start
at an index ≠ i, so J[M_{i′}] ≅ … ≅ J[M_i]. This is (a). For (b) let λ : J[M_i] → J[M_{i′}] be an
isomorphism (λ = id if i′ = i) and γ = φ off M_i, γ = λ on M_i. γ permutes the parts as q and
is an isomorphism on each; adjacency between parts is that of Q, and q ∈ Aut(Q). So γ ∈ Γ.
(c) (⟸) ψ = γ⁻¹φ̂ is the identity off M_i and on M_i − z a card map of J[M_i] at z; it extends
to λ′ ∈ Aut(J[M_i]) with λ′z = ψz; M_i is a module, so λ′ ∪ id ∈ Γ and φ̂ = γ(λ′ ∪ id) ∈ Γ.
(⟹) A card map of J[M_i] at z, extended by the identity, is a card map of J at z. The last
sentence: a part of size m − 1 is a non-singleton part smaller than m unless m = 2. ∎

**Corollary F1.** In the setting of Claim F with (★): if J[M_i] is card-rigid at some z ∈ M_i
(for instance J[M_i] regular, as when M_i is a set of mutual twins), or if X ↦ X − M_i is injective on Ω, then MDS holds for
(J, C, A) and every B. So in a counterexample every non-singleton maximal module with (★)
induces a CRN graph, and two members of Ω differ only inside it.

*Why (★) cannot be dropped.* J = the tree with a vertex 2 adjacent to two leaves z, t and to
3, and 3 adjacent to a leaf 4. Parts: {z, t}, {2}, {3}, {4}, Q = P_4. J − z = P_4, and its
reversal maps t to 4: it is not induced by Γ off {z, t}. Here (★) fails (singleton parts are
cards of {z, t}).

No symmetric adjacency is used; Lemma F0 and Claim F hold for any binary structure with the
appropriate notion of module.

### Example X (control: connected, co-connected, CRN, large Γ; `check_c5p4.py`)

J = C_5[P_4]: vertices (i, p), i ∈ ℤ_5, p ∈ {0, 1, 2, 3}; (i, p) ~ (i, p′) iff |p − p′| = 1, and
(i, p) ~ (j, p′) for all p, p′ iff i − j = ±1. C = {(0,0), (0,1), (1,1), (1,2), (2,0), (3,1)},
A = rotation of C by one copy, ε = 0, G = G(A, C, 0), n = 22. Script output (the list of intersection sizes abbreviated):

```
J connected: True  J^c connected: True
J-degrees: [9, 10]
explicit non-extending card automorphism at every vertex: True
|Gamma| generated: 320
d = |C| = 6  |Omega| = 80  A != C: True
symmetrised orbitals off the diagonal: 29  intersection sizes: [0,0,0,0,1,1,1,1,2 (x10),3 (x6),4,4,4,5,5]
  trace off copy i injective on Omega: False   (i = 0..4)
delta = 6  deg y = 6  W-degrees in G: [9, 10, 11, 12]  gap: True
diam(G) <= 2: True  diam(G^c) <= 2: True
Claim A: no J-degree delta-1: True
Claim B: typed-interlaced vertices: 20 of 20
```

Reading. The five copies of P_4 are the maximal modules (C_5 is prime, Lemma F0), (★) holds,
and Γ = ℤ_2 ≀ D_5. The non-extending card map at z is the non-trivial automorphism of P_4 − z
on the copy of z and the identity elsewhere. So G satisfies the leaf's first three
conjuncts, has a hole-swapping gap pair, J and Jᶜ are connected, J is CRN, every vertex is
typed-interlaced, and Γ has 29 symmetrised orbitals on Ω. Claims B, E(ii), F1 do **not**
close it: P_4 is CRN, and the flips of single copies move C inside one module, so the
trace off a copy is not injective. Claim F(b) and Cor E2 do apply: every card map is an
automorphism off one copy, so a hypomorph differs from G only inside one copy at a time.
Not examined: the leaf's negated clauses for this G, h.e. sets, and whether the cards
separate the 29 orbitals (they do if the reconstruction conjecture holds at n = 22; I did
not compute decks).

### Sanity tests (brief)

- **Symmetric 0/1 adjacency** is used in Claim A(a)–(c) and Claim B (degree of w in G is
  deg_J + f; a deletion lowers a degree by 0 or 1; the shift is one unit), and in Claim A(f)
  (distances). Claims C, E, F0, F use none.
- **Tournaments (Stockmeyer).** Claims C, E, F hold verbatim for tournaments with ordered
  marks. The escape is before MDS: the hole's score is not read from its card and the arc
  xy is free, so deck equality does not give the MDS hypothesis with the same ε (r35 Claim
  7, r36 Lemma 1). Claim B's telescoping would need the card to show in- and out-shifts.
- **3-uniform hypergraphs (Kocay).** The attachment of x is a graph on W, not a subset, so
  MDS is not the right statement; Claim A(c) and Claim B fail at "a deletion lowers a
  degree by at most 1".
- **Vertex-transitive J, Ω and its orbitals large.** J is regular, so no vertex is
  typed-interlaced and a single card decides (Claim B, r35 Theorem 8′), whatever the size
  of Ω. The hard case is the opposite one: J with consecutive degrees at every vertex.
  Large Ω hurts only where non-rigidity is present, as in Example X.

## 4. Outcome

**Form 3: a precise stopping point, with new closed sub-classes and an explicit example.**
No proof of MDS in the residual case and no contradiction.

Argued on paper (all sketches):
1. Claim A: the gap gives J a degree gap at δ − 1 and a bipartition preserved by Γ and by
   every card map; forced membership of the degree classes δ, δ + 1, δ − 2, δ − 3 in A, C.
2. Claim B: MDS holds if one vertex is not typed-interlaced (uses the repeated card through
   Claim A(e)). Contains "J regular" and Cor B1.
3. Claim C: CRN = unstable or pseudo-similar at every vertex; no symmetry is forced.
4. Claim E, Cor E1: localisation; MDS holds if a recognisable part has all automorphisms
   induced by Γ and separates Ω. Contains r35 Claim 8 and Cor 13a.
5. Claim F, Cor F1: for non-prime J, card maps at a vertex of a maximal module with (★) are
   automorphisms off the module; MDS holds if such a module is card-rigid somewhere or the
   trace off it separates Ω.
6. Example X: the first connected, co-connected CRN instance with large Γ in these notes,
   with gap and both diameters ≤ 2; it survives every criterion above.

**Residual missing statement (RMS), fully quantified.** For every finite graph J, C ⊆ V(J),
ε ∈ {0,1}, A, B ∈ Aut(J)·C with A ≠ C such that
(R0) G(A, C, ε) has the gap and satisfies Claim A(f), and J, Jᶜ are connected;
(R1) no vertex of J has degree δ − 1 (automatic, Claim A);
(R2) every vertex of J is typed-interlaced in G and in H (Claim B);
(R3) for every z ∈ M ⊊ W such that every marked card map at z is induced by Γ off M, two
     members of Ω have the same trace off M (Claim E); in particular for every union U of
     degree-run classes, Γ → Aut(J[U]) is not onto or X ↦ X ∩ U is not injective on Ω;
(R4) J is prime, or every non-singleton maximal module M_i with (★) induces a CRN graph and
     X ↦ X − M_i is not injective on Ω (Claim F);
(R5) N1–N3 of r35 Claim 10:
if there are a bijection π of V(J) and marked card maps J − z → J − πz for all z, then some
γ ∈ Aut(J) maps {A, C} to {B, C}.

RMS is MDS restricted by (R0)–(R5); by r35 Claim 7 and r36 it is still equivalent to
reconstructibility of the corresponding graphs G, so no shortcut is claimed. What this line
adds is that (R2)–(R4) are exact, checkable conditions on (J, C, A), and that the residual
splits into two structurally different parts:
- **RMS-prime:** J prime. Then no card map is localised by modules; the only handles are
  Claim B and Cor E1.
- **RMS-module:** J not prime, the discrepancy confined to one maximal module at a time
  (Cor E2), with internal automorphisms of the module moving C (Example X).

**What I could not do.** Derive anything from "no h.e. set" beyond Claim E's reformulation;
find a contradiction between (R2) and the leaf; decide whether RMS-prime is non-empty at
the level of hypotheses (I have no explicit prime J that is CRN, typed-interlaced
everywhere and has two symmetrised orbitals); prove MDS for Example X.

## 5. Continuation

1. **Modular Kelly lemma (closes RMS-module modulo a smaller statement).** For J with prime
   quotient Q and parts M_1, …, M_k, each card at z ∈ M_i shows, by Claim F(b), the ordered
   marked types of all other parts in their positions in Q, up to Aut(Q) and the global
   exchange. Fully quantified target: *if (★) holds for every non-singleton part and the
   MDS hypothesis holds, then the multisets of position-labelled part types of (J; {A, C})
   and (J; {B, C}) agree up to Aut(Q) and the global exchange, provided each ordered-marked
   graph (J[M_i]; A ∩ M_i, C ∩ M_i) is determined by its ordered-marked deck among the
   colourings in its Aut-orbit data.* This is r36 Lemma 2 and Theorem 7 with components
   replaced by modules; since k ≥ 4, every card shows at least three intact parts, which is
   the situation of r36 Theorem 7 (three or more components), not of the half-swap. Example
   X (parts P_4, Q = C_5) is the test case; for P_4 the ordered-marked deck statement is a
   finite check on 4-vertex coloured graphs.
2. **RMS-prime with one degree run.** Decide by hand whether a prime CRN graph with a
   non-trivial automorphism group and every vertex interlaced exists (Godsil–Kocay
   truncations with a residual symmetry are the candidates; reading Godsil–Kocay 1982 and
   Kimble–Schwenk–Stockmeyer 1981 in full is the prerequisite, both UNVERIFIED here).
3. **Sharpen (R2) with the leaf.** Under both diameters ≤ 2 every non-adjacent pair has a
   common neighbour, so the walk-triangle value ι of r37 Theorem Q is available in every
   card; the interlacing condition can be restated with (deg, s, t) in place of deg. I did
   not do this because the brief closes vertexwise ties beyond walks and degrees.

---

# Part II (after the referee report): corrections, the modular Kelly lemma, Example X decided

Status unchanged: **sketch**, nothing checked, no Lean. Part I is left as written; where
Part II corrects it, Part II is the valid version. One more control on the same hand-built
graph (`check_modkelly.py`; one J, one C, the 80 sets of Ω; no enumeration, no sampling).
Read for this part: `referee.md` (all) and `r36_chirality/relevance/notebook.md` Lemmas 2, 3,
Theorems 4–7 (lines 112–312).

## 6. Corrections accepted from `referee.md`

1. **Short answer 1 and Claim C.** CRN alone gives only *plain* degree interlacing at every
   vertex (a neighbour w and a non-neighbour u ≠ z with deg_J(w) = deg_J(u) + 1; the unmarked
   recognition argument, with M_G = M_H trivial because both sides are J). The side and
   4-type form is a property of a counterexample to MDS (Claim B), not of CRN.
   Bullet 3 after Claim C is withdrawn in its second half: along a Kocay path of a marked map
   only "the path lies in one side" is argued; φ̂ carries G-types to H-types, so the 4-type
   in G is not constant along the path.
2. **Cor B1, corrected statement.** Assume the hypotheses of Claim B (gap, A, B ∈ Ω, the
   bijection π and all φ_u). Say J is *marked-card-rigid at z* if the marked card map φ_z of
   the MDS hypothesis extends to an automorphism of J. Then J is marked-card-rigid at z in
   each of the five listed cases, because each implies "z is not typed-interlaced". (A
   single marked card map does not give M_H = M_G; the whole hypothesis is used.)
3. **Cor B2, corrected.** The main statement stands. The "in particular" clause is replaced
   by: for each z the side that contains its witness pair (w, u) has two consecutive
   J-degrees; hence **some** side has two consecutive J-degrees. (The witness pair of
   z ∈ W^s need not lie in W^s.) The last clause stands.
4. **Claim E for M = {z}.** Hypothesis (i) is then rigidity for *marked* card maps only, which
   is weaker than card-rigidity; the special case is a slight strengthening of the
   "card-rigid" form of r35 Claim 8, not identical to it.
5. **Example X, |Aut(J)| = 320.** The script prints the order of the generated group. It is
   all of Aut(J): C_5 is prime, the five copies form a partition into modules with quotient
   C_5, so by Lemma F0 they are the maximal proper modules; every automorphism permutes
   them, inducing an element of Aut(C_5) = D_5 (order 10), and acts on each copy through an
   isomorphism P_4 → P_4 (two choices). So |Aut(J)| ≤ 2⁵·10 = 320 = |⟨generators⟩|.
6. **RMS.** (R3) is restated with ∅ ≠ U ⊊ W; CRN is stated as a consequence; the split is
   restated with the sub-case in which (★) fails everywhere. See §9, which replaces the RMS
   of §4. In RMS-prime the handles are Claim B, Cor E1 **and Claim E for arbitrary M**.
7. **Vocabulary.** In §1 of Part I, "is proved here (Lemma F0)" and "Claim B is proved in
   full" mean "argued on paper in this file". Nothing in this notebook is checked.

## 7. The modular Kelly lemma

### 7.1 Labelled quotients

Standing for §7: J and Jᶜ connected, M_1, …, M_k the maximal proper modules, Q the prime
quotient on [k] (k ≥ 4), σ_i = |M_i|, I = {i : σ_i ≥ 2}, W_I = ⋃_{i∈I} M_i. A, B, C are
**arbitrary** subsets of W here (no orbit hypothesis, no gap); 𝔍 = (J; {A, C}) and
𝔍′ = (J; {B, C}) are swap-coloured graphs on the same J.

- A **type** is an isomorphism class of ordered-bicoloured graphs (L; P, R); bar exchanges P
  and R; a type is chiral if t ≠ t̄ (r36 §2; L need not be connected here).
- The **labelling** of (J; A, C) is t = (t_i), t_i = [(J[M_i]; A ∩ M_i, C ∩ M_i)]; t′ is that
  of (J; B, C). The *flip of t at i* is t with t_i replaced by t̄_i.
- A **labelled sub-quotient** on S ⊆ [k] is (Q[S]; ℓ), ℓ a map from S to types. Two are
  equivalent if a graph isomorphism Q[S] → Q[S′] carries ℓ to ℓ′ or to ℓ̄′ (one global bar).
  For a class R and a labelling ℓ of [k], s(R, ℓ) = #{S ⊆ [k] : (Q[S]; ℓ|_S) ∈ R}.
- For i ∈ I and z ∈ M_i, the **damaged labelling** t^{i,z} is t with t_i replaced by the type
  of (J[M_i − z]; A ∩ M_i − z, C ∩ M_i − z).

**Fact 1 (cards are damaged labellings).** (a) (J; A, C) ≅ (J; B, C) or (J; C, B) as
ordered-bicoloured graphs iff t′∘q = t or t̄ for some q ∈ Aut(Q); so the class of (Q; t) under
Aut(Q) × ⟨bar⟩ is a complete invariant of 𝔍. (b) For z ∈ M_i, z′ ∈ M_{i′}, i, i′ ∈ I: the
swap-coloured cards 𝔍 − z and 𝔍′ − z′ are isomorphic iff t′^{i′,z′}∘q ∈ {t^{i,z}, bar of it}
for some q ∈ Aut(Q). No condition (★) is needed.
*Paper proof.* (b) 𝒫_z = {M_j (j ≠ i), M_i − z} is a partition of J − z into non-empty modules
with quotient Q, so by Lemma F0 it is the set of maximal proper modules of J − z; likewise
𝒫_{z′}. An isomorphism of the cards maps 𝒫_z to 𝒫_{z′}, induces q ∈ Aut(Q), and restricts on
each part to an isomorphism of ordered-bicoloured graphs after one global choice (fix or
flip type). Conversely, isomorphisms of the parts along q ∈ Aut(Q) assemble. (a) is the same
with the partition of J. ∎

**Fact 2.** A card of J at a vertex of a singleton part is not isomorphic to a card at a
vertex of a non-singleton part (proof of Claim F: the first has at most k − 1 maximal proper
modules or none, the second exactly k). So a bijection π as in the MDS hypothesis maps W_I
onto W_I, and the sub-decks {𝔍 − z : z ∈ W_I}, {𝔍′ − z : z ∈ W_I} are equal.

### Theorem MK (modular Kelly lemma)

Let 𝔍 = (J; {A, C}) and 𝔍′ = (J; {B, C}) have equal marked decks. Then:
(a) for every m < |I| and every class R of labelled sub-quotients on m positions,
    s(R, t) = s(R, t′). In particular, if |I| ≥ 2, the multisets of swap classes
    {[t_i]}, {[t′_i]} of the module labels are equal (the analogue of r36 Lemma 2);
(b) if every maximal module is non-singleton (I = [k]), then (a) holds for all m ≤ k − 1:
    the swap-labelled graphs (Q; t) and (Q; t′) are hypomorphic (equal decks of
    vertex-deleted labelled graphs, labels up to one global bar) and have equal counts of
    all proper labelled induced subgraphs;
(c) if I = [k] and Q is card-rigid at some position i_0, then 𝔍′ ≅ 𝔍, or 𝔍′ is isomorphic to
    the **module half-swap** of 𝔍 at M = M_{i_0}, the swap-coloured graph
    (J; {(A − M) ∪ (C ∩ M), (C − M) ∪ (A ∩ M)}), with t_{i_0} chiral; in the second case the
    multiset of labels on N_Q(i_0), and the multiset on the non-neighbours of i_0, are each
    invariant under bar.

*Paper proof.* (a) For a class R on m positions let Σ(R) = Σ_{i∈I, z∈M_i} s(R, t^{i,z}). By
Facts 1(b) and 2, Σ(R) is a function of the sub-deck over W_I (s(R, ·) is invariant under
Aut(Q) × ⟨bar⟩), so it is the same for t and t′. Split the sets S counted in s(R, t^{i,z}) by
i ∉ S and i ∈ S:

  Σ(R) = ω(R)·s(R, t) + Σ_{R⁺} d(R⁺, R)·s(R⁺, t).

Here ω(R) = |W_I| − (the sum of the sizes of the labels of size ≥ 2 in R): for S with
t|_S ∈ R it is Σ_{i∈I−S} σ_i, the number of cards in which S is intact. R⁺ runs over the classes
on m positions with total size one more than R, and d(R⁺, R) is the number of pairs (a
position of R⁺ with label of size ≥ 2, a vertex of that label) whose deletion turns R⁺ into
R; it depends only on the classes, because a type determines the multiset of its card
types. Since m < |I|, no S with |S| = m contains I, so ω(R) ≥ 1 whenever s(R, t) or s(R, t′) is
non-zero (the sizes σ are common to t and t′). Downward induction on the total size of R,
starting above |W|, gives s(R, t) = s(R, t′). For m = 1 the classes are the swap classes of
single labels.
(b) is (a) with |I| = k; the classes on k − 1 positions are the vertex-deleted labelled
graphs.
(c) By (b) the card of (Q; t) at i_0 is equivalent to a card of (Q; t′) at some i′, by an
isomorphism ρ : Q − i_0 → Q − i′ and one global bar. Q is card-rigid at i_0, so ρ extends to
q ∈ Aut(Q). Replace t′ by t′∘q, barred if necessary; by Fact 1(a) this does not change the
class of 𝔍′. Now t′ = t off i_0, and (a) with m = 1 gives [t′_{i_0}] = [t_{i_0}]. So t′ = t, or
t′ is the flip of t at i_0 with a := t_{i_0} chiral; by Fact 1(a) the second labelling is that
of the module half-swap. In that case compare the classes on two positions {i_0, j} for
each adjacency type α: the multisets {orb{a, t_j}} and {orb{ā, t_j}} = {orb{a, t̄_j}}, j ∈ N_α,
are equal (pairs avoiding i_0 are common). For chiral a, orb{a, l} = orb{a, l′} iff l = l′
({a, l} = {ā, l̄′} forces l = ā = l′). So {t_j : j ∈ N_α} = {t̄_j : j ∈ N_α}. ∎

Where the hypotheses enter. "Same J" gives common sizes and common Q. I = [k] (or m < |I|)
plays the role of "three or more components" in r36 Theorem 7: every counted set of
positions is intact in some card of a non-singleton part. No symmetric adjacency is used;
Theorem MK holds for tournaments and for hypergraphs with the corresponding modules. Those
structures escape before MDS (ε, the degree of the hole), as in Part I.

### Lemma C5 (a swap-labelled 5-cycle is determined by its proper sub-quotient counts)

Let t, t′ : ℤ_5 → 𝒯 be labellings of Q = C_5 by a set with an involution bar, with
s(R, t) = s(R, t′) for all classes R on at most 4 positions. Then t′ = t∘q or its bar for some
q ∈ D_5.

*Paper proof.* The card of t at 0 is the labelled path (t_1, t_2, t_3, t_4) up to reversal and
bar; t′ has an equivalent card, and after applying D_5 and bar to t′ we have t′_j = t_j for
j = 1, …, 4. The 1-position counts give [t′_0] = [t_0]. If t′_0 = t_0 we are done. Otherwise
a := t_0 is chiral and t′_0 = ā. By the 2-position argument of Theorem MK(c) (it uses only the
counts): {t_1, t_4} = {t̄_1, t̄_4} and {t_2, t_3} = {t̄_2, t̄_3} as multisets. So (E1) t_4 = t̄_1,
or (E2) t_1 ≠ t_4 both achiral; and (F1) t_3 = t̄_2, or (F2) t_2 ≠ t_3 both achiral.
- E1 and F1: let q be the reflection j ↦ −j. t∘q = (a, t̄_1, t̄_2, t̄_3, t̄_4), whose bar is t′.
- All of t_1, …, t_4 achiral (this covers E2F2, and E2F1 or E1F2 with achiral labels):
  t′ = bar(t).
- E2 and F1 with b := t_2 chiral: t = (a, p, b, b̄, r), p ≠ r achiral. The P_3-triples
  containing 0 are (0,1,2), (0,4,3) and (4,0,1). The last has the same class in t and t′
  ((r, ā, p) is the bar of (r, a, p)). So the 3-position counts give
  {[(a, p, b)], [(a, r, b̄)]} = {[(a, p, b̄)], [(a, r, b)]}. The middle label is an invariant of
  a labelled P_3 and p ≠ r, so [(a, p, b)] = [(a, p, b̄)]. The four candidate maps (identity,
  reversal, bar, both) give b = b̄; b = a = b̄; a = ā; a = b̄ = ā: all false.
- E1 and F2 with b := t_1 chiral: t = (a, b, p, r, b̄), p ≠ r achiral. The triple (4,0,1) has
  the same class in t and t′. So {[(a, b, p)], [(a, b̄, r)]} = {[(a, b̄, p)], [(a, b, r)]}. An
  equivalence between two of these paths maps the achiral end to the achiral end, so it is
  the identity or bar: [(a, b, p)] = [(a, b̄, p)] gives b = b̄ or a = ā, and
  [(a, b, p)] = [(a, b, r)] gives p = r. All false. ∎

### Corollary MK1 (quotient C_5; Example X decided)

Let J have prime quotient C_5 with all five maximal modules non-singleton (for instance
J = C_5[K], |K| ≥ 2). Then every swap-coloured graph (J; {A, C}) is determined up to
isomorphism by its marked deck among the swap-colourings of J: equal marked decks of
(J; {A, C}) and (J; {B, C}) give γ ∈ Aut(J) with γ{A, C} = {B, C}. In particular MDS holds for
(J, C, A) and every B, and (r35 Claim 7) every G with a gap pair {x, y} and such a
J = G − x − y is reconstructible (sketch).
*Paper proof.* Theorem MK(b), Lemma C5, Fact 1(a). ∎

**Example X.** J = C_5[P_4] is such a graph. So the marked decks separate all 29 symmetrised
orbitals, by a structural argument, although J is card-rigid nowhere, every vertex is
typed-interlaced, and no trace off a copy is injective on Ω. The graph G of Example X is
reconstructible on this sketch; it is not a residual instance.

Control `check_modkelly.py` (same J and C; output):

```
symmetrised orbitals off the diagonal: 29
(1) each orbital has one labelled-quotient class: True ; classes pairwise distinct: True
(2) sub-quotient counts on <= 1 positions: 29 distinct values among 29 classes
(2) sub-quotient counts on <= 2 positions: 29 distinct values among 29 classes
(2) sub-quotient counts on <= 3 positions: 29 distinct values among 29 classes
(2) sub-quotient counts on <= 4 positions: 29 distinct values among 29 classes
(3) model marked decks pairwise distinct: True ; class of {A,C} found by its deck: True
(4) quotient symmetries fixing the ordered word: 1  exchanging A and C: 0  inner automorphisms per copy fixing (A, C): [1, 1, 1, 1, 1]
    labels of (A, C) pairwise distinct up to bar: True  chiral labels: 5
```

Reading. (1) tests Fact 1(a) on the 80 sets. (2): for this C already the multiset of swap
classes of the five module labels (Theorem MK(a), m = 1) separates the 29 orbitals, so
Lemma C5 is not even needed here. (3) computes the decks only inside the labelled-quotient
model (Fact 1(b)); it is a consistency check of the model, not an independent
graph-isomorphism computation. (4): Aut(G) is trivial (every automorphism of G preserves
{x, y} by the gap, and no element of Γ fixes or exchanges (A, C)).

**Leaf conjuncts on X's G** (clause labels of r36 Proposition 10). Holding: the three metric
conjuncts (Part I); ¬N4 (the W-degrees are 9–12 and δ = 6, not two consecutive values);
¬N11 (referee: integral H1 of rank 11); ¬N13 (Aut(G) = 1, so there is no involution). Free
at the pair by r37 `leaf_clauses`: ¬N2, ¬N5, and ¬N6 at (x, y) (no automorphism exchanges
x and y). Not evaluated: N1, N3, N6 at other pairs, N7, N8, N9, N10, N12. Since Corollary
MK1 makes G reconstructible on paper, its leaf membership no longer matters for the
residual.

## 8. The sub-case in which (★) fails for every non-singleton module

Let z ∈ M_i, i ∈ I, φ : J − z → J − v, v ∈ M_{i′}, and q ∈ Aut(Q) the induced map (Fact 1). Call φ
**regular** if q(i) = i′ and **exotic** otherwise.

**Claim G.** (a) For regular φ, parts (a), (b) of Claim F hold without (★): φ agrees off M_i
with some γ ∈ Γ. If all card maps at z are regular, Claim F(c) and Cor F1 hold at z.
(b) An exotic φ exists only if some q ∈ Aut(Q) and positions j = q(i) ≠ i′, l = q⁻¹(i′) ≠ i
satisfy J[M_j] ≅ J[M_i − z], J[M_l] ≅ J[M_{i′} − v] and J[M_h] ≅ J[M_{q h}] for h ∉ {i, l}. In
particular q does not preserve the size vector σ.
(c) So if every automorphism of Q preserves σ (for instance Aut(Q) = 1, or every part of
size σ_i − 1 lies outside the Aut(Q)-orbit of i for each i ∈ I), all card maps at vertices
of non-singleton parts are regular.
(d) Theorem MK(a) does not use (★): if |I| ≥ 2 the swap classes of the module labels, and
all sub-quotient counts on fewer than |I| positions, are deck invariants in this sub-case
too.
*Paper proof.* (a) is the proof of Claim F after the line "q(i) = i′". (b) φ maps part to
part along q with the stated isomorphisms; compare sizes. (c), (d) follow. ∎

What is left of this sub-case (**RMS-exotic**): (★) fails for every i ∈ I (so the minimal
non-singleton size is 2, J has singleton parts, and every larger part has a part isomorphic
to one of its cards), **and** Q has an automorphism as in (b) for every i ∈ I. The smallest
shape is |I| = 1: J is a prime graph Q with one vertex i doubled into twins {z, t}, and
Aut(Q) moves i. Then a card map at z either extends to Γ (regular; for twins the extension
is automatic, since N(z) and N(t) agree off {z, t}) or is an automorphism q of Q = J − z with
q(i) ≠ i that carries the marks of 𝔍 − z to those of 𝔍′ − v. Theorem MK gives nothing for
|I| = 1. The fork tree of Part I is of this shape. I did not treat it further.

## 9. Outcome of Part II

**New closed class (sketch):** J with prime quotient C_5 and five non-singleton maximal
modules (Corollary MK1); it contains Example X and decides its 29 orbitals. **New
reduction (sketch):** if all maximal modules of J are non-singleton, MDS for J follows from
reconstruction of the swap-labelled quotient (Q; t) on k ≤ |W|/2 vertices (Theorem MK(b)),
and if moreover Q is card-rigid at a position, the only possible non-isomorphic hypomorph
is a single module half-swap (Theorem MK(c)). No leaf step is closed and nothing is
checked.

**RMS, corrected (replaces §4).** MDS for (J, C, A, B, ε) with A, B ∈ Aut(J)·C, A ≠ C, under:
(R0) G(A, C, ε) has the gap and satisfies Claim A(f); J, Jᶜ connected;
(R1) no vertex of J has degree δ − 1;
(R2) every vertex is typed-interlaced in G and in H;
(R3) for every z ∈ M ⊊ W such that every marked card map at z is induced by Γ off M, two
     members of Ω have the same trace off M; in particular (M = {z}) no marked card map
     extends, so J is card-rigid nowhere; and for every union U of degree-run classes with
     ∅ ≠ U ⊊ W, Γ → Aut(J[U]) is not onto or X ↦ X ∩ U is not injective on Ω;
(R4) one of:
  - **prime:** J is prime;
  - **full-module:** every maximal module is non-singleton; then (Q; t) and (Q; t′) are
    hypomorphic and not equivalent, Q ≠ C_5, and if Q is card-rigid at i_0 then (B, C) is,
    up to Γ and order, the half-swap of (A, C) at M_{i_0} with chiral label and bar-symmetric
    label multisets on N_Q(i_0) and on its complement;
  - **mixed:** singleton and non-singleton parts; the sub-quotient counts on fewer than |I|
    positions agree; every regular card map localises the discrepancy to one module
    (Claim G(a), Cor E2); a module with only regular card maps induces a CRN graph and has
    two members of Ω differing only inside it;
  - **exotic:** as in §8;
(R5) r35 N1–N3 (redundant given equal decks, kept as a checklist).
The leaf's negated conjuncts are not part of RMS; RMS is therefore stronger than the leaf
needs, and it covers the gap sub-case only (Claims C, E, F, G and Theorem MK also apply
under the r37 marking).

**Precise stopping point.** Three statements, none argued here:
- **MCS (module chirality statement).** For Q prime on k ≥ 4 vertices, a position i_0, and a
  labelling t with t_{i_0} chiral: if (Q; t) and its flip at i_0 have equal counts of all
  proper labelled sub-quotients (labels up to one global bar), then they are equivalent
  under Aut(Q) × ⟨bar⟩. Argued on paper here for Q = C_5 only (Lemma C5). It is the statement to which the
  full-module case reduces when Q is card-rigid somewhere; it is a rooted-chirality
  statement on k ≤ |W|/2 vertices, of the same kind as r36's CS, so it follows from coloured
  reconstruction and is not claimed to be easier in general.
- **RMS-prime**, and whether its hypotheses are satisfiable at all (no prime example is
  known to me that is CRN, interlaced everywhere and has two symmetrised orbitals).
- **RMS-exotic / mixed** with |I| = 1 (a prime graph with one doubled vertex).

## 10. Continuation

1. MCS for vertex-transitive prime Q, first for cycles. Fully quantified next lemma, **not
   argued here**: *for k ≥ 6 and t : ℤ_k → 𝒯 with t_0 chiral, if t and its flip at 0 have
   equal counts of all labelled sub-quotients on at most k − 1 positions (labels up to one
   global bar), then t and its flip are equivalent under D_k × ⟨bar⟩.* The pair counts give,
   as in Lemma C5, {t_j, t_{−j}} = {t̄_j, t̄_{−j}} for every distance j. Counts on 3 positions do
   not suffice for k ≥ 7: for an achiral pair p ≠ r at distance 1 and a chiral pair b, b̄ at
   distance 3, the triples {0, 1, 3} and {0, 1, −3} have the same adjacency pattern, so both
   (a, p, b) and (a, p, b̄) occur in t and in its flip. The sub-paths 0, 1, …, m and
   0, −1, …, −m are the objects to compare, by induction on m.
2. Use the cards at singleton parts (ignored by Theorem MK) to extend (a) to m ≥ |I|; this
   is what the mixed case needs, and the twin-pair shape |I| = 1 is the first test.
3. RMS-prime: Claim E with M a union of Kocay paths of the card maps at z is the only
   handle not yet tried.

---

# Part III (after the sibling line `orbitals`): N5′, the size count, and an example with (J; C) card-rigid nowhere

Status unchanged: **sketch**, nothing checked, no Lean. Read for this part:
`r38_marked/orbitals/notebook.md` §2 and O1, O2, O3, O6, O7, O8 with its treatment of
Example X (lines 39–132, 157–280), and `orbitals/check_example_x.py`, which I re-ran (output
as quoted there: (J; C) card-rigid at 10 of 20 vertices, J at none). That notebook is
unrefereed; I checked only O3(a). One more control on one hand-built graph
(`check_petersen_p4.py`, J = Petersen[P_4], n = 42).

## 11. O3 of the sibling line holds for Example X; what it changes here

**O3(a) (sibling; proof re-derived).** If every isomorphism of coloured cards
(J − z; C − z) → (J − v; C − v) extends to an automorphism of J, for one z, then MDS holds. A
marked card map τ at z of fix type preserves C. One of swap type has τC = B, so b⁻¹τ
preserves C and is again a card map of (J; C) at z. Either way τ ∈ Γ. I agree with this
argument. It is stronger than my Claims B, E, F at M = {z}, which asked for rigidity of the
marked pair or of J: my Part I missed that a marked card map is, up to an element of Γ, a
card map of the **one**-coloured graph (J; C).

**For Example X O3(a) applies**, so X was never an instance of the residual case, and my
Part II decision of its 29 orbitals (Cor MK1) is a second route to a fact the sibling line
has by a one-card argument. The 10 vertices can be named by hand with the coloured form of
Claim F(c) below: copy i is rigid exactly where (P_4; C ∩ copy i) is, which gives
(0,0), (0,3); all of copy 1 (C ∩ copy = {1, 2}); (2,2), (2,3); (3,0), (3,2); none in copy 4
(C ∩ copy = ∅). This is the list printed by the sibling's script.

**N5′ (sibling O3(d)) replaces N5 in RMS:** in a failure of MDS, (J; C) is card-rigid at no
vertex. (R3) of §9 with M = {z} should be read in this stronger form.

### Claim F^C (coloured form of Claim F)

In the setting of Claim F let c_i = [(J[M_i]; C ∩ M_i)] be the one-coloured labels and assume
(★_C): no M_j, j ≠ i, has (J[M_j]; C ∩ M_j) isomorphic to a coloured card of (J[M_i]; C ∩ M_i)
(automatic when all parts have the same size). Then for z ∈ M_i every isomorphism of
coloured cards of (J; C) at z agrees off M_i with an element of S = Γ_C, and **(J; C) is
card-rigid at z iff (J[M_i]; C ∩ M_i) is card-rigid at z.**
*Paper proof.* The proof of Claim F with coloured isomorphisms throughout: the induced
q ∈ Aut(Q) carries c_j to c_{qj} for j ≠ i, (★_C) gives q(i) = i′, the q-cycle through i gives a
coloured isomorphism λ of the two parts, and γ = φ off M_i, λ on M_i lies in S. Then γ⁻¹φ̂ is
the identity off M_i and a coloured card map of the part. ∎

**Corollary (N5′ in module language).** In a failure of MDS, for every non-singleton maximal
module M_i with (★_C), the coloured graph (J[M_i]; C ∩ M_i) is card-rigid nowhere. For
M_i ≅ P_4 this forces C ∩ M_i ∈ {∅, M_i}: each of the 14 other colour patterns on P_4 leaves
at least two coloured-card-rigid vertices (`check_p4_patterns.py`, a brute force over the 16
patterns of this one 4-vertex graph; {0}, {1}, {0,1}, {1,2} also by hand in §11). The same
script confirms that P_5 and its complement, the house, are card-rigid nowhere.

### Corollary MK2 (size count; the half-swap of Theorem MK(c) is usually impossible)

Let every maximal module be non-singleton, |A| = |B| = |C|, and let (J; {A, C}), (J; {B, C})
have equal marked decks. If Q is card-rigid at a position i_0 with
|A ∩ M_{i_0}| ≠ |C ∩ M_{i_0}| or with t_{i_0} achiral, then some γ ∈ Γ maps {A, C} to {B, C}.
*Paper proof.* By Theorem MK(c), 𝔍′ ≅ 𝔍 or 𝔍′ is isomorphic to the half-swap of 𝔍 at
M = M_{i_0} with t_{i_0} chiral. The colour classes of the half-swap have sizes
|A| − |A ∩ M| + |C ∩ M| and |C| − |C ∩ M| + |A ∩ M|, and those of 𝔍′ have sizes |B| = |C| = |A|. ∎

So, when all maximal modules are non-singleton and Q is regular (card-rigid everywhere), a
failure of MDS needs **every** label t_i to be chiral with |A ∩ M_i| = |C ∩ M_i|. Example X
is closed by MK2 at position 0 alone (label sizes (0, 2)), without Lemma C5.

**Lemma C5 also holds for Q = C_6**, with the same proof: the pair counts at distance 3
make t_3 achiral, the P_3-triples containing 0 are again {0,1,2}, {0,5,4}, {5,0,1}, and the
four cases are identical.

### Example Y (control: (J; C) card-rigid nowhere, inside every hypothesis I can test)

J = Petersen[P_4]: the Petersen graph as K(5,2) with every vertex replaced by a copy of P_4,
40 vertices. C = C_Q × P_4 with C_Q = {01, 02, 03, 12, 14}, d = 20, ε = 0, A = γC for γ ∈ Γ.
Output of `check_petersen_p4.py`:

```
Petersen prime: True
|Omega_Q| = 60  symmetrised orbitals off the diagonal: 22  by |A_Q & C_Q|: [(0, 1), (1, 1), (2, 8), (3, 10), (4, 2)]
J connected: True  J^c connected: True  J-degrees: [13, 14]
explicit colour-preserving non-extending card automorphism of (J; C) at every vertex: True
orbitals by (|A_Q & C_Q|, G has gap and both diameters <= 2): [((0, False), 1), ((1, True), 1), ((2, True), 8), ((3, True), 10), ((4, True), 2)]
delta = 20  quotient regular of degree 3 (card-rigid at every position); chiral labels are whole copies in exactly one of A, C (size difference 4)
```

Reading. The ten copies are the maximal modules (Petersen is prime; Lemma F0), so
Γ = ℤ_2 ≀ S_5 and Ω is the S_5-orbit of C_Q blown up: 60 sets, 22 symmetrised orbitals, with
ties in |A ∩ C| (8, 10 and 2 orbitals of the same intersection size), so r35 Claim 4 does not
decide. For 21 of the 22 orbitals G(A, C, 0) (n = 42) has the gap and both diameters ≤ 2, and
(x, y) is hole-swapping. C is a union of modules, so the non-extending automorphism of
P_4 − z on the copy of z preserves C: **(J; C) and J are card-rigid at no vertex**, N5′ holds,
and O3(a) of the sibling line does not apply. (C_Q was chosen by looking, on this one graph,
at the S_5-classes of position sets for one with tied intersection sizes; that is a choice
of marks on a fixed hand-built graph, not an enumeration of graphs.)

Corollary MK2 closes Example Y for every A and B: all modules are non-singleton, Petersen
is regular, and the labels are (M, M), (M, ∅), (∅, M), (∅, ∅), of which the chiral ones have
size difference 4. A ≠ C gives a position in A_Q − C_Q. So here the modular Kelly lemma does
what the one-card criteria cannot. Not examined: the sibling's O3(b) and O8 on Y, and the
leaf's negated conjuncts for these G. Since MK2 makes these G reconstructible on paper, Y is
again not a residual instance; it shows that N5′ alone does not characterise the residual.

### What a residual instance under N5′ must look like when J is not prime

Combine F^C, MK2 and Lemma C5. Suppose all maximal modules are non-singleton with (★_C),
and Q is regular. A failure of MDS needs, at every position i:
(1) (J[M_i]; C ∩ M_i) card-rigid nowhere (N5′, Claim F^C);
(2) t_i = [(J[M_i]; A ∩ M_i, C ∩ M_i)] chiral with |A ∩ M_i| = |C ∩ M_i| (MK2);
(3) Q ∉ {C_5, C_6}, and (Q; t) hypomorphic to its flip at each position (Theorem MK, Lemma C5).
(1) and (2) exclude module graphs like P_4, whose only coloured-CRN patterns are ∅ and
everything. A module shape that passes (1) and (2): K = P_5 ⊔ P̄_5 (path and house; both are
card-rigid nowhere, by the path argument and its complement) with C ∩ K one component and
A ∩ K the other. Whether some regular prime Q and labelling by such modules passes (3) is
exactly MCS for Q, which I can argue only for C_5 and C_6. I did not build or test such a
J (its G would have 10k + 2 ≥ 72 vertices), and I did not check the gap or the diameters
for it.

## 12. Outcome after Part III, and the stopping point

- Example X: covered by the sibling's O3(a) (one card), and again by Cor MK2 and by Cor MK1.
  Not a residual instance.
- Example Y: (J; C) card-rigid nowhere, gap, both diameters ≤ 2, 22 symmetrised orbitals
  with tied intersection sizes; closed by Cor MK2, not by O3(a). Not a residual instance.
- RMS (§9) with these changes: (R3) at M = {z} is N5′; in the full-module case add (1) and
  (2) above when Q is card-rigid at the position; Q ∉ {C_5, C_6}.

**Stopping point.** Unchanged in kind. For J not prime with all maximal modules
non-singleton and Q card-rigid somewhere, the missing statement is MCS for Q with labels
that are chiral, size-balanced and coloured-CRN. For J prime, and for J with singleton
modules where exotic card maps exist (§8), I have no instance satisfying N5′ and no
argument. I have **no example at all** of (J, C, A) with (J; C) card-rigid nowhere that
survives both lines' criteria; whether one exists below the size where the conjecture is
open is not something a hand-built search can settle.

Next lemma, fully quantified, not argued here: *for k ≥ 7 and t : ℤ_k → 𝒯 with every t_i
chiral, if t and its flip at 0 have equal counts of labelled sub-quotients on at most k − 1
positions (labels up to one global bar), then t and its flip are equivalent under
D_k × ⟨bar⟩.* With Theorem MK this would close every J whose prime quotient is a cycle with
non-singleton modules.
