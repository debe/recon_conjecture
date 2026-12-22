# Round 36, line "construction": can the chirality statement CS be refuted?

Thinker notebook, 2026-12-22/23. Paper research (Lean-first suspended for this round by the
brief). **Everything here is a sketch. Nothing is checked.** No graph enumeration or sampling
was used; every script in this directory builds named graphs or one named family. Claim 1
and the bounded form of Claim 2 also have a Lean draft that compiles locally without gaps
(§2, "Lean draft"); a local compile is not a checked result.

Short answer. I did not construct a counterexample to CS. The main finding is that the brief's
premise is wrong in one point: **a counterexample to CS is a counterexample to the
reconstruction conjecture after an explicit padding by false twins** (Claim 1; at most 4k + 3
vertices for a k-vertex K, and k + 3 or k + 5 vertices in the twin-free case, Claim 2). So CS
follows from RC, and a hunt for a CS counterexample is a hunt for an RC counterexample of a
specific shape. The round-35 referee's sentence "it does not follow from vertex RC" is
corrected in §5. The three mechanisms of the brief are then analysed against this: each of
them *propagates* a chiral seed and none *creates* one for graphs (§3), and the best explicit
objects are near-seeds in which the fraction of common coloured cards tends to 1 (Claim 8).
In the other direction the padding is a transfer principle: CS for a class of (K; A, C)
follows from reconstructibility of the padded graphs of that class (Lean draft
`achiral_of_levels`, no reconstruction hypothesis).

## 1. What I read

Read in this session (level stated per item):

- **R. Brignall, N. Georgiou, R. J. Waters**, *Modular decomposition and the Reconstruction
  Conjecture*, arXiv:1112.1509v2 (27 Feb 2012). **Full text** (pdftotext of the arXiv PDF,
  9 pages). Used: Thm 2.1 (uniqueness of the modular decomposition when the skeleton has more
  than 2 vertices), Thm 3.2, Lemmas 3.3–3.5, Thm 4.1 ("if some non-singleton interval I_k* and
  u ∈ I_k* have I_k* − u ∉ {I_j : j ∈ Orb_K(k*)}, then G is reconstructible", for
  |Skel| ≤ |G| − 2), Cor 4.2–4.3, Thm 4.4 (single interval of size two, skeleton in the
  family 𝒢: no pseudo-similar vertices, orbits stable under one deletion), and §5: the two
  families they leave open are "single interval of size two" and "hereditary orbits".
- **S. Ivanov**, *Nonisomorphic graphs can share an arbitrarily large fraction of their
  vertex-deleted cards*, arXiv:2608.11930v1 (12 Aug 2026). **Full text** (pdftotext, 8 pages).
  Used: the four-port selector of §2 (Lemma 2.1: its automorphisms induce exactly the even
  permutations of the ports), the general selector S_r, Lemmas 3.1–3.2, Thm 3.3 (class sizes
  (t+1, …, t+r) against the same with the first two swapped: non-isomorphic, common-card
  fraction ≥ 1 − 1/r asymptotically), and the conclusion: "every constructed pair still has
  cards outside the explicitly matched subdeck".
- **R. Taylor**, *On some reconstruction problems* (thesis abstract), Bull. Austral. Math. Soc.
  36 (1987) 527–528, doi:10.1017/S0004972700003853. **Full text of the two-page abstract.**
  Quote: Chapter 2 proves "the equivalence of the problems of reconstructing graphs, with the
  problems of reconstructing certain classes of coloured graphs", and that RC implies a
  conjecture of Harary and Manvel. The thesis itself was **not read**; which classes of
  coloured graphs, and whether the proof is the padding of Claim 1, is **UNVERIFIED**.
- **J. M. Weinstein**, *Reconstructing colored graphs*, Pacific J. Math. 57 (1975) 307–314,
  doi:10.2140/pjm.1975.57.307. **Full text** (msp.org PDF, OCR text layer, pp. 307–314).
  Colours on nodes and edges; "rr" = every refinement of the colouring is reconstructible.
  Used:
  - p. 309, after Lemma 3 (Kelly's lemma for coloured graphs): "a graph of order 3 or more is
    reconstructible if it is not connected, or it is a tree, or if it has a cut node but no end
    node" (for coloured graphs; stated as a ready extension, no proof given).
  - Prop 2: all coloured graphs of orders 3, 4, 5 are reconstructible ("by brute force", no
    details).
  - Lemma 5 and corollary: if a node colour class X induces a rigid graph and G − X is rr, then
    G is rr. Thm 8 and corollary: the same when G/X has at most two automorphisms. Thm 9: the
    same when |X| ≤ 3. Thm 10: G is rr if its nodes split into colour classes, one of size 3, 4
    or 5 and every other of size 3 or inducing a graph with at most two automorphisms.
  - The paper does **not** state that RC implies reconstruction of coloured graphs, and gives
    no non-reconstructible coloured graph of order ≥ 3.

- **J. Cooper, U. Okur**, *Polynomial reconstruction problem for hypergraphs*,
  arXiv:2312.16152. **Part**: Defs 8–15 and Thm 2.1 (pdftotext), which restate Kocay's pair
  X^n, Y^n (JCTB 42 (1987) 46–63). Kocay's own paper was **not read**. Used to rebuild the
  9-vertex pair X³, Y³ (§3.2).

Searched for and **not found**: any published non-reconstructible vertex-coloured or
bicoloured *graph* on at least 3 vertices; any paper stating CS or "a coloured graph against
its colour reversal"; the statement of Claim 1 below in print (Taylor's abstract is the
nearest hit). Not accessible: Bondy's manual (1991) and Lauri–Scapellato (search
results return the citations only), so neither was read. Bowler–Brown–Fenner 2010 (the
2⌊(n−1)/3⌋ families) is known to me only through Ivanov's paper (**secondary**).

Used from earlier digests without re-reading: Stockmeyer's tournaments T_n (i → j iff
odd(j − i) ≡ 1 mod 4, from `notes/literature/card_maps_beyond_counts.md` §2.1, which read
Egrot–Hirsch arXiv:2008.01327), Kocay's 3-graphs (same file §2.2, secondary), ACKR Cor 2.4
(`r35_repeated_card_sources.md` C1), Kocay 1984b and round 35 line C (`double_coset/`,
sections 6–9 and both referee reports).

## 2. The reduction: a CS counterexample is an RC counterexample

### 2.0 Definitions

- (K; A, C), the ordered-coloured deck, Kelly-achiral, achiral: as in the brief. k = |V(K)|,
  W = V(K). A *seed* is a (K; A, C) that is Kelly-achiral and not achiral. The *orbit
  hypothesis* is A ∈ Aut(K)·C. CS says: no seed has K connected and the orbit hypothesis.
- **Twin padding.** For a, c ≥ 0, G(a, c) is K together with a set X of a new vertices, each
  with neighbourhood A, and a set Y of c new vertices, each with neighbourhood C; X ∪ Y is
  independent. P(a, c) is the statement G(a, c) ≅ G(c, a) (as plain graphs). Note G(c, a) is
  "K with a twins on C and c twins on A". P(a, a) is trivial and P(a, c) ⇔ P(c, a).
- S = G(1, 1) = K + x(A) + y(C), x and y non-adjacent. *False twins* are distinct vertices
  with the same neighbourhood. S[x←m, y←l] = G(m, l).
- T_A = {w ∈ W ∖ (A ∪ C) : N_K(w) = A}, T_C likewise.
- RC(n): every graph on n ≥ 3 vertices is reconstructible. Known for n ≤ 13 (CLAUDE.md §2).

### Claim 1 (padding; RC implies CS, with a size bound)

Let (K; A, C) be Kelly-achiral, A ≠ C, k ≥ 2. (Neither connectedness nor the orbit
hypothesis is needed.)
(a) For all a, c: every card of G(a, c) at a vertex of K is isomorphic to a card of G(c, a) at
a vertex of K, bijectively. The remaining cards are a copies of G(a−1, c) and c copies of
G(a, c−1) on one side, and a copies of G(c, a−1) and c copies of G(c−1, a) on the other.
(b) If P(2k+2, k+1) holds, then (K; A, C) is achiral.
(c) Hence, if (K; A, C) is a seed, there is a level (a, c) with a > c ≥ 0 and
a + c ≤ 3k + 3 such that G(a, c) and G(c, a) are hypomorphic and not isomorphic: a
counterexample to RC on k + a + c ≤ 4k + 3 vertices. It is connected if K is connected and
A, C ≠ ∅.

*Paper proof.* (a) Let f : (K − z; A − z, C − z) → (K − πz; C − πz, A − πz) be the coloured card
map at z. Extend f by any bijections X → X′ and Y → Y′, where X′ (a vertices on C) and Y′
(c vertices on A) are the new vertices of G(c, a). A vertex of X has neighbourhood A − z in
G(a, c) − z, and f(A − z) = C − πz is the neighbourhood of X′ in G(c, a) − πz. The same for Y.
So the extension is an isomorphism G(a, c) − z → G(c, a) − πz. Deleting a vertex of X gives
G(a−1, c); the rest is the same bookkeeping.

(b) Put a = 2k+2, c = k+1 and let φ : G(a, c) → G(c, a) be an isomorphism. False-twin classes
are preserved by isomorphisms. In G(a, c) the class of the vertices with neighbourhood A is
X ∪ T_A (a vertex w of W has N(w) = A iff w ∉ A, w ∉ C and N_K(w) = A, because a, c ≥ 1 put X
or Y into the neighbourhood of every vertex of A ∪ C). Its size is in [2k+2, 3k+2]. The class
with neighbourhood C is Y ∪ T_C, of size in [k+1, 2k+1]. Every other class lies in W and has
size ≤ k. In G(c, a) the classes are X′ ∪ T_C (size ≥ 2k+2), Y′ ∪ T_A (size in [k+1, 2k+1]) and
classes inside W. So φ(X ∪ T_A) = X′ ∪ T_C and φ(Y ∪ T_C) = Y′ ∪ T_A; hence |T_A| = |T_C|, φ maps
the common neighbourhood A of the first class onto C, C onto A, and W₀ = W ∖ (T_A ∪ T_C) onto
itself. A and C lie in W₀. Define ψ on W by ψ = φ on W₀, any bijection T_A → T_C, any
bijection T_C → T_A. Then ψ ∈ Aut(K): pairs inside W₀ are handled by φ; a vertex t ∈ T_A is
adjacent to exactly A, and ψ(t) ∈ T_C is adjacent to exactly C = ψ(A); there are no edges
inside T_A ∪ T_C. And ψ exchanges A and C.

(c) By (b), P(2k+2, k+1) fails. Take (a, c) with a + c minimal such that P(a, c) fails;
a ≠ c, and by symmetry a > c. By minimality P(a−1, c) holds, and P(a, c−1) holds when c ≥ 1.
With (a) the two decks agree. The order k + a + c is at least k + 1 ≥ 3. ∎

*Lean draft of Claim 1 and of Claim 2 in bounded form (local compile, not checked).*
`lean/Recon/Scratch/<leaf>/r36_cs_of_rc.lean` (Scratch is gitignored; archived copy:
`r36_cs_of_rc.lean` in this directory). Imports `Mathlib`, `Recon.Basic` only. Command:
`cd lean && lake env lean Recon/Scratch/<leaf>/r36_cs_of_rc.lean` — exit 0, no errors, no
warnings, 4.0 s, 742 lines; `#print axioms` on the main theorems lists `propext`,
`Classical.choice`, `Quot.sound`. It is a **proof compilation**, not a statement probe: no
gap marker is left. Definitions of the draft (its own, not reviewed for fidelity):
`KellyAchiral K A C := ∃ σ : V ≃ V, ∀ z, ∃ e : card K z ≃g card K (σ z),
(∀ p, ↑p ∈ A ↔ ↑(e p) ∈ C) ∧ (∀ p, ↑p ∈ C ↔ ↑(e p) ∈ A)`;
`Achiral K A C := ∃ e : K ≃g K, (∀ v, v ∈ A ↔ e v ∈ C) ∧ (∀ v, v ∈ C ↔ e v ∈ A)`;
`pad K A C a c` on `V ⊕ (Fin a ⊕ Fin c)`. Theorems, all compiled:
- `pad_hypomorphic` (Claim 1(a)): Kelly-achiral, and the lower levels (a−1, c), (a, c−1) that
  exist isomorphic to their reversals ⟹ `Hypomorphic (pad K A C a c) (pad K C A a c)`.
- `achiral_of_pad_iso` (Claim 1(b)): `card V < c`, `c + card V < a`,
  `pad K A C a c ≃g pad K C A a c` ⟹ `Achiral K A C`.
- `achiral_of_reconstructible_upTo` (Claim 1(c) with the bound): if every graph on n vertices,
  3 ≤ n ≤ 4·card V + 3, is `Reconstructible`, and `2 ≤ card V`, then
  `KellyAchiral K A C → Achiral K A C`.
- `achiral_of_reconstructionConjecture`: `ReconstructionConjecture → 2 ≤ card V →
  KellyAchiral K A C → Achiral K A C`.
- `chirality_statement_of_reconstructionConjecture`: the brief's CS (hypotheses `K.Connected`,
  `∃ g : K ≃g K, g '' C = A`, `KellyAchiral K A C`) from `ReconstructionConjecture`, for every
  finite K. Connectedness is unused; the orbit hypothesis is used only for `card V ≤ 1`.
- `achiral_of_reconstructible_upTo_of_twinfree_seed` (Claim 2 with its bound, and without
  the orbit hypothesis): if no two distinct vertices of `pad K C A 1 1` (the graph S) have
  equal neighbour sets, every graph on n vertices, 3 ≤ n ≤ card V + 5, is `Reconstructible`,
  and `2 ≤ card V`, then `KellyAchiral K A C → Achiral K A C`. Parts: `twinfree_lift` (the
  only false twins of a padded graph are added twins of the same kind),
  `achiral_of_pad_iso_twinfree` (level (3, 2)), `achiral_of_pad_iso_core`.
- `achiral_of_levels` and `achiral_of_levels_of_twinfree_seed` (the transfer principle of
  Claim 3, consequence 2, with **no** reconstruction hypothesis): a Kelly-achiral (K; A, C) is
  achiral as soon as, for every level with a + c ≤ 3k + 3 (≤ 5 when S has no false twins),
  `Hypomorphic (pad K A C a c) (pad K C A a c)` implies that the two are isomorphic. So CS
  for a class of (K; A, C) follows from reconstructibility of the padded graphs alone.
- `cs_of_rc_candidate` and `cs_twinfree_candidate`: the bounded forms on `Fin n` with every
  definition of the draft inlined (only `Recon.Basic` and Mathlib names), as candidate step
  statements. The second reads: n ≥ 2, all graphs of order 3..n + 5 reconstructible, A ≠ C,
  no vertex outside A ∪ C with neighbourhood A or C, no two vertices with the same colours
  and the same neighbourhood, equal ordered-coloured decks ⟹ an exchanging automorphism
  (`twinfree_seed_of` turns the three conditions on K into "S has no false twins").
- Anchors: `anchor_one_point_seed` (the one-point seed is Kelly-achiral and not achiral, so
  `2 ≤ card V` is needed), `anchor_edge_achiral`, `anchor_path_not_achiral`,
  `anchor_path_not_kellyAchiral` (neither predicate is constant).
The Lean argument for (b) is shorter than the paper one: φ maps the common neighbourhood
inl A onto inl C and inl C onto inl A (two pigeonhole steps on the sizes), hence
N′(φ(inr s)) = N′(inr s) for every new vertex s; so for every set N the old vertices v with
N′(φ(inl v)) = N are as many as the old vertices w with N′(inl w) = N, and any bijection ψ of
V with N′(inl ψ(v)) = N′(φ(inl v)) is an exchanging automorphism of K. T_A and T_C never
appear.

*The case k = 1.* (point; {u}, ∅) is Kelly-achiral (its only card is empty) and not achiral.
Its padding is the star K_{1,a} plus c isolated vertices, and the first failing level is
(1, 0): K₂ against 2K₁, the n = 2 anchor of `Basic.lean`. So the reduction reproduces the one
known failure of RC from the one degenerate seed; for k = 2 there is no seed (the two
one-point cards force the colours {A-only, C-only}, and the swap of the two vertices is an
automorphism of K₂ and of 2K₁).

*Where symmetric adjacency is used.* Nowhere. Claim 1 is a formal reduction and holds for
digraphs and hypergraphs with the same proof (twins exist in every relational structure). It
does not say CS is true; it says CS is no weaker a target for refutation than RC. In the
digraph world, where seeds exist, the reduction can be watched working: for the Stockmeyer
seed (T_n; odd, even) of §3.1 the first failing level is (1, 0), and
`check_stockmeyer_seed.py` prints "isomorphic False, common cards 3 of 3 / 5 of 5 / 9 of 9"
for n = 1, 2, 3. These are digraph versions of Stockmeyer's pairs on 2ⁿ + 1 points.

### Claim 2 (twin-free case: the two shapes)

Let (K; A, C) be Kelly-achiral with the orbit hypothesis, and let S have no false twins
(equivalently: A ≠ C, T_A = T_C = ∅, and K has no false twins with the same colours).
(i) S[x←2] and S[y←2] are hypomorphic. They are isomorphic iff x and y are similar in S.
(ii) If x and y are similar in S, then S[x←3, y←2] and S[x←2, y←3] are hypomorphic. They are
isomorphic iff some automorphism of S exchanges x and y, iff (K; A, C) is achiral.
So a seed with S twin-free gives a counterexample to RC on k + 3 vertices (when x, y are not
similar in S) or on k + 5 vertices (when they are similar but not exchangeable). (The Lean
draft has the k + 5 form without the orbit hypothesis: the induction over all levels with
a + c ≤ 5 replaces it.) With RC(13):
**there is no such seed with k ≤ 8.** For general K, Claim 1 with RC(13) only gives k ≥ 3.

*Paper proof.* (i) Level (2, 1). Cards at K by Claim 1(a). The two cards at X are G(1, 1) = S
on both sides. The card at y is G(2, 0) and on the other side G(0, 2); these are isomorphic by
g ∈ Aut(K), gC = A (orbit hypothesis). In S[x←2] the only false-twin class with more than one
vertex is {x, x′} (two old vertices are twins in S[x←2] iff they are twins in S). An
isomorphism S[x←2] → S[y←2] maps {x, x′} to {y, y′} and induces an automorphism of S with
x ↦ y; conversely such an automorphism lifts.
(ii) Level (3, 2). Cards at K by Claim 1(a); cards at X are G(2, 2) on both sides; cards at Y
are G(3, 1) and G(1, 3), isomorphic iff x ~ y in S by the argument of (i) with a class of
size 3. The classes of sizes 3 and 2 force an isomorphism to induce an automorphism of S with
x ↦ y and y ↦ x; it restricts to an automorphism of K = S − x − y that exchanges
A = N(x) and C = N(y). ∎

*The orbit hypothesis is not an extra assumption under RC.* Without it, G(1, 0) = K + x(A) and
G(0, 1) = K + x(C) are hypomorphic (cards at K by Claim 1(a); the card at x is K on both
sides). If they are isomorphic, G(2, 0) and G(0, 2) are hypomorphic, and when K + x(A) and
K + x(C) have no false twins they are isomorphic iff A ∈ Aut(K)·C. So a Kelly-achiral
(K; A, C) that violates the orbit hypothesis gives, in the twin-free case, a counterexample to
RC on k + 1 or k + 2 vertices. The Stockmeyer seed is of this kind (level (1, 0)).

*What the orbit hypothesis is.* View (S; x, y) as a graph with two distinguished vertices.
Its 2-pointed cards at w ∈ K are the coloured cards of (K; A, C). The two remaining cards
match those of (S; y, x) iff some isomorphism S − x → S − y maps y to x, i.e. iff A ∈ Aut(K)·C.
So **CS is exactly: a 2-pointed graph (S; x, y), x and y non-adjacent, S − x − y connected,
with the same 2-pointed deck as (S; y, x), has an automorphism exchanging x and y.** For
tournaments this form is empty (the arc xy is reversed by any exchange and is visible in
every card at K), which is the remark on Claim 2 of round 35; the set form (K; A, C) is the
one that has tournament seeds.

**Relation to Brignall–Georgiou–Waters.** When S is indecomposable, S[x←2] is their open
family "single interval of size two" with a skeleton outside 𝒢 (x and y are removal-similar
in S: S − x = K + y(C) ≅ K + x(A) = S − y; if they are not similar they are pseudo-similar,
which 𝒢 excludes). S[x←3, y←2] with Orb_S(x) ⊋ {x, y} is their open family "hereditary
orbits": Thm 4.1 needs an interval I_k* − u outside the orbit's list, and here the lists are
{K̄₃, K̄₂, K₁, …} at x and y, with K₁ present because the orbit contains a vertex of K. For
every other level (a, c) with a > c ≥ 1 their Thm 4.1 applies (take k* = y when c ≥ 3, k* = x
when c ≤ 2 and a ≥ 4 or (a, c) = (3, 1)), in agreement with Claim 1: those levels are not
hypomorphic for a seed. So **seeds live exactly in the two families BGW leave open.**

**Pointed form (the same argument with one class).** If RC holds, S has no false twins, and
the pointed decks {(S − w, x) : w ≠ x} and {(S − w, y) : w ≠ y} agree, then x ~ y in S:
S[x←2] and S[y←2] are then hypomorphic. This is the one-point version of CS and is the
simplest RC-shape this line produces: *duplicate x against duplicate y*.

### Claim 3 (second shape: pendant paths)

G⟨a, c⟩ = S plus a pendant path with a new vertices at x and one with c new vertices at y.
Under Kelly-achirality and the orbit hypothesis, a seed gives a level ⟨a, c⟩ at which G⟨a, c⟩
and G⟨c, a⟩ are hypomorphic and not isomorphic; if S has minimum degree ≥ 2 this level is
⟨1, 0⟩ (x, y not similar in S) or ⟨2, 1⟩.

*Paper proof.* Cards at K as in Claim 1(a). The card at x is (K + y(C) + path) ⊔ P_a, matched
through g with the card at the vertex carrying the a-path on the other side; here the orbit
hypothesis is used. The card at the j-th path vertex is G⟨j−1, c⟩ ⊔ P_{a−j}. So ⟨a, c⟩ is
hypomorphic once P⟨j, c⟩ (j < a) and P⟨a, j⟩ (j < c) hold. For a > c + |S| and c > |S| the two
longest maximal pendant paths are the padded ones and have different lengths, so an
isomorphism maps x ↦ y, y ↦ x and V(K) onto V(K). Take a minimal failing level. ∎

*Consequences.* (1) These graphs are separable **with end vertices**, the class Bondy 1969
leaves open; the twin-padded graphs are 2-connected when S is. Each known theorem's exception
class contains the padded seeds, as it must. (2) **Transfer.** If 𝒞 is a class of
reconstructible graphs closed under attaching pendant paths (or under adding false twins) and
S ∈ 𝒞, then CS holds for (K; A, C). With the literature facts of CLAUDE.md §3 (all UNVERIFIED
in this repository): S outerplanar; S with disconnected complement (a class closed under
false twins, reconstructible because the deck of the complement is the complement of the
deck), for example when a co-component of K lies inside A ∩ C. (3) With Yang 1988
(UNVERIFIED): CS already follows from RC for 2-connected graphs.

Control `check_path_padding.py`: on the digraph seed (T₂; odd, even), which violates the orbit
hypothesis, level ⟨1, 0⟩ has 5 of 7 common cards; the two missing ones are the cards at x and
y, exactly where the proof uses the orbit hypothesis.

### Claim 4 (where a seed cannot be)

(a) If some coloured card map f_z extends to an automorphism of K (in particular if K is
regular, or card-rigid at one vertex), then (K; A, C) is achiral. So vertex-transitive,
Cayley and Paley-type K are excluded outright; a seed is card-rigid nowhere (round 35,
Claim 11).
(b) If some g ∈ Aut(K) with gC = A has g²C = C (for example g an involution, or
|Aut(K)·C| = 2), the pair is achiral. So a seed with the orbit hypothesis has |Aut(K)·C| ≥ 3.
(c) If all coloured card maps of a seed are restrictions of elements of a group Γ acting on a
superset Ω ⊇ V(K) (K = Y₀[F] for a Γ-invariant graph Y₀ on Ω), then |Γ| ≥ 2^{k−1}.

*Paper proof.* (a) f̂ = f_z ∪ (z ↦ πz) is an automorphism with f̂(A − z) = C − πz and
f̂(C − z) = A − πz; |A| = |C| (the deck determines the size of each colour class for k ≥ 2)
gives z ∈ A ⇔ πz ∈ C and z ∈ C ⇔ πz ∈ A. For regular K the
neighbours of z are the vertices of degree d − 1 in K − z, so every card map extends.
(b) gA = g²C = C; if the orbit is {C, A}, g permutes it and moves C. (c) Apply ACKR Cor 2.4 to the subset
F̃ = {(v, colour of v)} of Ω × {4 colours} under Γ: the Γ-orbit of F̃ is determined by its
1-deck when 2^{|F̃|−1} > |Γ|. (ACKR was read in full in an earlier round; the application to a
coloured set is mine.) ∎

Reading of (c): group-induced seeds are of "edge-reconstruction type" (K a line-graph-like
induced subgraph of a graph with a huge group, k ≤ log₂|Γ| + 1). For Γ = S_m on pairs this is
the regime below Müller's bound.

### Claim 9 (cases of CS that follow from Weinstein 1975, without RC)

(K; A, C) with its four colours (A-only, C-only, both, neither) is a node-coloured graph and
(K; C, A) is a second colouring of the same K with the same deck when the pair is
Kelly-achiral. So CS holds for (K; A, C) whenever that coloured graph is reconstructible in
Weinstein's sense (his definition: G ≅ H whenever H has the same nodes and H − x ≅ G − x for
each x; a "node colour class" is the set of nodes of a colour or of a set of colours). By
the statements listed in §1 this covers: 3 ≤ k ≤ 5 (k ≤ 2 has no seed with A ≠ C in one
orbit); K a tree; K with a cut vertex and no end vertex; and, by the corollaries of Thm 8
and Thm 9 applied to X = A ∖ C and then to X = C ∖ A, every K for which each of A ∖ C, C ∖ A
has at most 3 vertices or induces a graph with at most two automorphisms, and the coloured
graph K − (A Δ C) is rr (for example a tree, a disconnected graph of order ≥ 3, or any
coloured graph of order 3, 4 or 5). In particular **the pointed-pair case A = {a}, C = {c}
reduces to K − a − c being rr.**
*Status.* A reading of a published paper, not re-derived here. The tree, disconnected and
cut-vertex items are stated there without proof ("extend readily"), Prop 2 "by brute force";
Thm 8–9 have proofs there, which I read but did not check line by line.

## 3. The three mechanisms, transported

### 3.1 Stockmeyer: a doubling tower over a two-point seed

**Claim 5 (the structure of T_n).** Let (T; O, E) be a 2-coloured tournament (E = complement
of O) and D(T) the tournament on two copies T₁, T₂ with u₁ → v₂ iff u and v have the same
colour (v₂ → u₁ otherwise), coloured by (T₁, T₂).
(a) T_n = D(T_{n−1}; odd, even), with copy 1 = odd labels, copy 2 = even labels.
(b) If (T; O, E) is Kelly-achiral, so is (D(T); T₁, T₂).
(c) (D(T); T₁, T₂) is achiral iff (T; O, E) is.
(d) The seed is T₁ = one arc: (arc; tail, head) is Kelly-achiral for the trivial reason that
its cards are single points, and not achiral because an arc has no automorphism.
So (T_n; odd, even) is a Kelly-achiral, non-achiral coloured tournament for every n ≥ 1.
Its two classes are complementary, so an automorphism mapping one onto the other would
exchange them; hence the orbit hypothesis fails for every n (and Aut(T_n) is trivial for
n ≤ 4 by the script). Stockmeyer's objects refute the tournament analogue of **CS without the
orbit hypothesis**, not of CS as stated. Whether the orbit-form analogue fails for
tournaments I could not decide (§4).

*Paper proof.* (a) odd(2d) = odd(d) gives the two copies; for 2a − 1 and 2b the difference
2(b − a) + 1 is ≡ 1 mod 4 iff a ≡ b mod 2. (b) Let f : T − z → T − w reverse colours. The map
u₁ ↦ f(u)₂ (u ≠ z), v₂ ↦ v₁ is an isomorphism D(T) − z₁ → D(T) − w₂ that exchanges the copies:
u₁ → v₂ iff col u = col v; the image pair has v₁ → f(u)₂ iff col v = col f(u) iff
col v ≠ col u, so f(u)₂ → v₁ iff col u = col v. The card at z₂ is symmetric.
(c) An exchanging automorphism is u₁ ↦ f₁(u)₂, v₂ ↦ f₂(v)₁ with f₁, f₂ ∈ Aut(T) and
col f₂(v) ≠ col f₁(u) iff col u = col v for all u, v; this forces one of f₁, f₂ to reverse
colours. (d) is immediate. ∎

`check_stockmeyer_seed.py` output: for n = 1, 2, 3, 4 "|Aut| = 1; common coloured cards
2 of 2, 4 of 4, 8 of 8, 16 of 16; exchanging automorphism: False"; "T_n == D(T_{n−1})
literally: True" for n = 2, 3, 4.

**Claim 6 (what breaks for graphs).** Let (K; col) be a vertex-coloured graph with colour set
Q, M a 0/1 matrix on Q, and D_M(K) two copies of K with u₁ ~ v₂ iff M[col u, col v], coloured
by (K₁, K₂). Put R(u) = row of M at col u and S(u) = column of M at col u.
(a) If M is symmetric, the copy exchange u₁ ↔ u₂ is an automorphism: D_M(K) is achiral.
(b) A card at z₁ can only be matched by a map K₁ − z → K₂ − w, K₂ → K₁ whose second part is an
automorphism h of K. With Aut(K) trivial: (D_M(K); K₁, K₂) is Kelly-achiral iff the coloured
graphs (K; R) and (K; S) are hypomorphic, and achiral iff R = S.
(c) If the lifting of Claim 5(b) is used with a colour reversal c ↦ c̄ (u₁ ↦ f(u)₂, v₂ ↦ v₁, f
reversing), then M[c, d] = M[d, c̄] for all c, d, hence M is constant on each cycle
(c, d) → (d, c̄) → (c̄, d̄) → (d̄, c). For the colour set of CS (A-only and C-only exchanged, "both"
and "neither" fixed) every cycle contains the transposed pair, so M is symmetric and (a)
applies; for two colours M is constant. For tournaments the same identity reads
M[c, d] = conv M[d, c̄] and has the non-constant solution of Claim 5, because going once around
the cycle applies conv twice.
(d) *A twisted pattern does exist with an auxiliary invariant bit, and it still cannot
start.* For Q = {α, γ} × {0, 1} with the reversal on the first coordinate, the pattern
M[(c,0),(d,1)] = [c = d], M[(d,1),(c,0)] = [c ≠ d], M constant on equal bits, satisfies the
identity of (c) and is not symmetric: the bit plays the part of the arc direction. But the
tower then needs a seed in which both bit values occur, hence a seed with k ≥ 2.
(e) *Rainbow lemma.* Let (K; col) have pairwise distinct vertex colours and let τ be a
permutation of the colours such that (K; col) and (K; τ∘col) have the same deck. If k ≥ 3
(any binary structure), or k = 2 and K is a graph, then the vertex permutation induced by τ
is an automorphism. For k = 2 and K an arc it is not.

So the step of the tower exists for graphs only in the form (b): it turns a
non-reconstructible coloured pair (K; R), (K; S) into a seed one level up. **The tower
propagates a seed and cannot start.** Tournaments start at the arc, a rigid two-point
structure with an empty deck; a graph on two points has the swap. By Claim 1 a graph seed at
any level is already a counterexample to RC.

*Paper proof.* (a) is immediate. (b) K₂ is whole in the card and must map onto a whole colour
class of p vertices, so the target vertex is in copy 2 and the map is as stated. The cross
condition is M[col u, col v] = M[col h(v), col f(u)]; with h = id it says R(u) = S(f(u)) for all
u ≠ z, i.e. f is a card map (K; R) − z → (K; S) − w. The card at z₂ gives the inverse
condition. (c) Substitute col f(u) = c̄, h = id; the cycles are (α,α),(α,γ),(γ,γ),(γ,α);
(α,β),(β,γ),(γ,β),(β,α); (β,ν),(ν,β); and fixed points. (d) The cycle of ((c,0),(d,1)) is
((c,0),(d,1)), ((d,1),(c̄,0)), ((c̄,0),(d̄,1)), ((d̄,1),(c,0)); it does not contain the transposed
pair ((d,1),(c,0)), so the two cycles may carry different values. (e) The card maps are forced
to be restrictions of the vertex permutation induced by τ, and every pair of vertices lies in
a card when k ≥ 3. For k = 2 the cards are points and τ is the swap, which preserves an edge
and reverses an arc. ∎

Item (e) is the exact place where symmetric adjacency enters this mechanism: **the two-point
level.** Every tower over a one-point seed (the only seed whose deck is empty) passes through
a level whose vertices are told apart by their copy index, and there a graph is achiral while
an arc is not. From three points on, tournaments and graphs behave alike in (e).

**Claim 7 (carry-circulant graphs: one card, and no more).** Γ_n is the graph on {1, …, 2ⁿ}
with i ~ j iff odd(|j − i|) ≡ ±1 mod 8 (n ≥ 3), p = 2ⁿ, q = p/4.
(a) The cyclic shift σ : i ↦ i + 1 (mod p) changes exactly two pairs: σ(Γ_n) has the edge
{1, 3q+1} and not {1, q+1}, Γ_n the reverse. So σ is an isomorphism Γ_n − p → Γ_n − 1 that
does not extend: the Stockmeyer carry transports to graphs as a one-star defect.
(b) The reflection ρ : i ↦ p + 1 − i is an automorphism (adjacency depends on |j − i|). It
exchanges odd and even labels, so (Γ_n; odd, even) is achiral. This is forced for every graph
whose adjacency is a function of the difference: f(d) = f(−d) is symmetric adjacency.
(c) For the classes 0 and 2 mod 4 (and 1 and 3 mod 4), μ = σρ : i ↦ p + 2 − i is a
colour-exchanging automorphism of the single card Γ_n − 1 that does not extend.

*Paper proof.* (a) odd(d ± p) ≡ ± odd(d) mod 8 unless v₂(d) ≥ n − 2; v₂(d) = n − 1 gives odd part
1 on both sides; v₂(d) = n − 2 is d = ±q, ±3q, where odd(q) = 1 and odd(3q) = 3. On a coset
{a, a+q, a+2q, a+3q} (1 ≤ a ≤ q) Γ_n has the path a, a+q, a+2q, a+3q and both pairs at
distance 2q. The shift moves the missing pair {a, a+3q} of the coset of q to {1, q+1}, while
Γ_n misses {1, 3q+1} there; all other cosets are mapped onto each other with their paths.
(b), (c): direct. ∎

`check_carry_circulant.py` (the family "odd(|j−i|) mod 2^m ∈ S" for five choices of (m, S),
n = 3, 4, 5, colour classes = pairs of residue classes mod 2, 4, 8): |Aut| = 2 except one
case with 4; the shift defect is one star in every case (for mod 8, n = 5: pairs (1, 9),
(1, 25)); every colouring is either achiral with all cards common, or has **exactly 1 common
card** (the classes exchanged by μ), or none. No line is flagged Kelly-achiral and not
achiral. Explanation: Γ_n = D_M(Γ_{n−1}; residues mod 4) with M[r, s] = [s − r ∈ {0, 3}], which
is not symmetric; by Claim 6(b) the next level needs card maps of Γ_{n−1} that rotate the
residues mod 4 at **every** vertex, and the shift supplies one. A rotation of order 4 does not
close up the way the order-2 reversal does in Claim 5(b): the maps out of copy-2 cards would
need a parity-reversing automorphism of Γ_{n−1} acting as a rotation on residues, and the only
non-trivial automorphism is a reflection.

**A third transport: the twist by the anti-automorphism.** T_n is self-converse (ρ reverses
every arc), so B[i][j] = [i → ρ(j)] is a symmetric matrix: a graph Σ_n with loops, that is, a
graph with a distinguished vertex set L (i ~ j iff odd(p + 1 − i − j) ≡ 1 mod 4). A sum rule,
unlike a difference rule, has no built-in reflection, so Claim 7(b) does not apply. But a
card of Σ_n deletes row k and column ρ(k) of T_n, which is not a card of T_n, so Stockmeyer's
card maps do not act. `check_twisted_stockmeyer.py` (n = 2, …, 5; classes L, its complement,
residues mod 2 and mod 4; loops kept as a colour or forgotten): Σ_n has trivial automorphism
group for n ≥ 3, and for n = 3, 4, 5 **no** pair of classes has even one common coloured
card. The twist produces a rigid graph, not a seed.

### 3.2 Kocay's 3-uniform hypergraphs

Construction taken from Cooper–Okur (Defs 9–13): X = Γ + x₀·L₀, Y = Γ + x₀·L₁, an apex whose
link is a graph on ℤ/2ⁿ joining residue classes mod 4 as {1,2},{3,0} or {1,0},{2,3}; Kocay's
proof was not read. In the present language this is level (1, 0) of a padding, with the
colour of Γ being a *graph* (the link), not a vertex set.

`check_kocay.py` rebuilds the 9-vertex pair (n = 3; Γ³ has 20 triples, X³ and Y³ have 28) and
prints: "X iso Y: False; common cards (plain 3-graphs): 9 of 9" (Kocay's statement for
n = 3, reproduced); "with the apex marked: X iso Y: False; common cards at the 8 non-apex
vertices: 8 of 8"; |Aut Γ³| = 2. So the card maps can be taken to fix the apex: **(Γ³; L₀) and
(Γ³; L₁) are a link-coloured seed** (same Γ³, two colourings by a graph on its vertices,
equal coloured decks, not isomorphic). It violates the orbit hypothesis (X ≇ Y), like the
Stockmeyer seed. For the literal analogue of CS (two vertex classes) the script tries every
pair of unions of one or two residue classes mod 4 as (A, C), on Γ³ and on X³: no pair is
Kelly-achiral and not achiral; the best non-achiral ones have 4 of 8 common coloured cards on
Γ³ (classes 0 and 2, or 1 and 3) and 0 of 9 on X³. So Kocay's objects, like Stockmeyer's,
refute a coloured analogue without the orbit hypothesis and with the colour that the arity
offers (a link graph), not the analogue of CS as stated. What can be said exactly about the
seed mechanism:

**Claim 8′ (parity seeds need arity).** Let Γ₀ ≤ ℤ₂^m be the even-weight vectors acting on
Ω = [m] × {0, 1} by flipping coordinates. Two transversals of opposite parity are inequivalent
and have the same Γ₀-1-deck (deleting any point frees the parity). A Γ₀-invariant *k-ary*
relation on Ω restricted to a transversal can depend on the parity only if m ≤ k: for m > k
some e_i + e_l ∈ Γ₀ flips one coordinate of a k-set and fixes the others. So this seed exists
on m = 2 points for binary relations (edge against non-edge, the n = 2 failure of RC, with
different K on the two sides), on m = 3 points for 3-graphs, and for a *coloured binary*
structure with the same K on both sides only if a two-point structure is rigid: an arc.
Graphs have neither a third index to hold the parity nor a rigid pair. ∎

### 3.3 Chiral groups: A_r against S_r, and near-seeds

Regular K is excluded by Claim 4(a), so a chiral group can only enter through a non-regular K
whose automorphism group induces a chiral group on some classes. Ivanov's selector is exactly
this (even permutations only), and it gives the best explicit objects I have.

**Claim 8 (near-seeds: the fraction of common coloured cards tends to 1).** Let r ≥ 4 be
even, S_r Ivanov's selector, s ≥ 3, a = (s, s, s, s+1, s+2, …, s+r−3), K = S_r(a) (port i
replaced by an independent class P_i of a_i false twins), A = P₁, C = P₂. Then K is connected,
A ∈ Aut(K)·C, no automorphism of K exchanges A and C, and the ordered-coloured decks of
(K; A, C) and (K; C, A) share at least Σ_{j≥4} a_j = (r−3)s + (r−3)(r−2)/2 of the
k = rs + (r−3)(r−2)/2 + C_r cards. For fixed r the fraction tends to (r − 3)/r as s → ∞.

*Paper proof, from Ivanov's Lemmas 3.1–3.2 (read, not re-derived).* Isomorphisms between
blown-up selectors are exactly the even port permutations σ that match class sizes, extended
by bijections of classes. Orbit hypothesis: σ = (1 3 2) maps P₂ to P₁ and preserves sizes.
Achirality needs an even size-preserving σ with σ(1) = 2, σ(2) = 1; sizes force σ to fix every
j ≥ 4, so σ = (1 2), odd. Card at a vertex of P_j, j ≥ 5: a_j − 1 = a_{j−1}, so (1 2)(j−1 j) is
even and size-preserving on the card and exchanges P₁, P₂. For j = 4 use (1 2)(3 4). ∎

`check_selector_nearseed.py` (r = 4, where the fraction is small but everything is
computed): selector of order 16 with |Aut| = 12; for a = (2,2,2,3), (3,3,3,4), (1,1,1,2):
"A in Aut.C: True, exchanging automorphism: False, common coloured cards 3/21, 4/25, 2/17",
all at P₄. So the common cards are exactly the predicted ones there. The same script tests
Claim 1(a) and the bookkeeping of Claim 2 on these non-achiral graphs: the padded pairs at
levels (2, 1) and (3, 2) are non-isomorphic and share 6/24, 6/26 (a = (2,2,2,3)) and 7/28,
7/30 (a = (3,3,3,4)) cards, exactly the predicted numbers (lifted cards at P₄, plus the cards
at the twins whose lower level is isomorphic).

Reading. Chirality here is the sign of a permutation; a deletion inside a large class
"heals" it by creating a tie. The cards that never heal are those at the selector's own
vertices (and at the three equal classes). A seed is a core in which **every** vertex heals,
and by Claim 1 that is a counterexample to RC. Ivanov's conclusion says the same about his
pairs. Consequence for proof attempts: no argument for CS can work from a (1 − ε)-fraction of
the coloured cards, for any ε > 0; it must use the cards at the vertices that define the
chirality.

## 4. Outcome

**No counterexample to CS, and a precise reason why none is cheap.**

1. (Claims 1–3; Claim 1 and the k + 5 form of Claim 2 with a Lean draft that compiles
   locally without gaps, not checked) A seed on k vertices yields non-reconstructible graphs K + twins on at most
   4k + 3 vertices; with S twin-free, on k + 3 or k + 5 vertices, of the explicit forms
   S[x←2] against S[y←2], or S[x←3, y←2] against S[x←2, y←3]; equivalently with pendant paths.
   So RC ⇒ CS, with or without connectedness and the orbit hypothesis. With RC(13) (McKay,
   a literature fact, not a checked step) there is no seed with S twin-free and k ≤ 8.
   Transfer principle (Lean draft `achiral_of_levels`): CS for a class of (K; A, C) follows
   from reconstructibility of the padded graphs alone, without RC.
2. (BGW) These graphs are exactly members of the two decomposable families that
   Brignall–Georgiou–Waters leave open. CS is, up to twin technicalities in the cards, the
   reconstruction problem for those families restricted to a colour reversal.
3. (Claims 5–7, 8′) Stockmeyer's and Kocay's towers propagate a seed and start from a
   degenerate one (the arc; a triple). For vertex-coloured graphs the propagation step exists
   only in the form "non-reconstructible coloured pair ⇒ seed one level up"; the symmetric
   cross pattern removes the twist, and a two-point graph has the swap. The carry structure
   itself does transport (a one-star defect of the shift), and yields exactly one common card.
4. (Claim 8) Explicit non-achiral (K; A, C) with the orbit hypothesis and a fraction of
   common coloured cards tending to 1.
5. Sanity tests of the brief. Tournaments: (T_n; odd, even) refutes the analogue of CS
   without the orbit hypothesis (script, n ≤ 4; paper argument for all n). Its two classes are
   complementary, so the orbit hypothesis fails there for every n, and the orbit-form
   analogue is **not decided**. A tournament has odd-order Aut, so
   the orbit form says "A = gC ≠ C implies the two decks differ". One family tried by script
   (`check_cyclic_stockmeyer.py`): m = 3 or 5 copies of (T_n; odd, even) in a circle, arcs
   between copies by "same parity" or by "different parity", rotation of order m as
   automorphism, C any union of the 2m blocks (copy, parity), A any rotate of C. For
   (m, n) = (3, 1), (3, 2), (3, 3), (5, 1) and both patterns: |Aut| = m and **no pair has even
   one common coloured card** (60, 60, 60, 2040 pairs). Heuristic reason: a card leaves m − 1
   copies whole and rigid, so the card map is the identity inside them and a permutation of
   the copies that reverses a circular order; the Stockmeyer twist is then needed between two
   whole copies, where no punctured copy supplies it. Hypergraphs: Kocay's
   9-vertex pair is a link-coloured seed with the apex fixed (script); its vertex-class
   colourings by residue classes are not seeds; the orbit-form analogue is **not decided**.

Scripts (all in this directory, all hand-built objects): `cstruct.py` (exact coloured
isomorphism by refinement and individualisation; cross-checked against networkx in
`check_padding_controls.py`), `check_stockmeyer_seed.py`, `check_carry_circulant.py` (49 s),
`check_selector_nearseed.py`, `check_padding_controls.py`, `check_path_padding.py`,
`check_twin_step.py`, `check_kocay.py`, `check_twisted_stockmeyer.py`,
`check_cyclic_stockmeyer.py` (19 s). `check_twin_step.py` tests Claim 1(b) on 18 hand-built
(K; A, C) (paths, stars, cycles, a spider, a double star, the round-35 graph; several with
T_A, T_C ≠ ∅): "G(2k+2, k+1) ≅ G(k+1, 2k+2)" agrees with "achiral" in all 18, with the padded
isomorphism decided both by `cstruct.iso` and by `tools/search/small_graphs.canon`.
`check_padding_controls.py` output in short: C₅ control achiral, all levels isomorphic; the
round-35 graph K₁₂ (Aut = ℤ₃, A = {t₁}, C = {t₀}): P(1,0), P(2,0) true, P(2,1) false with 3 of
15 common cards (the three twin-side cards, as Claim 2(i) predicts when the K-cards differ);
K₁₂ − ℓ₀ − ℓ₁ with x = ℓ₀, y = ℓ₁: P(2,1), P(3,1) true (x ~ y by the rotation) and P(3,2) false
with 5 of 15 common cards (Claim 2(ii)).

**Precise stopping point.** The missing object is a connected graph S without false twins and
two non-adjacent vertices x, y such that the 2-pointed decks of (S; x, y) and (S; y, x) agree
and no automorphism exchanges x and y. Any such S has at least 11 vertices (k ≥ 9, by Claim 2
and McKay's verification up to 13 vertices), is not
regular, has x and y removal-similar, and S[x←2] or S[x←3, y←2] is then a counterexample to
RC inside BGW's open families. I have no construction, and no proof that none exists; the
second would be a proof of RC for those families.

## 5. Corrections to round 35 and to the brief

- `referee_2.md`, "The sharpened missing statement", item (iii): "a failure of the statement
  is not a counterexample to the vertex reconstruction conjecture in general … It does not
  follow from vertex RC". By Claim 1 it does follow from RC. The referee's observation that
  the *half-swap* pair needs recognisable x, y stays correct; the padding replaces x and y by
  twin classes of different sizes, which are recognisable for free.
- Brief, "A counterexample to CS is not by itself a counterexample to the reconstruction
  conjecture": true literally, false after padding. CS is a consequence of RC, so the fleet
  may aim at it as a lemma without risk of chasing a false statement unless RC is false; but
  it is not a small lemma (item 2 of §4).
- Round 35 §9 suggested trying odd-order Aut(K) first. That remains the most rigid case: in
  the class-size mechanism of Claim 8 a healed card needs a port permutation that exchanges
  two classes, which has even order, so an odd-order selector group heals no card at all (the
  round-35 graph K₁₂ has 0 of 12). The near-seeds need a group of even order without the
  exchange (A_r), and there all but a vanishing fraction of the cards are blind to the
  obstruction.

## 6. Continuation

1. **Use the padding as a tool, not only as an obstruction.** Claim 1 with one class says:
   under RC, pointed graphs are reconstructible. In the leaf's language, recognisability of a
   vertex or of an ordered pair can be bought by false twins. Check whether the padded graphs
   G(2, 1), G(3, 2) of a leaf configuration stay inside the leaf's class. Adding a false twin
   of a non-isolated vertex keeps G and its complement connected and of diameter ≤ 2, so the
   first three conjuncts survive; the remaining negated clauses of the leaf were not
   examined. If they survive too, the half-swap case can be attacked through S[x←2] against
   S[y←2] with BGW's Lemmas 3.3–3.5 available. Note the direction: the padded graphs are
   larger than S (k + 3 or k + 5 against k + 2), so this is not an induction step downwards.
2. **Formal handoff.** Claim 1 and the bounded Claim 2 compile locally in full (§2, "Lean
   draft"). It is a Scratch draft: not a step, not gated, definitions not fidelity-reviewed.
   Intended use: (i) a conditional root step "RC ⟹ CS", or better the bounded form
   "reconstructibility up to order k + 5 ⟹ CS for twin-free S on k + 2 vertices", if the
   fleet wants CS recorded as a consequence of the root conjecture. The statement must
   inline `KellyAchiral`, `Achiral` and `pad`, since a statement file carries one Prop. The
   draft was **not** run through `gate.py precheck`; a scan for the forbidden tokens of
   CLAUDE.md §6 finds none except the substring `class` inside the tactic name `classical`
   and the word "classes" in comments, and the draft uses `def` and `noncomputable def` for
   the card isomorphisms. (ii) The helpers `cardIso`, `hypomorphic_of_iso` (hypomorphism is
   invariant under isomorphism for arbitrary vertex types) and `iso_of_reconstructible_upTo`
   (reconstructibility transported from `Fin n` to a finite type) are reusable.
   Next fully quantified missing statement: *every graph on n vertices, 3 ≤ n ≤ 13, is
   reconstructible* is a literature fact (McKay), not a checked step; with it,
   `achiral_of_reconstructible_upTo_of_twinfree_seed` gives CS for twin-free S and k ≤ 8.
   Without it the draft is a pure implication. The level (2, 1) refinement of Claim 2(i)
   (order k + 3 when x and y are not similar) is not formalised.
3. **Read** Taylor's thesis chapter 2 (the "certain classes of coloured graphs") to see whether
   Claim 1 is his statement. If it is, cite it; if his classes are narrower, Claim 1 is a
   small extension. Weinstein 1975 does not contain it.
4. **Seeds, if one wants to keep hunting.** The only place left by §3 is a core in which every
   vertex heals a sign-type obstruction. By Claim 4(c) a group-induced seed has |Γ| ≥ 2^{k−1},
   which points to line-graph-like K below Müller's bound; those are small, and Claim 2 with
   RC(13) removes them when S is twin-free and k ≤ 8. Beyond that I see no structured family
   to try.
