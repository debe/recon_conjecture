# Round 37, line "leaf_clauses": what the leaf's negated clauses force at a repeated non-twin pair

Status: **sketch**. Nothing here is checked and no part of the frozen leaf is closed. "Paper
argument" means an argument written out in this file and not yet refereed. Three control
scripts (`check_free_witness.py`, `check_pair_clauses.py`, `check_r1a_shapes.py`; three
hand-built graphs on 8, 8 and 14 vertices, no enumeration, no sampling) are sanity tests of
Claims 1–7a, 10, 15(a), (d), (f), 17(a), (c) and 18(a) on those graphs, and evidence for
nothing else. No Lean was written (Lean-first is suspended
for this round by the brief).

Short answer.
1. **No contradiction, and the reason is explicit.** At a repeated non-twin pair (x, y), in
   **every** graph: N2 and N5 are false at the pair (Claims 6, 8) and N11 is false outright
   (Claim 10: e_x − e_y and 1_{N(x)∖y} − 1_{N(y)∖x} are two independent integral-H1 vectors).
   N6 at the pair is false unless an automorphism exchanges x and y, and N13 is false
   outright unless an involutive automorphism does (Claims 7, 10). If some card isomorphism
   at x does not extend to an automorphism of G (always the case when x, y are not similar),
   N1 at degree d and N3, N12 at x and y are false, and the "non-extending map" conjunct of
   N4 and N7 holds (Claim 4, "free witnesses"). These negated clauses are consequences of
   the pair and cannot contribute to a contradiction.
2. **What the leaf does force at the pair** is ¬N9 (which contains ¬N2, ¬N6, ¬N8 at the
   pair, Claim 7): a phantom, which at a repeated pair is a one-vertex re-attachment
   (G − x) + N* not isomorphic to G, with the degree multiset of G and again |R| cards
   isomorphic to G − x (Claim 9). A non-isomorphic hypomorph would be such a phantom, so
   ¬N9 cannot exclude R1 without a reconstruction argument. Exactly (Claim 16): N9(u, v)
   says that G is determined by its keys and by the sub-deck of cards at the vertices
   lying in a copy of G − {u, v}; a contradiction from ¬N9(x, y) alone would be a
   reconstruction statement from fewer cards than the deck.
3. **Structure obtained.**
   - R1 = R1a ∪ R1b (Claim 3). R1a: some card map does not exchange the holes; the R1
     witness is θ⁻¹(x) itself, G − {x, y} has ≥ 3 copies, and the Kocay path has length ≥ 2
     with degrees given by Claim 1(d). R1b: every card map exchanges the holes; G has the
     round-35 double-coset form, with a three-way split by Γ_A = Γ_C and t² ∈ Γ_C.
   - Extension-rigid (E-type) pairs versus the rest (Claims 4, 5).
   - **Copy-uniqueness replaces the gap** (Claims 11, 14). If {x, y} is the only pair whose
     deletion leaves a graph isomorphic to J (U), every hypomorph is G(B, C, ε) with
     B ∈ Γ·C, with no degree hypothesis. If moreover there is no **exotic witness triple**
     (H2: no z and {p, q} ≠ {x, y} among the R1 witnesses and x, y such that G − {z, p, q}
     is a card of J with the card degrees and bit of {x, y}), the cards are marked as well:
     round-35 Claim 7(a)–(c) and round-36 Lemma 1 hold with "U and H2" in place of the gap,
     with no repeated card needed. So an R1 pair with U and H2 poses the same
     swap-coloured deck problem as R2, and round-36 Corollary 8a applies to it. The
     obstruction to a degree-type marking in R1 ∩ U is exactly the exotic witness triples.
   - Twins (Claim 12): at a twin pair no phantom is a twist; a leaf graph with twins u, v
     has at least |P(u, v)| ordered pairs outside P(u, v) whose deletion gives G − {u, v}.
     Twin-freeness of the leaf stays undecided.
   - **Normal form of a hypomorph without the gap and without U** (Claim 18). The copy
     balance Δ = (copies of J inside the F-card vertices) − (copies of J inside the other
     vertices lying in a copy) is a deck invariant. If Δ ≥ 1, every hypomorph is
     F + x(σ⁻¹(N_F(m′)) ∪ β_m·m) for two vertices m, m′ of F whose deletion leaves J and an
     isomorphism σ : F − m → F − m′; G itself is (m, m′) = (y, a_θ).
   - **Normal form of R1a** (Claim 17): G has a card map G − x → G − y not exchanging the
     holes iff G = G_J(a, b, τ₀, c, ε): attach x to τ₀(N_J(a)) ∪ c·b and y to τ₀⁻¹(N_J(b)) ∪ c·a
     for an isomorphism τ₀ : J − a → J − b of two cards of J.
   - R1a, minimal case (Claim 15: one card map, exactly the three forced copies of J): a
     hypomorph is G(B, C, ε) with B ∈ Γ·A (mixed, as G), or G(B, C, ε) with B ∈ Γ·C, or
     G(B, A, ε) with B ∈ Γ·A (pure; never isomorphic to G). Excluding the pure shapes is the
     re-pairing problem in normal form.
   - Without the gap and without U (Claims 17, 18): the non-exchanging case has the normal
     form G = G_J(a, b, τ₀, c, ε) (one isomorphism τ₀ between two cards of J, two bits); the
     copy balance Δ is a deck invariant, and for Δ ≥ 1 every hypomorph is
     F + x(σ⁻¹(N_F(m′)) ∪ β_m·m) for two vertices m, m′ of F whose deletion leaves J.
4. **No marking from the clauses.** Every object forced by the clauses lives in G. None
   recognises {x, y} in a card of a hypomorph. The marking of Claim 14 comes from
   hypotheses on G (U and H2), not from the leaf.

## 1. What I read

- `CLAUDE.md` §1–3, `docs/lean-first.md`, `r37_nogap/brief.md`, `notes/rounds/28.md`, `35.md`,
  `36.md`, `37.md` (full text).
- The leaf's Lean statement, from `python3 tools/desk.py status <leaf>` (full text; every
  clause quoted below is copied from it, with `deg v` for `(G.neighborSet v).ncard`,
  `G − {..}` for `G.induce ({..}ᶜ : Set (Fin n))`, and binder types dropped).
- `r36_chirality/relevance/notebook.md`: §2, Lemma 1, Propositions 8–10, Theorem 11 (full
  text of those parts). Proposition 10 read N1, N2, N4, N5, N6, N9 at a **gap** pair; I use
  its clause labels N1–N13.
- `…__no_triple_window/t2.md` §0–§6 (round 13: slices, phantoms, Proposition SUB, Lemma RP,
  Lemma DI, Theorem R). An unrefereed sketch; where I use it I say so.
- `deep/ideas_r28/algebraic.md` (full text) and `structural.md` §0–Idea 1: the "swap lemma"
  (e_u − e_v and d_uv lie in 𝒰^⊥ when G − u ≅ G − v) is stated there from checked pieces;
  Claim 10 re-derives it directly and reads N11, N13 with it.
- Checked proofs: only the outline (lemma names) of `L_…__pointed_pair_symmetric`. I did
  **not** read the other checked proof files; every claim below is derived from the clause
  text of the leaf statement, not from a checked proof.
- Literature from memory, **UNVERIFIED** here: Harary–Palmer (1966) and Kocay (1984) on
  pseudosimilar vertices (the construction G* − u₀ used in the controls); Kelly's lemma for
  induced subgraphs on fewer than n vertices (a version is checked on main as
  `…disconnected__kelly_induced_count`; I did not compare its exact statement with the use
  in Claim 11); the cofactor formula for closed walks at a vertex (standard linear algebra,
  argued in Claim 2 as far as needed).

## 2. Definitions and notation

G is a graph on V, |V| = n, m = |E|, F := G − x. x ≠ y with G − x ≅ G − y;
Θ := Iso(G − x, G − y) ≠ ∅. d := deg x. ε := [x ~ y]. J := G − {x, y}, A := N(x) ∖ {y},
C := N(y) ∖ {x}, Γ := Aut(J), Γ_A, Γ_C the setwise stabilisers. **Non-twin**: A ≠ C.
G(B, C, ε) is the graph on V inducing J with N(x) ∩ J = B, N(y) ∩ J = C and bit ε (round 35).

For θ ∈ Θ: a_θ := θ⁻¹(x) ∈ V ∖ {x}, b_θ := θ(y) ∈ V ∖ {y}, N := N(x) ⊆ V ∖ {x},
N′_θ := θ⁻¹(N(y)) ⊆ V ∖ {x}. O_a := {a_θ : θ ∈ Θ} (an orbit of Aut(F)).
R := {z : G − z ≅ F} (so x, y ∈ R, |R| ≥ 2).

- θ **extends** if θ(N(x)) = N(y), i.e. N′_θ = N. Then θ ∪ (x ↦ y) is an automorphism of G
  (for v ≠ x: x ~ v ⟺ v ∈ N ⟺ θv ∈ N(y) ⟺ y ~ θv). The same definition for any
  isomorphism G − u → G − u′, including u = u′.
- u is **extension-rigid**, u ∈ E, if every isomorphism G − u → G − u′ (every u′, including
  u′ = u) extends. (`t2.md` §5.4 attributes "every card isomorphism extends" to Zinchenko;
  UNVERIFIED.)
- **Kocay path** of θ: y = p₀, p_{i+1} = θ(p_i), ending at p_l = x (θ is a bijection
  V ∖ {x} → V ∖ {y}, so the arcs v → θv form one path from y to x and cycles). l = 1 iff
  θ(y) = x iff a_θ = y ("θ exchanges the holes"). c_s := [p₀ ~ p_s], 1 ≤ s ≤ l; c_l = ε.
- **Gap**: no w ∉ {x, y} with deg w ∈ {d − 1, d, d + 1}. **R1**: not gap.
- **U** (unique copy): {x, y} is the only 2-set whose deletion leaves a graph isomorphic to J.
- **U₃**: every 3-set T ⊆ V such that G − T is isomorphic to a card J − w of J (some w ∈ J)
  contains {x, y}. Equivalently: in every card G − z, z ∉ {x, y}, the only 2-set whose
  deletion leaves a card of J is {x, y}, and in G − x (G − y) every such 2-set contains y (x).
- For u ≠ v: P(u, v) := {(p₁, p₂) : p₁ ≠ p₂, ∃ e : G − p₁ ≅ G − u with e(p₂) = v};
  Q(u, v) := {(p₁, p₂) : p₁ ≠ p₂, G − {p₁, p₂} ≅ G − {u, v}}. P ⊆ Q. P_K, Q_K: the same sets
  of pairs of a graph K, measured against the cards of G.
- **Integral H1**: integer vectors f on V with Σ_v f(v)·(A_G^k 1)(v) = 0 for all k and
  Σ_{deg v = j} f(v) = 0 for all j (the f of clauses N11 and N13).

Clause labels (the negated conjuncts of the leaf in order; a leaf graph makes each false):
N1 `∃ u, ∀ x y x' y', …` (pure degree class); N2 `∃ u v, u ≠ v ∧ (∀ T …) ∧ ∀ g, ∃ h, …`
(unique copy, factorising); N3 `∃ u, ∀ j, … ∨ …` (level half-pure); N4
`(∃ d, ∀ x, deg x = d ∨ deg x = d + 1) ∧ …` (narrow two-card); N5 (asymmetric pointed pair);
N6 `∃ u v, u ≠ v ∧ (∃ κ …) ∧ …` (symmetric pointed pair); N7 `∃ a b : ℤ, …` (unique switch);
N8 `∃ u v w, …` (triple window); N9 `∃ u v, u ≠ v ∧ ∀ K, …` (phantom); N10 `∀ D, …` (mate);
N11 (walk-degree corank one); N12 `∃ x, ∀ w, … → δ = 0` (walk-rigid apex); N13 `∃ τ`
(integral-H1 involution). "N3(u)" means the body of N3 at that u, and so on.

## 3. Claims

### Claim 1 (card maps: degrees, the image a, the Kocay path)

(a) deg y = d.
(b) For v ≠ x: deg θv − [θv ~ y] = deg v − [v ~ x]. Hence deg a_θ = d − ε + [a_θ ~ x].
(c) θ restricts to an isomorphism G − {x, v} → G − {y, θv} for every v ≠ x. In particular
    G − {x, a_θ} ≅ J and G − {y, b_θ} ≅ J.
(d) On the Kocay path, [p_i ~ p_j] = c_{j−i} for 0 ≤ i < j ≤ l; the reversal p_i ↦ p_{l−i} is
    an automorphism of G[p₀, …, p_l]; and
    deg p_i = d + Σ_{s=1}^{i} c_s − Σ_{s=l−i+1}^{l} c_s.
(e) If a_θ ≠ y for some θ, then a_θ witnesses R1 and J has at least three copies
    ({x, y}, {x, a_θ}, {y, b_θ} are distinct pairs). So a gap pair has O_a = {y}, and U
    implies O_a = {y}.

*Paper argument.* (a) |E(G − x)| = m − deg x. (b) θ preserves degrees of the cards, and
deleting x lowers the degree of v by [v ~ x]. For v = a_θ: deg x − ε = deg a_θ − [a_θ ~ x].
(c) Restriction. (d) θ preserves adjacency between two vertices different from x, so
[p_s ~ p_t] = [p_{s+1} ~ p_{t+1}] whenever s, t < l; iterate from (0, j − i). The reversal sends
the pair (i, j) to (l − j, l − i), same difference. By (b),
deg p_{i+1} = deg p_i − [p_i ~ p_l] + [p_{i+1} ~ p₀] = deg p_i − c_{l−i} + c_{i+1}; sum.
(e) By (b), deg a_θ ∈ {d − 1, d, d + 1}, and a_θ ∉ {x, y}. If a_θ ≠ y then b_θ ≠ x, and the
three pairs are distinct. ∎

Symmetric adjacency: (a) (an edge at x is counted once; for tournaments the arc count of a
card does not give the score of the deleted vertex), (b) (deletion lowers a degree by 0 or
1; false for 3-uniform hypergraphs), (d) (the reversal: [p_i ~ p_j] is symmetric in i, j;
this is the lemma four round-35 scouts found).

### Claim 2 (level balance and walk balance of N and N′_θ)

Let θ : G − u → G − u′ be an isomorphism (u = u′ allowed), F = G − u, N = N(u),
N′ = θ⁻¹(N(u′)).
(a) For every k: #{v ∈ N : deg_F v = k} = #{v ∈ N′ : deg_F v = k}. Hence also
    #{v ∈ N ∖ N′ : deg_F v = k} = #{v ∈ N′ ∖ N : deg_F v = k}, and N(u), N(u′) have the same
    multiset of G-degrees.
(b) For every k: Σ_{v ∈ N} w_k(v) = Σ_{v ∈ N′} w_k(v), where w_k(v) is the number of walks of
    length k in F starting at v.
(c) u and u′ start the same number of walks of each length in G, and the same number of
    closed walks.

*Paper argument.* (a) For v ≠ u, deg v = deg_F v + 1_N(v) and deg θv = deg_F v + 1_{N′}(v)
(Claim 1b). deg u = deg u′, so the multisets {deg v : v ≠ u} and {deg w : w ≠ u′} are equal:
with a_k, a′_k the two counts and n_k = #{v : deg_F v = k}, the number of vertices of degree k
is n_k − a_k + a_{k−1} = n_k − a′_k + a′_{k−1} for all k; induction on k from a_{−1} = a′_{−1} = 0.
Subtract the common part N ∩ N′. G-degrees on N(u) are deg_F + 1, on N(u′) they are
deg_F(θ⁻¹·) + 1.
(b), (c) Formal power series in t. Let c_u(t) count closed walks at u in G, e_u(t) the walks
from u that never return to u, f_u(t) all walks from u, W the walks of G, W_F those of F. A
walk that visits u splits uniquely at its first and last visit into (a non-returning walk
from u, reversed) · (a closed walk at u) · (a non-returning walk from u), so
W = W_F + e_u² c_u; and f_u = c_u e_u. Also c_u(t) = [(I − tA_G)⁻¹]_{uu} =
det(I − tA_F) / det(I − tA_G) (adjugate). G − u ≅ G − u′ gives W_{G−u} = W_{G−u′} and
c_u = c_{u′}, hence e_u² = e_{u′}², and e_u = e_{u′} because both have constant term 1; then
f_u = f_{u′}. Finally e_u(t) = 1 + t Σ_k t^k Σ_{v∈N} w_k(v), and transporting by θ,
e_{u′}(t) = 1 + t Σ_k t^k Σ_{v∈N′} w_k(v). ∎

Symmetric adjacency: (a) as in Claim 1; (b) the reversal of the first segment and the
symmetric matrix in the adjugate formula.

### Claim 3 (the two ways R1 can occur; normal form in R1b)

- **R1a: O_a ≠ {y}.** Some θ has a_θ ≠ y. Then R1 holds with w = a_θ, J has ≥ 3 copies (so U
  fails), and the Kocay path of θ has l ≥ 2 with the degrees of Claim 1(d). If moreover
  y ∉ O_a, then a_θ and y are pseudosimilar in F (F − a_θ ≅ F − y by Claim 1c, and no
  automorphism of F maps one to the other, because O_a is an Aut(F)-orbit); this is the
  brief's non-hole-swapping case.
- **R1b: O_a = {y} and some w ∉ {x, y} has degree in {d − 1, d, d + 1}.** Every θ exchanges
  the holes, so t := θ|_J ∈ Γ and tC = A, and conversely every g ∈ Γ with gC = A gives a
  card map: Θ|_J = {g ∈ Γ : gC = A} = tΓ_C. Aut(F) = Γ_C (extended by y ↦ y). G = G(A, C, ε)
  with A ∈ Γ·C as in round 35; the R1 witness w is unrelated to the card map. Three cases:
  (i) Γ_A ≠ Γ_C: some automorphism of F (and of G − y) does not extend;
  (ii) Γ_A = Γ_C and t² ∉ Γ_C: every automorphism of F extends, no θ ∈ Θ extends, x and y
       are not similar, and t normalises Γ_C;
  (iii) Γ_A = Γ_C and t² ∈ Γ_C: every map in Θ ∪ Aut(F) extends, and t ∪ (x ↔ y) is an
       automorphism of G exchanging x and y (E-type relative to the pair).

*Paper argument.* Claim 1(e), (c). In R1b, θ(y) = x, so θ maps V ∖ {x, y} to itself, and for
w ∈ J: w ∈ C ⟺ w ~ y ⟺ θw ~ x ⟺ θw ∈ A. Conversely g ∪ (y ↦ x) is an isomorphism
G − x → G − y when gC = A. Every automorphism of F fixes y (O_a is an orbit), hence is
g ∪ (y ↦ y) with g ∈ Γ_C, and it extends iff gA = A. So "all of Aut(F) extends" is
Γ_C ⊆ Γ_A, i.e. Γ_C = Γ_A (they are conjugate by t). θ = tg, g ∈ Γ_C, extends iff tgA = C;
under Γ_A = Γ_C this is tA = C, i.e. t²C = C. ∎

Control (`check_pair_clauses.py`, output of 2026-12-23: `ALL CHECKS PASS`): variant
`chiral3` (n = 8, |Aut G| = 2) is an R1b pair of case (i) with x, y not similar and none of
its 4 card maps extending; `mirror3` (n = 8, |Aut G| = 4) is R1b, case (i), with an
exchanging automorphism (2 of 6 card maps extend); `chiral5` (n = 14) is R1a with l = 3.
Θ|_J = {g : gC = A} is confirmed for the first two. No instance of case (ii) or (iii) was
built.

So the gap hypothesis does three separate things in rounds 35–36: it forces O_a = {y}
(which survives in R1b), it gives the normal form of every hypomorph (which survives under
U, Claim 11), and it marks {x, y} in every other card (which does not survive).

### Claim 4 (free witnesses at a non-extending card map)

Let θ : G − u → G − u′ be an isomorphism (u = u′ allowed) that does **not** extend. Then, in
any graph G (no leaf hypothesis):
(i) N1(w) is false for every w with deg w = deg u;
(ii) N3(u) and N3(u′) are false;
(iii) N12(u) and N12(u′) are false;
(iv) the last conjunct of N4 and of N7 holds with (u, u′, α) = (u, u′, θ).

Clause texts used.
N1: `∃ u, ∀ x y x' y', deg x = deg u → deg x' = deg u → x ≠ y → x' ≠ y' →
Nonempty (G − {x, y} ≃g G − {x', y'}) → (G.Adj x y ↔ G.Adj x' y')`.
N3: `∃ u, ∀ j, (∀ y, G.Adj u y → deg y = j + 1 → ∀ x' y', deg x' = deg u → x' ≠ y' →
Nonempty (G − {u, y} ≃g G − {x', y'}) → G.Adj x' y') ∨ (∀ y, y ≠ u → ¬ G.Adj u y → deg y = j →
∀ x' y', deg x' = deg u → x' ≠ y' → Nonempty (G − {u, y} ≃g G − {x', y'}) → ¬ G.Adj x' y')`.
N12: `∃ x, ∀ w, (∀ y, w 0 y = 1) → (∀ k y, w (k + 1) y = ∑ z, Set.indicator {z | G.Adj y z ∧
y ≠ x ∧ z ≠ x} (w k) z) → ∀ δ, δ x = 0 → (∀ y, G.Adj x y → δ y = 0 ∨ δ y = -1) → (∀ y,
¬ G.Adj x y → δ y = 0 ∨ δ y = 1) → (∀ j, ∑ y, Set.indicator {y | {z | G.Adj y z ∧ z ≠ x}.ncard
= j} δ y = 0) → (∀ k, ∑ y, δ y * w k y = 0) → δ = 0`.
N4, N7, last conjunct: `∃ u u', ∃ α : G − {u} ≃g G − {u'}, ∃ x : ({u}ᶜ), G.Adj u x.1 ∧
¬ G.Adj u' (α x).1` (in N7 with u′ bound outside).

*Paper argument.* N ≠ N′ and |N| = |N′|, so N ∖ N′ ≠ ∅. Take v₁ ∈ N ∖ N′ and j := deg_F v₁. By
Claim 2(a) there is v₂ ∈ N′ ∖ N with deg_F v₂ = j. Then u ~ v₁, deg v₁ = j + 1, u′ ≁ θv₁;
u ≁ v₂, v₂ ≠ u, deg v₂ = j, u′ ~ θv₂; and θ restricts to G − {u, v_i} ≅ G − {u′, θv_i}, with
θv_i ≠ u′ and deg u′ = deg u.
(i) x := u, y := v₁, x′ := u′, y′ := θv₁ violate the body of N1 at any w of degree deg u.
(ii) At u and this j, (y, x′, y′) = (v₁, u′, θv₁) refutes the first disjunct and
(v₂, u′, θv₂) refutes the second. For u′ use θ⁻¹, which does not extend either.
(iii) Put x := u and δ := 1_{N′} − 1_N on V ∖ {u}, δ(u) := 0. The w of the clause is forced:
w k y is the number of k-walks of F from y, for y ≠ u. δ ∈ {0, −1} on N(u) and {0, 1} off it;
the level sums vanish by Claim 2(a) (for y ≠ u the set `{z | G.Adj y z ∧ z ≠ x}` has deg_F y
elements; y = u contributes δ(u) = 0); the walk sums vanish by Claim 2(b); δ ≠ 0.
(iv) x := v₁. ∎

**Corollary 4a.** ¬N1, ¬N3 and ¬N12 constrain a graph only at extension-rigid vertices: N3(u)
and N12(u) can hold only for u ∈ E, and N1 can hold only at a degree all of whose vertices
are in E. If E = ∅ these three conjuncts of the leaf are automatic.

**Corollary 4b (extra conditions under which no such pair is in the leaf).** Let G have a
non-extending card isomorphism into u′ (for example a repeated pair with x ∉ E, u′ = y).
(1) If all degrees of G lie in {d₀, d₀ + 1} and vertices of equal degree have isomorphic
cards, then N4 is true and G is not in the leaf. (2) If Σ_{t~v} deg t = a·deg v + b for all v
(integers a, b) and a − deg u′ is not an eigenvalue of A_G, then N7 is true and G is not in
the leaf. So in the leaf, a two-walk-linear graph with a repeated pair outside E has the
eigenvalue a − d. (The second conjunct of N7, `∀ f : Fin n → ℤ, (∀ x, ∑ y, Set.indicator
(G.neighborSet x) f y = (a − deg u') * f x) → f = 0`, says a − deg u′ is not an eigenvalue:
a rational eigenvector can be scaled to an integer one.)

Control (`check_free_witness.py`, output of 2026-12-23: `ALL CHECKS PASS`). One hand-built
graph: G* on 15 vertices u_i, v_i, w_i (i mod 5) with edges u_i u_{i+1}, v_i u_i, v_i u_{i+1},
w_i v_i, w_i u_{i+2} (|Aut G*| = 5), G := G* − u₀ (n = 14, |Aut G| = 1), x = u₁, y = u₄. Then
d = 4, ε = 0, x and y are not twins and not similar, there is exactly one card map θ, it
does not extend (|N ∖ N′| = 3), a_θ = u₂ has degree 5 = d + 1 (an R1a pair with y ∉ O_a), and
l = 3. The script confirms Claim 1(b), (d), Claim 2(a), (b) and the clash pairs of (i), (ii)
for this θ. It shows the hypothesis of Claim 4 is not vacuous; the graph is not claimed to
be in the leaf (its metric conjuncts were not looked at).

### Claim 5 (extension-rigid pairs: normal form)

Let x ∈ E and G − x ≅ G − y. Then
(a) y ∈ E, and x, y are similar in G; R = Aut(G)·x.
(b) Aut(F) = {π|_F : π ∈ Aut(G), πx = x}, and N(x) is Aut(F)-invariant.
(c) For N* ⊆ V ∖ {x}: F + x(N*) ≅ G iff N* = N(x). For any repeated pair (E or not) the
    number of N* with F + x(N*) ≅ G is |R|·|Aut(F)| / |Aut(G)|, and x ∈ E iff it is 1.
(d) In a leaf graph: there is N* ≠ N(x) with the level counts and the walk sums of N(x) in F
    (¬N12(x)); F + x(N*) has the degree multiset of G and is **not** isomorphic to G.
(e) In a leaf graph: there are j, a neighbour y₁ of x of degree j + 1 and a non-neighbour y₂
    of degree j, and pairs (x′, y′), (x″, y″) with deg x′ = deg x″ = d, x′ ≁ y′, x″ ~ y″,
    G − {x, y₁} ≅ G − {x′, y′}, G − {x, y₂} ≅ G − {x″, y″}, such that **no** isomorphism
    G − x → G − x′ maps y₁ to y′ and none G − x → G − x″ maps y₂ to y″. If x′ ∈ R one may take
    x′ = x, and then y₁, y′ are pseudosimilar in F on opposite sides of N(x).

*Paper argument.* (a) Each θ ∈ Θ extends to π with πx = y. An isomorphism ψ : G − y → G − z
is (ψθ)θ⁻¹, a composite of maps that extend, and extension is closed under composition and
inverse. z ∈ R gives an extending map G − x → G − z. (b) Automorphisms of F are card maps
x → x. (c) Let φ : F + x(N*) → G be an isomorphism and z := φ(x). φ|_F : G − x → G − z is a
card map, so φ(N(x)) = N(z); also φ(N*) = N(z). For the count: the pairs (z, ψ), z ∈ R,
ψ : G − z ≅ F, number |R|·|Aut(F)|; each gives the attachment ψ(N(z)), and every attachment
giving G arises so; Aut(G) acts freely on the pairs by π·(z, ψ) = (πz, ψπ⁻¹), and two pairs
give the same attachment iff ψ′⁻¹ψ extends, i.e. iff they are in one orbit. (d) ¬N12(x)
gives δ ≠ 0; N* := the set with 1_{N*} − 1_N = δ; the level condition gives the degree
multiset (reverse of Claim 2a); (c). (e) ¬N3(x); an isomorphism G − x → G − x′ with y₁ ↦ y′
would extend and give [x ~ y₁] = [x′ ~ y′]. If x′ ∈ R, apply an automorphism of G mapping
x′ to x. ∎

Reading: at an E-type pair G "uses the card F once"; at any other repeated pair a card map
produces a second attachment N′ ≠ N with F + N′ ≅ G, and that is why its clauses are free.
Control: the count of (c) is confirmed on the two 8-vertex graphs (4 = 2·4/2 and 3 = 2·6/4
attachments).

### Claim 6 (N2 is false at every repeated non-twin pair)

Clause: `∃ u v, u ≠ v ∧ (∀ T : Finset (Fin n), Nonempty (G − {u, v} ≃g G.induce T) → T =
{u, v}ᶜ) ∧ ∀ g : G − {u, v} ≃g G − {u, v}, ∃ h : G − {u, v} ≃g G − {u, v}, (∀ x, G.Adj v (h x).1
↔ G.Adj v x.1) ∧ (∀ x, G.Adj u (g (h x)).1 ↔ G.Adj u x.1)`.

If G − x ≅ G − y and A ≠ C, then N2(x, y) and N2(y, x) are false.

*Paper argument.* Suppose the unique-copy conjunct holds at {x, y}. By Claim 1(e), a_θ = y
and t := θ|_J ∈ Γ with tC = A (Claim 3). At (u, v) = (x, y) take g := t: if hC = C and
(th)A = A then hA = t⁻¹A = C, so A = h⁻¹C = C. At (y, x) take g := t⁻¹: if hA = A and
(t⁻¹h)C = C then hC = tC = A, so C = A. ∎

(Round 36 Proposition 10 read N2 at a gap pair as "U and Γ = Γ_A Γ_C"; with A ∈ Γ·C and A ≠ C
this is never satisfied. For twins the clause is not vacuous: it reads U and Γ = Γ_C.)
Control: `check_pair_clauses.py` confirms that no h exists for g = t, in both orders, on
the two 8-vertex graphs.

### Claim 7 (N6 at the pair needs an exchanging automorphism; N6 and N8 lie inside N9)

Clause N6: `∃ u v, u ≠ v ∧ (∃ κ : G − {u} ≃g G − {v}, ∀ z, z.1 = v → (κ z).1 = u) ∧
{p | p.1 ≠ p.2 ∧ Nonempty (G − {p.1, p.2} ≃g G − {u, v}) ∧ ¬ ∃ e : G − {p.1} ≃g G − {u}, ∀ z,
z.1 = p.2 → (e z).1 = v}.ncard < {p | p.1 ≠ p.2 ∧ ∃ e : G − {p.1} ≃g G − {u}, ∀ z, z.1 = p.2 →
(e z).1 = v}.ncard ∧ ∀ g : G − {u, v} ≃g G − {u, v}, ∀ x, deg (g x).1 = deg x.1`.

(a) If N6(x, y) holds, then κ extends: κ ∪ (x ↦ y) is an automorphism of G exchanging x, y.
(b) So ¬N6(x, y) is automatic unless some automorphism of G exchanges x and y; in
    particular when y ∉ O_a, and whenever x, y are not similar. If an automorphism exchanges
    them, ¬N6(x, y) says: |Q(x, y) ∖ P(x, y)| ≥ |P(x, y)| or 1_A + 1_C is not Γ-invariant.
(c) N6(u, v) implies N9(u, v) (any u ≠ v). So ¬N9(x, y) contains ¬N6(x, y).
(d) N8(u, v, w) implies N9(u, v) (any distinct u, v, w). So ¬N9(x, y) contains ¬N8(x, y, w)
    for every w.

*Paper argument.* (a) t := κ|_J ∈ Γ, tC = A. For w ∈ J, deg w = deg_J w + 1_A(w) + 1_C(w), and
the last conjunct at g = t gives 1_A(tw) + 1_C(tw) = 1_A(w) + 1_C(w); with 1_A(tw) = 1_C(w) this
is 1_C(tw) = 1_A(w), i.e. tA = C. Then κ(N(x)) = N(y). (b) (a) and the clause.
(c) Let K satisfy the hypotheses of N9(u, v) (clause text in Claim 9). Its second hypothesis
at (r, s) = (u, v) gives |P_K(u, v)| = |P_G(u, v)|, the third |Q_K| = |Q_G|, and P_K ⊆ Q_K, so
|Q_K ∖ P_K| < |P_K| and the swap, an injection of Q_K, maps some (p₁, p₂) ∈ P_K into P_K. With
e₁ : K − p₁ ≅ G − u (p₂ ↦ v), e₂ : K − p₂ ≅ G − u (p₁ ↦ v) and κ, relabel K by e₁ ∪ (p₁ ↦ u):
K = J + v(C) + u(B) with B = g⁻¹A, g := (κe₂e₁⁻¹)|_J ∈ Γ, and the bit [u ~ v] is that of G
because deg_K p₂ = e(K) − e(K − p₂) = deg u = deg v (e(K) = e(G) from the first hypothesis).
The first hypothesis also gives Σ deg_K² = Σ deg_G²; the difference is
Σ_{w∈J} (1_B − 1_A)(2 deg_J + 2·1_C + 1_B + 1_A) = 2(|B ∩ C| − |A ∩ C|) (g preserves deg_J), so
|B ∩ C| = |A ∩ C|. The last conjunct of N6 gives Σ_w 1_B(w)(1_A + 1_C)(w) =
Σ_w 1_A(w)(1_A + 1_C)(w), i.e. |A ∩ B| + |B ∩ C| = |A| + |A ∩ C|. So |A ∩ B| = |A|, B = A, K ≅ G.
(d) Clause N8 (abridged): `∃ u v w` distinct with |ℛ| < |𝒜| and a kill clause, where
𝒜 = `{p | … ∃ e : G − {p.1} ≃g G − {u}, ∀ t, (t.1 = p.2.1 → (e t).1 = v) ∧ (t.1 = p.2.2 →
(e t).1 = w)}`, ℛ = triples with `∃ e : G − {p.1, p.2.1} ≃g G − {u, v}, … t.1 = p.2.2 →
(e t).1 = w`, the window `(G.Adj u v → deg p.1 + 1 = deg v ∨ deg p.1 = deg v) ∧ (¬ G.Adj u v →
deg p.1 = deg v ∨ deg p.1 = deg v + 1)`, and not of the doubly pointed type of a swap
(y′, x′, z′) of a member of 𝒜; kill: for (x, y, z) ∈ 𝒜 and g ∈ Aut(G − {x, y}) fixing z,
`(∀ t, G.Adj x (g t).1 ↔ G.Adj x t.1) ∨ (∀ t, deg (g t).1 = deg t.1)`.
Let K satisfy the hypotheses of N9(u, v). For a pair (p₁, p₂) of K over J, the number of
third points p₃ putting (p₁, p₂, p₃) in 𝒜_K, resp. ℛ_K, is a function of the pointed type of
(K − p₁, p₂) alone (the pointed card determines its doubly pointed extensions; the window
is a condition on deg_K p₁ = e(K) − e(K − p₁)); the slice hypothesis says K and G have the
same number of pairs of each pointed type over J. So |ℛ_K| = |ℛ_G| < |𝒜_G| = |𝒜_K|. The swap
(p₁, p₂, p₃) ↦ (p₂, p₁, p₃) maps 𝒜_K injectively into the triples satisfying the first two
conditions of ℛ (deg_K p₂ = deg_{K−p₁} p₂ + [p₁ ~ p₂] lies in the window), so some swapped
member fails the third: there are (x′, y′, z′) ∈ 𝒜_G and isomorphisms K − p₁ ≅ G − x′
(p₂ ↦ y′, p₃ ↦ z′), K − p₂ ≅ G − y′ (p₁ ↦ x′, p₃ ↦ z′). As in (c), K ≅ G − x′ − y′ with y′
attached as in G and x′ attached to B = g⁻¹(N(x′) ∖ y′), g ∈ Aut(G − {x′, y′}), gz′ = z′, same
bit. By the kill clause g preserves N(x′) ∖ y′ (then B is that set) or preserves degrees
(then B is that set by the computation in (c)). K ≅ G. ∎

((c), (d) are the N6 and N8 cases of `t2.md` Proposition SUB, re-derived here from the
clause texts; (d) in less detail than (c).)

### Claim 8 (N5 does not apply at the pair)

Clause, first conjuncts: `u ≠ v ∧ (G.Adj u v → deg u + 1 ≠ deg v ∧ deg u ≠ deg v) ∧
(¬ G.Adj u v → deg u ≠ deg v ∧ deg u ≠ deg v + 1)`, i.e. deg v − [u ~ v] ∉ {deg u − 1, deg u}.
At (x, y), (y, x), (x, a_θ), (y, b_θ) the left side is d − ε (Claim 1b) and the right side is
{d − 1, d}. So N5 is false at these four ordered pairs in every graph. (It can apply at
(a_θ, x) when [a_θ ~ x] ≠ ε; not examined.) ∎

### Claim 9 (¬N9 at the pair: the phantom is a one-vertex re-attachment with a repeated card)

Clause: `∃ u v, u ≠ v ∧ ∀ K, (∃ τ : Fin n ≃ Fin n, ∀ x, deg x = deg_K (τ x) ∧ ∑ y, … = ∑ y, …)
→ (∀ r s, r ≠ s → Nonempty (G − {r, s} ≃g G − {u, v}) → {p | p.1 ≠ p.2 ∧ ∃ e : K − {p.1} ≃g
G − {r}, ∀ z, z.1 = p.2 → (e z).1 = s}.ncard = {p | … G …}.ncard) → {p | p.1 ≠ p.2 ∧ Nonempty
(K − {p.1, p.2} ≃g G − {u, v})}.ncard = {p | … G …}.ncard → Nonempty (G ≃g K)`.

Let G be in the leaf and G − x ≅ G − y. Then there is N* ⊆ V ∖ {x} with |N*| = d such that
K* := F + x(N*) satisfies:
(a) K* ≇ G; equivalently N* ∉ ⋃_{z ∈ R} Aut(F)·ψ_z(N(z)), ψ_z any isomorphism G − z → F
    (for x ∈ E this set is {N(x)});
(b) K* has the degree multiset and the two-walk keys of G; in particular N* and N(x) have
    the same level counts in F;
(c) K* has exactly |R| ≥ 2 vertices z with K* − z ≅ F; so K* again has a repeated F-card,
    and N* ∖ {z*} = ψ⁻¹(N_F(q)) for some z*, q ∈ V(F) and ψ : F − z* ≅ F − q (z* ∈ N* iff
    deg_F q = d − 1);
(d) K* has the J-slice of G: |P_{K*}(r, s)| = |P_G(r, s)| for all (r, s) ∈ Q_G(x, y), and
    |Q_{K*}(x, y)| = |Q_G(x, y)|.

*Paper argument.* ¬N9 at (u, v) = (x, y) gives K ≇ G with the three hypotheses. The first
gives e(K) = e(G). The second at (r, s) = (x, y): |P_K(x, y)| = |P_G(x, y)| ≥ 1, so there are
p₁, p₂ and e : K − p₁ ≅ F. Relabel by e ∪ (p₁ ↦ x): K ≅ F + x(N*), |N*| = deg_K p₁ =
e(K) − e(K − p₁) = d. (a) is round-35 Claim 4 (if φ : K* → G is an isomorphism and z = φx,
then φ|_F is a card map and N* = φ⁻¹N(z)). (b) the keys; level counts as in Claim 2(a).
(c) P_K(x, y) is the set of (p₁, p₂) with K − p₁ ≅ F by some e and p₂ ∈ e⁻¹(Aut(F)·y), so
|P_K(x, y)| = |R_K|·|Aut(F)·y|, and the same in G. If K* − z* ≅ F by an isomorphism sending
x to q, its restriction is ψ : F − z* → F − q with ψ(N* ∖ z*) = N_F(q). (d) is the
hypothesis. ∎

Nothing in the clause relates N* to θ or to a_θ. In the gap case round 36 Proposition 10
forces K ≅ G(B, C, ε) with B ∈ Γ·C (a twist: z* = q = y); the same holds under U
(Claim 11c). Without U the phantom may be re-paired (`t2.md` Lemma RP needs at least two
copies of J; R1a has three).

### Claim 10 (two integral-H1 vectors at the pair; N11 is false, N13 needs an involution exchanging x, y)

Clause N11: `∀ w, (∀ x, w 0 x = 1) → (∀ k x, w (k + 1) x = ∑ y, Set.indicator
(G.neighborSet x) (w k) y) → ∀ f g, (∀ k, ∑ x, f x * w k x = 0) → (∀ j, ∑ x, Set.indicator
{x | deg x = j} f x = 0) → (∀ k, ∑ x, g x * w k x = 0) → (∀ j, ∑ x, Set.indicator {x | deg x = j}
g x = 0) → ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x, a * f x + b * g x = 0`.
Clause N13: `∃ τ : Fin n ≃ Fin n, (∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧
(∀ w, … → ∀ f, (∀ k, ∑ x, f x * w k x = 0) → (∀ j, ∑ x, Set.indicator {y | deg y = j} f x = 0)
→ ∀ x, f (τ x) = -f x)`.

Let G − x ≅ G − y (any graph). Put f₁ := e_x − e_y and f₂ := 1_A − 1_C.
(a) f₁ and f₂ are in integral H1, and A_G f₁ = f₂ − ε f₁.
(b) If A ≠ C, then N11 is false.
(c) If N13 holds with τ, then τ is an involutive automorphism with τx = y. So N13 is false
    if no involutive automorphism exchanges x and y; in particular if x, y are not similar,
    if y ∉ O_a, or if |R| ≥ 3.

*Paper argument.* (a) w k = A_G^k 1. f₁: Claim 2(c) gives (A^k 1)(x) = (A^k 1)(y), and
deg x = deg y. f₂: Σ_{v∈N(x)} (A^k 1)(v) = (A^{k+1} 1)(x) = (A^{k+1} 1)(y) = Σ_{v∈N(y)} (A^k 1)(v);
if ε = 1 remove y on the left and x on the right, which contribute equally. Degree classes:
N(x) and N(y) have the same multiset of G-degrees (Claim 2a), and deg x = deg y. A f₁ =
1_{N(x)} − 1_{N(y)}. (b) f := f₁, g := f₂: at the vertex x the relation gives a = 0, and then
b·f₂ = 0 with f₂ ≠ 0. (c) f₁(τx) = −f₁(x) = −1, and y is the only vertex where f₁ = −1. τ|
is then a card map exchanging the holes, so y ∈ O_a; τx = y and τx = z are incompatible for
a third z ∈ R (apply (c) to the pair (x, z)). ∎

So for every graph with a repeated non-twin pair the conjunct ¬N11 ("walk_degenerate") of
the leaf is redundant, and ¬N13 ("no_h1") is redundant unless x and y are exchanged by an
involutive automorphism. The vectors are those of `ideas_r28/algebraic.md` §0 (swap lemma);
the reading of the two clauses at a non-twin pair is what is added. Symmetric adjacency:
Claim 2. Control: both scripts confirm f₁, f₂ ∈ H1 and f₂ ≠ 0 on the three graphs.

### Claim 11 (the unique copy U replaces the gap for the normal form of a hypomorph)

Let G − x ≅ G − y, and assume U. No degree hypothesis. Then
(a) R = {x, y}, O_a = {y}, and y is the only vertex z of F with F − z ≅ J;
(b) every H hypomorphic to G is isomorphic to G(B, C, ε) for some B ∈ Γ·C, and
    G(B, C, ε) ≅ G iff some h ∈ Γ has (hB, hC) = (A, C) or (C, A) (with S = Γ_C, A = αC,
    B = βC: iff β ∈ SαS ∪ Sα⁻¹S, the round-35 double-coset form);
(c) in a leaf graph: 1_A + 1_C is not Γ-invariant (¬N6), and some B ∈ Γ·C has
    G(B, C, ε) ≇ G with the degree multiset and two-walk keys of G, in particular
    |B ∩ C| = |A ∩ C| (¬N9).

*Paper argument.* (a) If G − z ≅ F, then G − z has a vertex m with G − z − m ≅ J, so
{z, m} = {x, y}. Claim 1(e). F − z ≅ J means G − {x, z} ≅ J.
(b) The number of 2-sets whose deletion leaves a graph isomorphic to J is the number of
induced copies of J, which is equal in G and H by Kelly's lemma (|V(J)| = n − 2 < n). So H
has exactly one such 2-set. H has two vertices x′ ≠ y′ with H − x′ ≅ F ≅ H − y′ (deck). F has
a vertex whose deletion gives J, so H − x′ and H − y′ each contain one: the unique 2-set
contains x′ and y′, so it is {x′, y′}. Let ρ : H − x′ → F be an isomorphism; F − ρ(y′) ≅ J, so
ρ(y′) = y by (a). Relabel H by ρ ∪ (x′ ↦ x): H = J + y(C) + x(B) with bit ε′.
deg_H y′ = e(H) − e(H − y′) = d (edge count of the deck) gives |C| + ε′ = d, so ε′ = ε. An
isomorphism H − y′ → F sends x to a vertex whose deletion gives J, i.e. to y; its
restriction g ∈ Γ has gB = C. An isomorphism G(B, C, ε) → G preserves the unique 2-set
{x, y}; restrict it to J.
(c) U gives Q(x, y) = {(x, y), (y, x)} = P(x, y) ((y, x) ∈ P(x, y) by θ⁻¹, since a_θ = y), and
κ := θ exists, so N6(x, y) is exactly its last conjunct. For N9: a graph K with the
hypotheses has |Q_K| = 2 = |P_K(x, y)|, so both orders of its unique 2-set lie in P_K(x, y);
as in Claim 7(c), K ≅ G(B, C, ε), B ∈ Γ·C, and the keys give |B ∩ C| = |A ∩ C|. ∎

What is still missing under U, compared with a gap pair: the cards H − z′, z′ ∉ {x′, y′}, are
not marked, so deck equality does not become equality of swap-coloured decks (round 36
Lemma 1(b)). U concerns copies of J in G; marking would need the pair {x, y} to be
recognisable inside each G − z. Claim 14 gives this under U and H2 (no exotic witness
triple). Symmetric adjacency: Claim 1(a) and the bit from the
degree. For tournaments the bit step (ε′ = ε from the score) fails.

### Claim 12 (twins: what the leaf forces; twin-freeness not decided)

Let u ≠ v be twins (N(u) ∖ v = N(v) ∖ u =: A), T their twin class, t := |T| ≥ 2,
J := G − {u, v}.
(a) If K satisfies the hypotheses of N9(u, v) and some (p₁, p₂) ∈ P_K(u, v) has
    (p₂, p₁) ∈ P_K(u, v), then K ≅ G. (No twist of a twin pair is a phantom.)
(b) If |Q(u, v) ∖ P(u, v)| < |P(u, v)| then N9(u, v) is true and G is not in the leaf.
(c) So in a leaf graph with twins u, v there are at least |P(u, v)| ≥ t(t − 1) ordered pairs
    (p₁, p₂) with G − {p₁, p₂} ≅ J and (G − p₁, p₂) not isomorphic to (G − u, v) as pointed
    cards; in particular U fails at {u, v}.
(d) e_u − e_v is in integral H1, and f₂ = 0; ¬N11 then asks for a second independent vector.

*Paper argument.* (a) As in Claim 7(c) with κ := id_J ∪ (v ↦ u): K = J + v(A) + u(B),
B = g⁻¹A, same bit, and Σ deg² gives |B ∩ A| = |A ∩ A| = |A| = |B|, so B = A. (b) The swap
argument of Claim 7(c) produces the pair of (a). (c) (b), and P(u, v) contains all ordered
pairs of distinct vertices of T (a permutation of T is an automorphism). (d) Claim 10. ∎

This does not decide whether the leaf is twin-free: nothing read here bounds
|Q(u, v) ∖ P(u, v)| from above.

### Claim 13 (N10 is not localised at the pair)

N10 (`∀ D, … → Nonempty (G ≃g symmDiff G D)`) quantifies over switch sets D of the whole
graph and has no parameter x, y, θ or J. The switch set of the swap, D = {x, y} × (A △ C),
gives symmDiff G D ≅ G and is no witness. I found no consequence of ¬N10 at the pair. The
three metric conjuncts were read at a pair in round 36 (Proposition 8). ∎

### Claim 14 (marking without the gap: round-35 Claim 7 under U and a filtered card condition)

Let G be any graph on n ≥ 5 vertices and x ≠ y with deg x = deg y = d, bit ε (no repeated
card and no gap assumed). W₁ := {w ∉ {x, y} : deg w ∈ {d − 1, d, d + 1}} is the set of R1
witnesses. For a graph L on n − 1 vertices let c_d(L) be the set of 2-sets {p, q} ⊆ V(L)
such that L − {p, q} is isomorphic to a card of J, deg_L p, deg_L q ∈ {d − 1, d}, and
[p ~ q] = ε. Then {x, y} ∈ c_d(G − z) for every z ∉ {x, y}. Hypotheses:
- **U** (the only 2-set whose deletion leaves J is {x, y});
- **H2**: c_d(G − z) = {{x, y}} for every z ∉ {x, y}. H2 fails exactly when there is an
  **exotic witness triple**: z ∉ {x, y} and {p, q} ≠ {x, y} with p, q ∈ (W₁ ∪ {x, y}) ∖ {z},
  [p ~ q] = ε, deg p − [p ~ z], deg q − [q ~ z] ∈ {d − 1, d}, and G − {z, p, q} isomorphic to
  a card of J. Under the gap (W₁ = ∅) H2 is automatic. U₃ implies U and H2.

Assume U and H2, and let H be hypomorphic to G. Then
(a) (needs only U) H ≅ G(B, C, ε) for some B ∈ Γ·A (if G − x ≅ G − y then Γ·A = Γ·C);
(b) for z, z′ ∈ J, every isomorphism G − z → G(B, C, ε) − z′ maps {x, y} to {x, y};
(c) (needs only U) every isomorphism G → G(B, C, ε) maps {x, y} to {x, y}.
Hence, exactly as in round 36 Lemma 1: for B ∈ Γ·A, G(B, C, ε) is hypomorphic to G iff the
swap-coloured graphs (J; {A, C}) and (J; {B, C}) have equal decks, and G(B, C, ε) ≅ G iff
they are isomorphic. G is reconstructible iff every B ∈ Γ·A with equal swap-coloured deck
has (J; {B, C}) ≅ (J; {A, C}).

*Paper argument.* U₃ ⟹ U: if G − {p, q} ≅ J by ι with {p, q} ≠ {x, y}, choose w′ ∉ {p, q}
with {x, y} ⊄ {p, q, w′} (possible for n ≥ 5); then G − {p, q, w′} ≅ J − ι(w′) contradicts U₃.
U₃ ⟹ H2 is immediate. If {p, q} ∈ c_d(G − z), then deg p, deg q ∈ {d − 1, d, d + 1}, which
gives the description of the failure of H2.
(a) By Kelly's lemma (|V(J)| = n − 2 < n) H has exactly one 2-set P_H with H − P_H ≅ J. A
card of G has a vertex whose deletion leaves J iff it is G − x or G − y (U); the same in H
with P_H. This property is an isomorphism invariant of a card, so the two cards of H at P_H
are, as classes, G − x and G − y: P_H = {x′, y′} with ρ : H − x′ ≅ G − x and ψ : H − y′ ≅ G − y.
(G − x) − ρ(y′) ≅ J, so ρ(y′) = y by U. deg_H y′ = e(H) − e(H − y′) = deg y and
deg_{H−x′} y′ = deg_{G−x} y give the bit ε. Transport by ρ ∪ (x′ ↦ x): H = G(B, C, ε). ψ sends
x to a vertex of G − y whose deletion leaves J, i.e. to x; ψ|_J ∈ Γ and ψ(B) = A.
(b) Put H′ := G(B, C, ε); deg_{H′} x = |B| + ε = d = deg_{H′} y. By the invariant of (a) the
cards of G at J and the cards of H′ at J are equal as multisets of classes, and c_d is an
invariant of the class, so Σ_{z′∈J} |c_d(H′ − z′)| = Σ_{z∈J} |c_d(G − z)| = n − 2. Each
c_d(H′ − z′) contains {x, y} (the residue is J − z′, the degrees are d − [z′ ∈ B], d − [z′ ∈ C],
the bit is ε). So each is {{x, y}}. An isomorphism φ : G − z → H′ − z′ maps c_d(G − z) onto
c_d(H′ − z′).
(c) U in H′ (Kelly). The last sentences are round 36 Lemma 1(b), (c), whose proofs use the
gap only through (a)–(c) and through "cards at J match cards at J". ∎

Remarks. (1) The gap, and U with H2, are two sufficient conditions for the same three
conclusions. Under the gap H2 is automatic and the identification of the cards at x, y and
of ρ(y′) is by degree; under U it is by the copy of J. So **an R1 pair with U behaves like
a gap pair unless it has an exotic witness triple**, and the obstruction to a degree-type
marking in R1 ∩ U is located in the triples {z, p, q} with p, q ∈ W₁ ∪ {x, y}.
(2) Consequence (sketch, on top of round 36 Corollary 8a, whose proof uses the gap only
through Lemma 1; U and H2 are invariant under complementation with d ↦ n − 1 − d,
ε ↦ 1 − ε): a graph with the leaf's three metric conjuncts and a pair with U and H2 such
that G − {x, y} or its complement is disconnected is reconstructible.
(3) Symmetric adjacency: the bit in (a); the card degrees in c_d. For tournaments the bit
is not read from the cards; for 3-uniform hypergraphs (a) fails at "transport", because the
edges through both x′ and y′ are in neither card.
(4) Without U the proof of (a) fails at ρ(y′) = y (a second copy of J through x); with U
and without H2, (b) fails at an exotic witness triple, and Kelly's lemma only says that H′
has as many filtered exotic pairs (z′, P), in total over the cards, as G.
(5) **Sharper filter (H2⁺).** The proof of (b) works with any subset c′(L) ⊆ c_d(L) that is
an isomorphism invariant of L and contains {x, y} for every card at J of G and of every
G(B, C, ε), B ∈ Γ·A, with the degree sequence of G. Such a filter is the profile: for
B = g⁻¹A, g ∈ Γ, equality of Σ deg² gives |B ∩ C| = |A ∩ C| =: c (computation of Claim 7c), so
in G and in G(B, C, ε) the pair {x, y} has c common neighbours, d − ε − c private neighbours
on each side and n − 2 − 2(d − ε) + c common non-neighbours, and in a card at J exactly one
of these four numbers drops by one. So H2 may be replaced by H2⁺: no exotic witness triple
(z, {p, q}) in which {p, q} also has, inside G − z, such a profile. This is the
profile-isolation idea of round 36 Theorem 11, restricted to candidate pairs whose residue
is a card of J, and it does not need round-35 Theorem 10, because under U the normal form
already puts {x, y} at the same place in H.
(6) Control (information only, `check_pair_clauses.py`): at the pair of `mirror3` (n = 8,
one R1 witness) U, U₃ and H2 hold, so the hypotheses are not vacuous at an R1 pair; at the
pair of `chiral3` U holds, U₃ and H2 fail (4 exotic 3-sets, 3 filtered exotic pairs (z, P));
at the pair of `chiral5` J has exactly the three copies of Claim 1(e), so U fails.

### Claim 15 (R1a, minimal case: the three shapes of a hypomorph)

Assume G − x ≅ G − y, Aut(F) = 1 (so Θ = {θ}), a := θ⁻¹(x) ≠ y, b := θ(y) ≠ a, and that the
only 2-sets whose deletion leaves J are the three of Claim 1(e): {x, y}, {x, a}, {y, b}.
(The pair of `chiral5` is of this kind: one card map, l = 3, three copies.) Then
(a) R = {x, y}; y and a are the only vertices of F whose deletion leaves J, and they are
    pseudosimilar in F; A ∉ Γ·C.
(b) Let H be hypomorphic to G. H has exactly two vertices x′, y′ with card F, and
    H − {x′, y′} ≅ J. With ρ : H − x′ → F and ψ : H − y′ → F the isomorphisms,
    (ρ(y′), ψ(x′)) ∈ {y, a}². G itself has (y, a).
(c) Accordingly H is isomorphic to exactly one of
    - **mixed**, (y, a) or (a, y): G(B, C, ε) with B ∈ Γ·A (the shape of G = G(A, C, ε));
    - **pure C**, (y, y): G(B, C, ε) with B ∈ Γ·C;
    - **pure A**, (a, a): G(B, A, ε) with B ∈ Γ·A.
(d) A pure shape is never isomorphic to G. A mixed G(g⁻¹A, C, ε), g ∈ Γ, is isomorphic to G
    iff g ∈ Γ_A Γ_C.
(e) The cards of G with exactly one vertex whose deletion leaves J are G − a (that vertex
    is x) and G − b (it is y). For a graph L on n − 1 vertices with exactly one such vertex
    v put o(L) := Γ·σ(N_L(v)), σ : L − v → J any isomorphism. o is well defined, and two such
    graphs are isomorphic iff they have the same o. So the deck of G determines the
    unordered pair {o(G − a), o(G − b)} = {Γ·θ(N(x) ∖ a), Γ·θ⁻¹(N(y) ∖ b)}, and a hypomorph of
    any of the three shapes has the same unordered pair at its own two end cards.
(f) The pointed census does not separate the shapes: G, and every graph of the three
    shapes that has exactly two cards isomorphic to F (as a hypomorph has), have exactly
    two ordered pairs of pointed type (F, y) and two of pointed type (F, a).
So in this case G is reconstructible iff no pure-shape graph and no mixed G(g⁻¹A, C, ε) with
g ∉ Γ_A Γ_C has the deck of G.

*Paper argument.* (a) F − m ≅ J iff G − {x, m} ≅ J iff m ∈ {y, a}. If G − z ≅ F, then G − z
has two vertices whose deletion leaves J, so z lies in two of the three copies: z ∈ {x, y}
(a lies only in {x, a}, b only in {y, b}). a, y are not similar in F because Aut(F) = 1. A
hole-exchanging card map exists iff A ∈ Γ·C (round 35 Claim 1a), and θ is the only card map.
(b) By Kelly's lemma H has exactly three 2-sets whose deletion leaves J. H has exactly two
cards isomorphic to F (deck), at x′ ≠ y′; each of these cards has exactly two vertices
whose deletion leaves J, so x′ and y′ each lie in exactly two of the three 2-sets; two
2-element subfamilies of a 3-element family meet, so one of the 2-sets is {x′, y′}. Then
F − ρ(y′) ≅ J ≅ F − ψ(x′). For G: ρ = id, ψ = θ⁻¹.
(c) (y, a): transport H by ρ ∪ (x′ ↦ x); then H − x = F, y′ = y, N_H(y) ∩ J = C, and
deg_H y = d gives the bit ε. θψ : H − y → G − y sends x to θ(a) = x; its restriction g ∈ Γ
has gB = A for B := N_H(x) ∩ J. (a, y) is (y, a) with the names x′, y′ exchanged. (y, y):
ψ(x) = y, so ψ|_J ∈ Γ and ψ(B) = N_F(y) = C. (a, a): transport by ρ; then y′ = a,
H − x − a = F − a =: J_a, N_H(a) ∩ J_a = N_F(a) =: C_a, and deg_H a = d = |C_a| + [x ~ a]_H
with |C_a| = deg_F a = d − ε gives the bit ε; ψ(x) = a, so ψ restricts to an automorphism of
J_a mapping B_a := N_H(x) ∩ J_a to C_a. Now θ maps J_a onto J and C_a = N_F(a) onto
N_{G−y}(x) = A; sending a ↦ y, x ↦ x carries H to G(θB_a, A, ε) with θB_a ∈ Γ·A.
(d) An isomorphism from H in one of the three forms to G maps the two vertices with card F
to {x, y}, and its restriction h ∈ Γ maps the two attachment sets to A and C in some order.
In a pure shape both sets lie in one Γ-orbit, and A, C do not (a). In the mixed shape hB = C
is impossible, so hC = C and hB = A: B = g⁻¹A ∈ Γ_C·A, i.e. g⁻¹ ∈ Γ_C Γ_A.
(e) G − z has a vertex v with (G − z) − v ≅ J iff {z, v} is one of the three copies; a lies
only in {x, a}, b only in {y, b}, x and y in two copies each. Two isomorphisms L − v → J
differ by an element of Γ, so o(L) is well defined; an isomorphism L → L′ maps v to v′, so
o(L) = o(L′); conversely gσ(N_L(v)) = σ′(N_{L′}(v′)) makes σ′⁻¹gσ ∪ (v ↦ v′) an isomorphism.
θ restricts to an isomorphism G − {x, a} → J and θ⁻¹ to an isomorphism G − {y, b} → J
(θ(a) = x, θ⁻¹(b) = y). A hypomorph has, by (b) and Kelly's lemma, the same three-copy
pattern, hence exactly two cards with one such vertex, and they are the cards G − a, G − b
as classes.
(f) In G: (G − u, v) ≅ (F, y) forces u ∈ {x, y}; for u = x it means v = y (Aut(F) = 1), for
u = y it means θ⁻¹(v) = y, v = b. Type (F, a): (x, a) and (y, x). In a graph H of one of the
shapes with exactly two F-cards, each of them has, under its unique isomorphism to F, one
vertex over y and one over a. ∎

Control (`check_r1a_shapes.py`, the 14-vertex graph `chiral5`, information only): the
hypotheses of Claim 15 hold at its pair, with |Γ| = 4 and Γ_A = Γ_C = 1. Of the twelve shape
graphs (g ∈ Γ), the mixed one with g = 1 is G; ten others already differ from G in the
degree multiset; one pure-A graph (x, y not twins in it) has the degree multiset, the
three copies of J, the two F-cards and the pointed census of G, and its deck differs from
that of G exactly in the cards with no or one vertex over J — the two end cards of (e) do
not match. So (e) is the first deck invariant that separates this shape there, and the
invariants before it do not.

Reading. The mixed shape is a twist of x by g ∈ Γ, and its isomorphism test is the
factorisation clause of N2 (which is why N2 would handle it if J had one copy). The pure
shapes are the re-paired phantoms of `t2.md` §4.2 in normal form: the hypomorph would pair
the two pointed types (F, y), (F, a) of the pseudosimilar pair with themselves instead of
with each other, and it would have a card map exchanging its holes although G has none. I
found no deck argument against a pure shape; the degree sequence only gives level counts
and |B ∩ C| = |A ∩ C| (pure C), |B ∩ A| = |A ∩ C| (pure A). Symmetric adjacency: the bits.

### Claim 16 (N9 is reconstruction from the keys and a sub-deck)

For u ≠ v let J := G − {u, v}, call a vertex m of a graph L a **J-vertex** if L − m ≅ J, and
call a card with at least one J-vertex a **J-card**. S_G(u, v) := {z : G − z is a J-card} is
the set of vertices lying in a copy of J. In the clause N9 (text in Claim 9) write
P_K(r, s) for the set in its second hypothesis and Q_K for the set in its third.
(a) For every graph K on the same vertex set, the second and third hypotheses of N9(u, v)
    together are equivalent to: **K and G have the same multiset of isomorphism classes of
    J-cards.**
(b) So N9(u, v) says: every K that has the keys of G (the bijection τ of the first
    hypothesis) and the J-cards of G is isomorphic to G. ¬N9(u, v) says that G is not
    determined by its keys and the cards at S_G(u, v).
(c) A graph hypomorphic to G satisfies all three hypotheses, for every pair. So for G with
    S_G(u, v) = V, ¬N9(u, v) is equivalent to "G is not reconstructible".
(d) At a repeated pair: under U the J-cards are G − x and G − y; in the minimal R1a case of
    Claim 15 they are G − x, G − y, G − a, G − b. So there ¬N9(x, y) says: some K ≇ G of one of
    the three shapes has the keys of G and the two end cards of G (Claim 15(e)).

*Paper argument.* (a) (p₁, p₂) ∈ Q_K iff p₂ is a J-vertex of K − p₁. Every member of P_K(r, s)
with (r, s) ∈ Q_G lies in Q_K, since (K − p₁) − p₂ ≅ (G − r) − s ≅ J. P_G(r, s) is the class of
(r, s) under "(G − r, s) ≅ (G − r′, s′) as pointed graphs", so Q_G is the disjoint union of
the classes P_G(r_i, s_i) over representatives, and the sets P_K(r_i, s_i) are pairwise
disjoint subsets of Q_K. ⟹: Σ_i |P_K(r_i, s_i)| = Σ_i |P_G(r_i, s_i)| = |Q_G| = |Q_K|, so Q_K is
the disjoint union of the P_K(r_i, s_i): the pairs of K over J and those of G have the same
pointed types with the same multiplicities. For a class 𝓛 of graphs with j ≥ 1 J-vertices,
j · |{p₁ : K − p₁ ∈ 𝓛}| = |{(p₁, p₂) ∈ Q_K : K − p₁ ∈ 𝓛}| is the sum of |P_K(r_i, s_i)| over the
types with G − r_i ∈ 𝓛, and the same for G. ⟸: |P_K(r, s)| = |{p₁ : K − p₁ ≅ G − r}| ·
|Aut(G − r)·s| and |Q_K| = Σ over J-cards of the number of J-vertices; both are functions of
the multiset of J-cards. (b) is (a). (c) Let H − σ(w) ≅ G − w for a bijection σ. Then
deg_H σ(w) = deg_G w, and from Σ_{m≠w} deg_{G−w}(m)² = Σ_{m≠w} deg(m)² − 2 Σ_{m~w} deg m + deg w
the second key Σ_{m~w} deg m is a function of the card G − w, deg w and the deck invariant
Σ deg²; so τ := σ gives the first hypothesis, and the J-cards agree because the decks do. If
S_G(u, v) = V, a K with the J-cards of G has n J-cards, i.e. the deck of G. (d) Claim 11 and
Claim 15(a), (e). ∎

Reading. Any contradiction drawn from ¬N9(x, y) alone would be the statement "G is
determined by its keys and its J-cards", which uses fewer cards than reconstruction. This
is the exact form of the obstruction of §4 and of M1. Symmetric adjacency: the second key
in (c) (the degree of m drops by [m ~ w], once). For 3-uniform hypergraphs the analogue of
(a) is unchanged, and the pair-level statement is false there by Kocay's examples.

### Claim 17 (R1a normal form in the coordinates of J; the end-card equation)

Let G = G(A, C, ε) on J ∪ {x, y} (any graph, any pair with the bit ε), and a, b ∈ J.
(a) There is an isomorphism θ : G − x → G − y with θ(a) = x and θ(y) = b iff there is an
    isomorphism τ₀ : J − a → J − b with
    C ∖ a = τ₀⁻¹(N_J(b)),  A ∖ b = τ₀(N_J(a)),  [a ∈ C] = [b ∈ A];
    then θ = τ₀ ∪ (y ↦ b) ∪ (a ↦ x). (a = b is allowed: τ₀ is then an automorphism of J − a.)
(b) So the graphs with a card map that does not exchange the holes (R1a, and the R2-free
    part of the brief's descent) are exactly the graphs
    G_J(a, b, τ₀, c, ε) := G(τ₀(N_J(a)) ∪ c·b, τ₀⁻¹(N_J(b)) ∪ c·a, ε),
    for a graph J, a, b ∈ J, an isomorphism τ₀ between the cards J − a and J − b, and bits
    c, ε. x, y are twins iff the two attachment sets are equal. deg a = deg_J a + c +
    [a ∈ τ₀(N_J(a))], and the degree condition deg x = deg y is deg_J a = deg_J b.
(c) In the minimal case of Claim 15, with T(S) := τ₀(S ∖ a) ∪ ε·b and
    T′(S) := τ₀⁻¹(S ∖ b) ∪ ε·a for S ⊆ J:
    G − a ≅ J + v(T(A)), G − b ≅ J + v(T′(C)), and for the pure-C shape H = G(gC, C, ε), g ∈ Γ,
    the two end cards are J + v(T(gC)) and J + v(T(g⁻¹C)). So a pure-C graph with the deck of
    G satisfies
    **{Γ·T(gC), Γ·T(g⁻¹C)} = {Γ·T(A), Γ·T′(C)}** and |gC ∩ C| = |A ∩ C|, gC ≠ C.
    In particular G(C, C, ε) (twins) never has the degree multiset of G.

*Paper argument.* (a) ⟹: τ₀ := θ|_{J−a} maps J − a = (G − x) − {y, a} onto (G − y) − {b, x} =
J − b. θ maps N_{G−x}(y) = C onto N_{G−y}(b) = N_J(b) ∪ [b ∈ A]·x, and N_{G−x}(a) = N_J(a) ∪
[a ∈ C]·y onto N_{G−y}(x) = A; reading off the parts inside J − a and the images of a, y gives
the three conditions (θ(a) = x ∈ N(b) iff b ∈ A, and a ∈ C iff a ~ y). ⟸: the edges of G − x
are those inside J − a, the edges y w (w ∈ C ∖ a), the edges a w (w ∈ N_J(a)), and a y iff
a ∈ C; under θ they go to the edges inside J − b, the edges b j (j ∈ N_J(b)), the edges x j
(j ∈ A ∖ b), and x b iff b ∈ A; these are the edges of G − y. (b) is (a); the degree of a is
that of Claim 1(a). (c) The end cards: θ restricts to τ := τ₀ ∪ (y ↦ b) : G − {x, a} → J and
maps N(x) ∖ a = (A ∖ a) ∪ ε·y to T(A); θ⁻¹ restricts to G − {y, b} → J and maps
N(y) ∖ b = (C ∖ b) ∪ ε·x to T′(C). In H: H − x = F, the third copy is {y, ga} (the isomorphism
g⁻¹ ∪ (x ↦ y) : H − y → F sends ga to a); H − a = (F − a) + x((gC ∖ a) ∪ ε·y) goes under τ to
J + v(T(gC)); H − ga goes under g⁻¹ ∪ (x ↦ y) and then τ to J + v(T(g⁻¹C)). Then Claim 15(e).
Degrees: equality of Σ deg² gives Σ_{gC} deg_J − Σ_A deg_J + |gC ∩ C| − |A ∩ C| = 0, and
Σ_{gC} deg_J = Σ_C deg_J = Σ_A deg_J because x and y start equally many 2-walks (Claim 2). For
g with gC = C this gives |C| = |A ∩ C|, i.e. A = C. ∎

Control: `check_r1a_shapes.py` checks (a), the rebuild of G from (J, a, b, τ₀, c, ε), and the
two end cards of G in the form of (c), on the 14-vertex graph.

Reading. (b) is a normal form for the whole non-exchanging case: one graph J, one
isomorphism between two of its cards, two bits. The data are those of a pair of similar or
pseudosimilar vertices a, b of J with a chosen τ₀; G* of the control graphs is the case in
which τ₀ comes from a cyclic automorphism. Symmetric adjacency: the single bit c serves
both a ~ y and b ~ x, and ε both directions; for a tournament these are four bits and the
edge count of the cards no longer fixes them (Stockmeyer's pairs live exactly here).

### Claim 18 (normal form of a hypomorph without U: the copy balance Δ)

Let G − x ≅ G − y =: F, x ≠ y (twins allowed), J = G − {x, y}, d = deg x. For a graph K with
the deck of G let a **copy** be a 2-set P with K − P ≅ J, j_K(z) the number of copies
through z (= the number of J-vertices of the card K − z), R_K := {z : K − z ≅ F},
S_K := {z : j_K(z) ≥ 1}, e_R(K) the number of copies inside R_K and e_out(K) the number of
copies inside S_K ∖ R_K. M_F := {m ∈ V(F) : F − m ≅ J}, μ := |M_F| ≥ 1, β_m := d − deg_F m.
(a) R_K ⊆ S_K, and **Δ := e_R(K) − e_out(K) = (|R|·μ − Σ_{z ∈ S∖R} j(z)) / 2 is a deck
    invariant.** e_R(G) ≥ 1.
(b) If Δ ≥ 1 (in particular if no copy of J in G avoids R), every graph H hypomorphic to G
    has two vertices x′ ≠ y′ with H − x′ ≅ H − y′ ≅ F and H − {x′, y′} ≅ J, and
    **H ≅ H(m, m′, σ) := F + x(σ⁻¹(N_F(m′)) ∪ β_m·m)** for some m, m′ ∈ M_F with
    deg_F m = deg_F m′ ∈ {d − 1, d} and some isomorphism σ : F − m → F − m′. Conversely every
    H(m, m′, σ) has the card F at x and at m, and H(m, m′, σ) − {x, m} ≅ J. m and m′ may be
    replaced by any members of their Aut(F)-orbits, and (m, m′, σ) by (m′, m, σ⁻¹).
(c) G = H(y, a_θ, θ|) for a card map θ. Under U: R = S = {x, y} (so |R| = 2), M_F = {y},
    Δ = 1, and (b) is Claim 11(b). In the minimal case of Claim 15: S = {x, y, a, b},
    M_F = {y, a}, Δ = 1, and (b) is Claim 15(b), (c).
(d) Under Δ ≥ 1, G is reconstructible iff no H(m, m′, σ) ≇ G has the deck of G.

*Paper argument.* (a) m is a J-vertex of K − z iff {z, m} is a copy; for z ∈ R_K the card is
F, so j_K(z) = μ ≥ 1 (y ∈ M_F). Counting incidences of copies with R_K and with S_K ∖ R_K:
|R|·μ = 2 e_R + e_mixed and Σ_{z ∈ S∖R} j(z) = 2 e_out + e_mixed, e_mixed the number of copies
with one end in R_K. Both left sides are sums, over the cards of a set of isomorphism
classes, of an invariant of the card, hence deck invariants (|R| too). Subtract.
(b) e_R(H) = Δ + e_out(H) ≥ 1 gives x′, y′. Let ρ : H − x′ → F, ψ : H − y′ → F be
isomorphisms, m := ρ(y′), m′ := ψ(x′); F − m ≅ H − {x′, y′} ≅ J ≅ F − m′. Transport H by
ρ ∪ (x′ ↦ x): then H − x = F, y′ = m, N_H(x) = B ∪ β·m with B ⊆ V(F) ∖ m. deg_H m =
e(H) − e(H − m) = e(G) − e(F) = d and deg_H m = deg_F m + β give β = β_m ∈ {0, 1}. ψ becomes
an isomorphism H − m → F sending x to m′; its restriction σ : F − m → F − m′ maps
N_{H−m}(x) = B onto N_F(m′). |B| + β = deg_H x = d gives deg_F m′ = deg_F m. Converse:
σ ∪ (x ↦ m′) is an isomorphism H(m, m′, σ) − m → F. Replacing ρ by αρ, ψ by α′ψ
(α, α′ ∈ Aut F) moves m, m′ in their orbits; exchanging x′ and y′ gives (m′, m, σ⁻¹).
(c) For G: ρ = id, ψ = θ⁻¹, ψ(x) = a_θ. Under U, F − m ≅ J iff {x, m} is a copy iff m = y, and
a vertex of R lies in a copy. (d) from (b). ∎

Remarks. (1) This is the missing statement M3 under the deck-readable hypothesis Δ ≥ 1; it
needs neither the gap nor U, and no leaf clause. What it does not give is which (m, m′) a
hypomorph uses: G uses (y, a_θ), and nothing above forces a hypomorph to use the same
orbit pair (the re-pairing of `t2.md` Lemma RP is the change of (m, m′)). (2) The shapes
are indexed by pairs of Aut(F)-orbits on M_F and, within a pair, by double cosets of
Iso(F − m, F − m′) under the stabilisers; for M_F a single orbit {y} this is the round-35
double-coset set. (3) If Δ ≤ 0 there are at least as many copies of J among the vertices
that are not F-cards as among the F-cards, and the two F-cards of a hypomorph need not
span a copy; nothing here covers that case. (4) Symmetric adjacency: β_m from
e(H) − e(H − m). For a 3-uniform hypergraph the transport step loses the edges through
both x and m. (5) Control (`check_pair_clauses.py`): the deck formula for Δ holds on the
three hand-built graphs, each with Δ = 1 (|S| = 2, 2, 4).

### Summary table (repeated non-twin pair; "free" = false in every graph under the stated condition)

| Clause | At | Reading at the pair | Free when |
|---|---|---|---|
| N1 | degree d | no clash among pairs with first vertex of degree d | some card map at a degree-d vertex does not extend (Claim 4) |
| N2 | (x, y), (y, x) | U and Γ = Γ_A Γ_C | always (Claim 6) |
| N3 | x, y | level half-pure | x ∉ E (Claim 4) |
| N4 | global | degrees in {d₀, d₀ + 1}, equal degree ⟹ equal card, a non-extending map | never; with x ∉ E its third conjunct holds (Cor 4b) |
| N5 | (x, y), (y, x), (x, a), (y, b) | needs deg v − [u ~ v] ∉ {deg u − 1, deg u} | always (Claim 8) |
| N6 | (x, y) | exchanging automorphism, census, Γ preserves 1_A + 1_C | no automorphism exchanges x, y (Claim 7); under U it is "Γ preserves 1_A + 1_C" |
| N7 | global | two-walk linear, a − d not an eigenvalue, a non-extending map | never; with x ∉ E: "linear ⟹ a − d ∈ spec" (Cor 4b) |
| N8 | (x, y, w) | triple window | contained in ¬N9(x, y) (Claim 7d) |
| N9 | (x, y) | no phantom over J | never; the leaf gives Claim 9 |
| N10 | global | — | not localised (Claim 13) |
| N11 | global | integral H1 has rank ≤ 1 | always (Claim 10) |
| N12 | x, y | walk-rigid apex | x ∉ E (Claim 4) |
| N13 | global | involution antisymmetric on integral H1 | no involutive automorphism exchanges x, y (Claim 10) |

### Sanity tests (brief)

- **Symmetric 0/1 adjacency** is used in: Claim 1(a), (b) (edge count gives the degree of the
  deleted vertex; a deletion lowers a degree by 0 or 1), Claim 1(d) (reversal), Claim 2(a)
  (the level induction is Claim 1b plus deg u = deg u′), Claim 2(b), (c) (walk reversal,
  symmetric adjugate), Claim 7(a), (c) (deg w = deg_J w + 1_A + 1_C; Σ deg²), Claim 10
  (through Claim 2), Claim 11 (bit from the degree; Kelly's lemma is not graph-specific).
- **Tournaments (Stockmeyer).** Claim 1(a) fails: every card of a tournament has the same
  number of arcs, so T − x ≅ T − y does not give equal scores, and the level induction of
  Claim 2(a) has no starting identity. With unequal scores N and N′ have different sizes and
  Claim 4 has no balanced witness; e_x − e_y is not orthogonal to the score classes; in
  Claim 11 the bit ε′ is not fixed by a card (the brief: Stockmeyer's pairs change the
  deleted vertex's out-degree).
- **3-uniform hypergraphs (Kocay).** Claim 1(b) fails (deleting x lowers the degree of v by
  the codegree of {x, v}), so Claim 2(a) fails; Claim 2(b) has no analogue (the link of x is
  a graph, not a vector); in Claim 11 the "attachment" of x is a graph on J, not a subset,
  and the two cards at x′, y′ no longer determine H up to one orbit element.
- Claims 11, 14, 15, 16(c) and 17(c) are statements about hypomorphs. Each gives a normal
  form or a necessary condition and stops before the step at which those families would
  have to be excluded (deck equality ⟹ isomorphism). In Claims 11, 14, 15, 17 the bit ε
  (and c in Claim 17) is read from a degree, which is the symmetric-adjacency step; for
  tournaments the normal form G(B, C, ε) has two independent bits per pair and the cards do
  not fix them, and for 3-uniform hypergraphs the edges through both x′ and y′ are a subset
  of J seen in no card at x′ or y′.

## 4. Outcome

**Explicit obstruction to "R1 is empty inside the leaf" by clause reading.** For a repeated
non-twin pair: N2, N5 (at the pair) and N11 are false in every graph; N6 at the pair and N13
are false unless an (involutive) automorphism exchanges x and y; and if x ∉ E (in particular
whenever x and y are not similar in G), N1 at degree d and N3, N12 at x and y are false in
every graph. (The non-hole-swapping case of the brief's descent, y ∉ O_a, does not by itself
give x ∉ E: an automorphism of order 3 through x and y is compatible with x ∈ E. It does make
N6 at the pair and N13 false.) So for a pair of non-similar vertices the leaf's conjuncts
¬N11, ¬N13 and the instances at the pair of ¬N1, ¬N2, ¬N3, ¬N5, ¬N6, ¬N12 are consequences of
the pair and cannot contribute to a contradiction. What is left at the pair is ¬N9
(Claim 9; it contains ¬N8 at the pair), the arithmetic side conditions of Corollary 4b, and
¬N10. ¬N9 and ¬N10 are satisfied by every graph with a non-isomorphic hypomorph, so they
cannot exclude R1 without a reconstruction argument. The round-13 remark stands for this
pair: a residual hypothesis ¬C is not usable in the endgame.

**Extra conditions under which a repeated non-twin pair is outside the leaf** (each is a
clause becoming true): Corollary 4b(1), 4b(2); N6 (an automorphism exchanges x and y, Γ
preserves 1_A + 1_C, and |Q(x, y) ∖ P(x, y)| < |P(x, y)|; under U the census is automatic and
the condition is "Γ preserves 1_A + 1_C").

**Structure obtained.**
1. R1a / R1b (Claim 3) with the R1b trichotomy; in R1a a Kocay path of length ≥ 2 with the
   degrees of Claim 1(d) and ≥ 3 copies of J.
2. E-type pairs (Claim 5): x, y similar; Aut(F) = Aut(G)_x; N(x) invariant; G the unique
   extension of F in its isomorphism class; in the leaf, a level- and walk-balanced
   N* ≠ N(x) with F + N* ≇ G, and clash pairs whose two-deleted isomorphism is not induced
   by a card map.
3. Under U (Claim 11) every hypomorph is G(B, C, ε), B ∈ Γ·C, with no gap; the open part is
   then the round-35 double-coset question with **unmarked** cards. Under U and H2
   (Claim 14) the cards are marked too, and the pair behaves exactly like a gap pair: an
   R1 pair with U and no exotic witness triple is an R2 problem.
4. Twins (Claim 12).
5. R1a in its minimal case (Claim 15): a hypomorph has one of three explicit shapes; the
   mixed one is a twist tested by Γ_A Γ_C, the two pure ones are never isomorphic to G; the
   pointed census does not separate the shapes, the attachment orbits of the two end
   cards G − a, G − b are a deck invariant that can.
6. N9 as sub-deck reconstruction (Claim 16).
7. Normal form of the whole non-exchanging case (Claim 17): G = G_J(a, b, τ₀, c, ε), one graph
   J, one isomorphism τ₀ between two of its cards, two bits.
8. Normal form of every hypomorph when the copy balance Δ ≥ 1 (Claim 18): H(m, m′, σ).

**No marking from the clauses.** No clause of the leaf recognises {x, y} in a card of a
hypomorph. The only marking found here is Claim 14 (U and H2), which is a hypothesis on G,
not a consequence of the leaf.

**Precise stopping point.** Two missing statements, neither implied by anything read here.
(M1, the pair-level clause content) For a repeated non-twin R1 pair in a graph with both
diameters ≤ 2: if K* = F + x(N*) has the keys of G, the J-slice of G and |R| cards isomorphic
to F, then N* ∈ ⋃_{z∈R} Aut(F)·ψ_z(N(z)). This is "N9 holds at every R1 pair"; for K* a
hypomorph it is the reconstruction problem for the pair. By Claim 16 it reads: G is
determined by its keys and its J-cards (the cards at the vertices lying in a copy of J).
(M2, the marking under U) For G with a repeated pair and U, and B ∈ Γ·C with
deck G(B, C, ε) = deck G: the multisets {(G − z; {x, y}) : z ∈ J} and
{(G(B, C, ε) − z; {x, y}) : z ∈ J} of graphs with a marked 2-set agree up to isomorphism
(equality of the swap-coloured decks of (J; {A, C}) and (J; {B, C})). With M2 the R1 ∩ U case
becomes the swap-coloured deck question of rounds 35–36 (their R2), and round-36
Corollary 8a (J or its complement disconnected) would apply without the gap. Claim 14
gives M2 under H2; what is missing is M2 when G has an exotic witness triple.
(M3, without U) the normal form itself: for a repeated pair with a second copy of J
(always in R1a), that a hypomorph's two F-cards sit at a pair {x′, y′} with
H − {x′, y′} ≅ J and the pattern of G. Round 35 §2.9 names this gap. Claim 18 gives the
first half whenever the copy balance Δ is ≥ 1 (a deck invariant; Δ = 1 under U and in the
minimal R1a case): H ≅ H(m, m′, σ). Missing: (M3a) the case Δ ≤ 0; (M3b) that a hypomorph
uses the orbit pair (m, m′) of G. In the minimal R1a case M3b reads (Claim 15): no graph of
pure shape G(B, C, ε), B ∈ Γ·C, or G(B, A, ε), B ∈ Γ·A, has the deck of G = G(A, C, ε)
(A ∉ Γ·C); nothing here excludes them.

Not done: the checked proof files were not read beyond one outline; N5 at (a_θ, x); the
detailed form of Claim 7(d) (written in outline); whether the leaf forces twin-freeness;
instances of R1b cases (ii), (iii); any use of the metric conjuncts.

## 5. Continuation

0. **Order of work suggested by Claims 14–18.** For a repeated pair compute Δ (Claim 18).
   Δ ≥ 1: hypomorphs are H(m, m′, σ); then (i) exclude the orbit pairs (m, m′) other than
   that of G (M3b; first invariant: the attachment orbits of the cards with exactly one
   J-vertex, Claim 15(e)), (ii) within the orbit pair of G the problem is a double-coset
   problem, and a marking of the cards at J needs H2 or H2⁺ of Claim 14 (M2). Δ ≤ 0 is
   untouched (M3a). None of this uses the leaf's clauses beyond the three metric
   conjuncts, which are unused too.
1. **"U and H2" / "U, not H2" / "not U" is the useful split of R1**, not R1a / R1b. Under U
   and H2 the pair is as good as a gap pair (Claim 14) and the open problem is R2. Under U
   without H2 the normal form of H is free (Claim 11) and only M2 is missing; a marking
   attempt can use round-35 Theorem 10 as in round-36 Theorem 11 (profile isolation of
   {x, y}), now with the weaker goal "separate {x, y} from the pairs of the exotic witness
   triples", a finite list inside W₁ ∪ {x, y}. Without U there is a second copy {p, q} of J;
   in R1a it is {x, a_θ}, produced by θ, and M3 is missing. The first test case for M3 is
   Claim 15: find a deck invariant that separates the orbit pairs (Γ·A, Γ·C), (Γ·C, Γ·C),
   (Γ·A, Γ·A). The pointed census does not (Claim 15(f)); the end-card orbits of
   Claim 15(e) are the first invariant that does on the control graph. Claim 17(c) writes
   the resulting equation for the pure-C shape in the coordinates of J:
   {Γ·T(gC), Γ·T(g⁻¹C)} = {Γ·T(A), Γ·T′(C)} with |gC ∩ C| = |A ∩ C|, gC ≠ C, where
   C = τ₀⁻¹(N_J(b)) ∪ c·a and A = τ₀(N_J(a)) ∪ c·b. **Next obligation (fully quantified):** for
   every graph J, a ≠ b ∈ J, isomorphism τ₀ : J − a → J − b and bits c, ε such that
   G_J(a, b, τ₀, c, ε) satisfies the hypotheses of Claim 15, no g ∈ Aut(J) satisfies that
   equation together with equality of the remaining cards. The pure-A equation is the
   same computation and is not written here. For a longer Kocay path the same invariant
   exists for every card with exactly one J-vertex.
2. **Non-E pairs.** The card F has two attachments N ≠ N′_θ giving G; for a hypomorph
   H = F + N″ the three sets have equal level counts (degree sequence), and N, N′_θ have
   equal non-returning walk sums (Claim 2). Whether N″ shares the walk sums is the content
   of the checked walk-rigid-apex argument (not read here).
3. **E-type pairs** are the case "x, y similar and every automorphism of the card extends";
   Claim 5(c) makes the extension problem a uniqueness statement for one invariant subset
   N(x) ⊆ F. In R1b this is case (iii) of Claim 3: Γ_A = Γ_C and t² ∈ Γ_C, the round-35
   "smallest orbit" double coset.
4. **Possible formal targets** (finite, Mathlib-friendly, each a statement about
   `SimpleGraph (Fin n)`): Claim 6 (N2 is false at a repeated non-twin pair), Claim 10(b)
   (N11 is false there), Claim 4(i), (ii), Claim 11(b), Claim 14(a)–(c) (uses Kelly's lemma
   for induced subgraphs on n − 2 vertices and the deck bijection; a class statement
   "U, H2 and J disconnected, both diameters ≤ 2 ⟹ reconstructible" would be a new root
   and needs fidelity review and approval). Claim 2(b), (c) need the adjugate
   formula for closed walks or the checked `hww`-type lemma applied to the swap hypomorph
   G.comap (swap x y) (`ideas_r28/algebraic.md` §0); that is the one step with a real Lean
   cost. None of these closes anything; Claims 6 and 10(b) would show two conjuncts of the
   leaf redundant on graphs with a repeated non-twin pair.
5. **Twin-freeness** (needed for Lemma T): Claim 12 reduces it to an upper bound on
   |Q(u, v) ∖ P(u, v)| at a twin pair, i.e. on the copies of G − {u, v} that are not of the
   pointed type of (u, v).
