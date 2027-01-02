# Round 96, angle TWOWALK: two walk values (equitable partition into two cells)

Thinker handoff, 2027-01-02. **Nothing here is checked**; nothing gated, proposed or committed; not independently reviewed.
Tags: [local] = `lake env lean` exit 0, no placeholder, three standard axioms; [stmt] = a Prop that elaborates;
[paper] = argument of this sitting; [script] = attack on a candidate or encoding check, never support; UNVERIFIED = memory.

## 0. Artifacts

- Draft `lean/Recon/Scratch/r96_twowalk/TwoWalk.lean` (about 830 lines). Imports `Mathlib`, `Recon.Basic`, checked
  `L_kelly_weighted_counts` (`walks_al`, `wr`, `wr_succ`, `wr_zero`, `ad`, `align`, `xv`, `xv_unique`, `gp_al`),
  checked `L_found_intertwining_card_extension` (`fill`, `fillHole`, `fillBijective`, `cardAdj`). One block
  (`class_iso_al` and its helpers) is copied unchanged from the local draft `r96_marginals/ClassIso.lean`.
- Command: `cd lean && lake env lean Recon/Scratch/r96_twowalk/TwoWalk.lean`. Last output: six `#print axioms` lines
  (`n3_aligned`, `equit_thr`, `equit_thr_hi`, `noPhantom_reconstructible`, `noPhantomIso_reconstructible`,
  `transport_consumer`), each `[propext, Classical.choice, Quot.sound]`; no error, no warning. Whole proofs compile.
  `TwoClassTransport`, `TwoCompletion` are [stmt].
- Scripts, same folder: `onecard.py` (atlas, named graphs), `phantom_srg.py <g6 file> <w per graph>` (lists of r82).
- `twoClassContent` (`r96_twoclass/TwoClass.lean`): reported to me as a local proof; not compiled here, not used below.

## 1. Grep first (not redone)

(N3) and srg(25,12,5,6) minus a vertex: `r94/classes.md` §3. Module classes, `walk_class_iso`, content counts:
`r96/marginals.md` §3–4. One-graph forms, parity switch: `r95/graphonly.md`. Pure degree class and level-wise half
purity (Theorem D): checked `…__pure_degree_class`, `…__diam2_impure__level_half_pure`. The two-cell class is new.

## 2. Setting and encoding

`Equit X C a b c e`: every vertex of `C` has `a` neighbours in `C` and `b` outside, every vertex outside has `c` in
`C` and `e` outside (`sdeg`, a filter cardinality; for a root statement inline it). Low cell `C`, degree `d = a + b`.

- **Encoding warning.** `TwoWalkClasses` quantifies over one `t`. `Equit` with `a + b ≠ c + e` gives two walk values
  at every `t > n` (`equit_xv` [local]). The converse at a single `t` is not shown: two vertices may share `x(t)`
  without sharing a degree if `ξ₂/ξ₁` is a ratio of small integers [paper, no example, UNVERIFIED either way]. The
  results here are for `Equit`; `TwoWalkClasses` as written may be strictly larger.
- **Only degrees d, d + 1 are hard** [paper]. If the two degrees differ by at least 2, a pair coincidence
  G − x − y ≅ G − x′ − y′ with deg x = deg x′ forces deg y = deg y′ and equal adjacency (number of edges), so the
  graph is in the checked pure degree class. Equal degrees: regular.

## 3. Question 1: the card and the collision

Card at v ∈ C: card degree d − 1 marks P = N(v) ∩ C, card degree d + 1 marks Q = Cᶜ ∖ N(v), and card degree d is
M = A ∪ B with A = C ∖ N[v] and B = N(v) ∖ C. For v ∉ C the same with B = N(v) ∖ C, A = C ∖ N(v). Compiled:

```lean
theorem equit_al (hn : 3 ≤ n) (G K : SimpleGraph (Fin n)) (g : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v))
    (C : Set (Fin n)) (a b c e : ℕ) (hG : Equit G C a b c e) (hne : a + b ≠ c + e) : Equit K C a b c e
theorem n3_equit (G K : SimpleGraph (Fin n)) (C : Set (Fin n)) (a b c e : ℕ) (hG : Equit G C a b c e)
    (hK : Equit K C a b c e) (v v' : Fin n) (hvv : v ∈ C ↔ v' ∈ C) (f : Recon.card G v ≃g Recon.card K v')
    (hf : ∀ u, fill f u ∈ C ↔ u ∈ C) : Nonempty (G ≃g K)
theorem noPhantomIso_reconstructible : Recon.ClassReconstructible (fun n G => ∃ (C : Set (Fin n)) (a b c e : ℕ),
    Equit G C a b c e ∧ a + b ≠ c + e ∧ C.Nonempty ∧ Cᶜ.Nonempty ∧ ∃ v, NoPhantomIso G C a b c e v)
```

- `equit_al` [local]: an aligned hypomorph has the same partition and quotient, vertex by vertex. Proof: walks of
  length 1 and 2 (`walks_al`), no walk vector. So the class and its quotient are transported.
- `n3_equit`, `n3_aligned` [local]: **(N3) of r94 for two cells.** One card isomorphism G − v → K − v′ (holes in the
  same cell) that keeps the cells extends to G ≅ K: u ~ v iff u is short of one neighbour in the cell of v
  (`hole_adj`, stated for any set S kept by the map together with the S-degree).
- `NoPhantom G C a b c e v` (hypothesis on G only): every K′ that agrees with G off v and has an equitable two-cell
  partition D with the same quotient and v in the cell of the same type is isomorphic to G. `NoPhantomIso` adds
  to the phantom K′[D] ≅ G[C] and K′[Dᶜ] ≅ G[Cᶜ]; this is where `class_iso_al` (`walk_class_iso`) enters
  (`cells_al` [local]). Both classes are reconstructible for every n ≥ 3 (`noPhantom_reconstructible`, same shape).
- Resolves the collision in one card: counts against P, Q, M (§4); the two cell graphs (a filter on phantoms).
  Does not: any refinement of the card from card degrees when the card has the swap symmetry of §5.
- Content counts, checked: they give the sum over the 2-colourings of F with j low vertices, not each coloured
  pattern (determined for K₂, K₃, P₃ [paper], not in general). Coloured counts at order n − 1 would be (N3).

## 4. Question 2: concrete conditions, and what they are worth

```lean
theorem equit_thr : Recon.ClassReconstructible (fun n G => ∃ (C : Set (Fin n)) (a b c e : ℕ),
    Equit G C a b c e ∧ a + b + 1 = c + e ∧ C.Nonempty ∧ 2 * b ≤ e)
theorem equit_thr_hi : Recon.ClassReconstructible (fun n G => ∃ (C : Set (Fin n)) (a b c e : ℕ),
    Equit G C a b c e ∧ a + b + 1 = c + e ∧ Cᶜ.Nonempty ∧ 2 * e ≤ b)
```

- [local] E1 (hole in the low cell): a vertex of A has at most b neighbours in Q, a vertex of B at least e − b + 1.
  E3 (hole in the high cell): A at least b − e, B at most e − 1. Every card map there keeps the cells (`thr_class`).
- [paper] By complements (checked `found_reconstructible_compl`), with m₁ = |C|: E2: m₁ + c ≤ 2a + 2; E4:
  m₁ + a + 1 ≤ 2c. Corollary: two regular graphs on equally many vertices joined by a perfect matching
  (b = c = 1) are reconstructible: equal degrees is regular, a gap ≥ 2 is §2, a gap of 1 is E1 or disconnected.
- [paper] A low cell of size ≤ 2: c ∈ {0, m₁} is disconnected or co-disconnected; else m₁ = 2, c = 1, and the cell
  is an edge (A empty) or every other candidate is a twin of the second low vertex in the card. Size 3 is open.
- **Comparison, honest.** E1 and E3 are inside the checked class `level_half_pure` (Theorem D) [paper]: for u ∈ C,
  y ∈ B and a non-adjacent low pair (x′, y′) the two-vertex-deleted graphs have m₂ − b − e + t and m₂ − 2b + t′
  vertices of degree d + 1, unequal when 2b ≤ e; E3 symmetric. So the thresholds are by-products, not new classes. `NoPhantom`/`NoPhantomIso` are not known to be inside or
  outside the checked classes. [script] non-vacuity: C₄ and K₄ joined by a matching (E1), 4K₁, 2K₂ with an 8-cycle
  between (E3), both connected and co-connected, n = 8; no member with n ≤ 7 satisfies a threshold.

## 5. Question 3: the wall

- **The phantom is explicit** [paper]. Let G = S − w, S strongly regular (more generally |C| = c + e, G⁺ = G plus a
  vertex joined to C, regular). For every v the graph "G − v plus v joined to C ∖ {v}" is G⁺ − v: it agrees with G
  off v and has the same quotient with v in the cell of the same type. So the card at v has a phantom as soon as
  S − v ≇ S − w: the quotient data cannot tell which of w, v was deleted last. This is a swap of the two deleted
  vertices, and every count of the card against P, M, Q is symmetric under it.
- [script, refutes "one card and the quotient suffice"] srg(25,12,5,6) − w (15 graphs, two w each, 720 cards):
  every card has exactly one other valid set (the swap); 604 cards have a phantom, 10 of the 30 graphs at every
  vertex. srg(26,10,3,4) − w (10 graphs): 224 of 250 cards, 3 graphs at every vertex. srg(28,12,6,4) − w (8 graphs):
  56 of 216 cards. With the cell-graph filter: 17 cards in the first family keep a phantom, none in the others,
  no graph at every vertex (so `NoPhantomIso` at some vertex is not refuted there; that is not support).
  Atlas n ≤ 7 (5 members), Petersen − v, conference(5, 9, 13, 17) − v, L₂(4) − v, Shrikhande − v: no phantom.
- **Fully quantified missing statement** [stmt], consumer compiled (`transport_consumer` [local]):

```lean
def TwoClassTransport : Prop := ∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n),
    (∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) →
    ∀ (C : Set (Fin n)) (a b c e : ℕ), Equit G C a b c e → a + b + 1 = c + e →
    ∃ v v' : Fin n, (v ∈ C ↔ v' ∈ C) ∧ ∃ f : Recon.card G v ≃g Recon.card K v', ∀ u, fill f u ∈ C ↔ u ∈ C
```

  It is the transport wall again: `CardOrbitwiseOn` with the two cells in place of τ-orbits and no involution. It is
  equivalent to reconstructibility of the class [paper: an isomorphism keeps degrees, hence cells], so it is a
  restatement, not a reduction. The smallest obstruction is a phantom at every vertex that is the same graph K;
  for S − w it can only be S − v with all v ≠ w, which leads to the one step that uses all cards:
- **Two completions per card** [stmt `TwoCompletion`, paper proof]. If |C| = c + e and at every v the only
  completions with the quotient are, up to isomorphism, G and G⁺ − v, then G is reconstructible. Proof: a hypomorph
  K ≇ G is G⁺ − v for every v; G⁺ is regular, so each isomorphism G⁺ − v → G⁺ − v′ extends, and Aut(G⁺) is
  transitive on V(G). If it moves w then G = G⁺ − w ≅ G⁺ − v ≅ K. If it fixes w it keeps C = N(w), so C is empty or
  everything. [script] the hypothesis holds at all 1186 tested cards of the three families above (exactly one other
  valid set each). It is a condition on every card, verified graph by graph, not a parameter condition.
- [paper, UNVERIFIED inputs] A hypomorph of S − w is S′ − w′ with S′ strongly regular with the same parameters:
  K⁺ is regular and cospectral with S (characteristic polynomial of the deck, Tutte 1979; the walk generating
  function is `walks_al`), and a connected regular graph with three eigenvalues is strongly regular. So for S
  determined by its parameters and vertex-transitive, S − w is reconstructible. Not formalised.

## 6. Question 4: the open leaves

- Two walk values and n ≥ 5 give a walk class of size ≥ 3, hence no integral-H1 involution (`walk_class_orbit`,
  r92, local): such a graph is on the noH1 side if it satisfies the other leaf clauses. Nothing excludes that; no
  leaf member is known, so none is known in this class. G24, one of the srg(25) − w graphs, is in checked classes (r81–83).
- What this sitting removes from a leaf: members with `NoPhantom` or `NoPhantomIso` at some vertex (the thresholds
  are already removed by Theorem D). Whether any leaf member has that property is unknown. **This is a side-class
  split; the remainder keeps every counterexample. It is not core progress.**
- Failing settings: `equit_al` and the cell filter use the symmetric walk identities (tournaments not tested);
  `n3_equit` and the phantom wrappers use only a binary relation. Nothing transfers to 3-uniform hypergraphs.

## 7. Verdict, odds (estimates), next obligations

- `TwoWalkClasses` in full: no proof route. One card plus quotient fails on explicit graphs [script]; beyond one
  card the only general step found is `TwoCompletion`. Odds: content counts and cell graphs alone prove
  `TwoWalkClasses`: under 5 %; `TwoCompletion` compiles: 75 %; any of it closes a leaf: under 2 %.
- Next formal obligations, in order:
  1. Builder: `TwoCompletion`. Missing lemma, fully quantified: for G on `Fin n` with `Equit G C a b c e`,
     `a + b + 1 = c + e`, `C.ncard = c + e`, and u ≠ v: every θ : Fin n ≃ Fin n with
     `swpAdj G C v (θ x) (θ y) ↔ swpAdj G C u x y` for all x, y extends to an automorphism of G⁺ (on
     `Option (Fin n)`) sending u to v. Then the orbit argument of §5.
  2. Decide the encoding question of §2: for t > n, do two values of `(tI − A)⁻¹1` force an equitable partition?
     If not, restate `TwoWalkClasses` with `Equit`.
  3. Only then a root: `equit_al` with `n3_equit` is the reusable part; do not propose the thresholds (Theorem D).
