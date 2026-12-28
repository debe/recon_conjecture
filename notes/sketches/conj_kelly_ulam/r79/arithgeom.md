# Round 79, cross-field thinker: number theory, algebraic/complex geometry, differential geometry

2026-12-28. **Nothing here is checked. Nothing is claimed for the conjecture or for any leaf.**
Sources are openai/math manuscripts, UNVERIFIED (model-written, unreviewed); paths are under
`/home/db/repositories/math/preprints/`. Tags: [proof] = the named proof read line by line;
[strategy] = introduction and proof outline only; **derived** = my own argument, not
refuter-checked; **script** = one evaluator, my script; **compiled** = local `lake env lean`, exit 0.

Result in one line: eight mechanisms tried on the step "many unrelated f_z become one map"; seven
die at the two-card overlap or at convexity; one family of small lemmas survives the five filters
(frame continuation, §3), with one compiled proof and low confidence that it reaches a leaf.

## 1. Manuscripts and mechanisms (field-neutral)

| # | Manuscript (catalogue no.) | Level | Mechanism |
|---|---|---|---|
| M1 | `Open-Homomorphisms-of-Global-Solvably-Closed-Galois-Groups-October-5-2026/build/sections/{introduction,identification}.tex` (031, Uchida) | [proof] Prop. `prop:identify-normalized` | A given global map β is compared with a reference map σ. Each local place q yields a conjugator a_q in a *finite* group R; pigeonhole gives one a for infinitely many q; a detection theorem (a character vanishing at infinitely many degree-one primes is zero) upgrades "agrees at many places" to "agrees"; a faithful representation turns equal pullbacks into equal maps; compactness glues the levels. Paid by: finite conjugator range against infinitely many places. |
| M2 | `The-Bogomolov-Pop-reconstruction-theorem-September-23-2026/build/{introduction,local-theory,reconstruction}.tex` (009) | [strategy]; Lemma `local:commuting` [proof, first half] | One global isomorphism of a *linear* invariant (completed K^×) that respects a *quadratic* relation (alternating pairs, x + (1−x) = 1) is forced to come from an isomorphism of objects. Paid by: the quadratic relation ties the linear data to incidence (valuations, then projective geometry). |
| M3 | `The-p-adic-section-conjecture-October-6-2026/build/sections/{01-introduction,03-patching}.tex` (019) | [proof] Prop. `prop:patching`; [strategy] rest | (a) Patching: kill a local obstruction by pulling back along an auxiliary cover with the same obstruction, replace the bad piece by a trivial one on pairwise *disjoint* discs; "no further cocycle condition, as those disks are disjoint". (b) Two-valuation principle: an exotic section would give one field two independent henselian (unique-extension) structures, which is impossible. |
| M4 | `Etale-covers-with-a-prescribed-exterior-sheet-September-24-2026/build/sections/01-statement.tex` (019) | [strategy] | Build one cover that is trivial on a prescribed compact region and non-trivial over each small disc, from characters on cycles of a skeleton graph, then assemble all conjugates. A construction of locally trivial twists. |
| M5 | `Topological-triviality-of-mu-constant-families-of-surface-singularities-September-24-2026/build/sections/01-introduction.tex` (064) | [strategy] | Along a *family* joining two objects, 0 = Σχ_c + δ with δ ≥ 0 and 0 ≤ (K+B)² ≤ 3χ_c squeeze every term to 0; the forced equality gives a simultaneous normal form; lifted vector fields integrate to the isomorphism. Paid by: a connecting path and two inequalities of opposite sign. |
| M6 | `The-metric-Blaschke-theorem-September-23-2026/build/sections/00-introduction.tex` (344) | [strategy] | Extremal rigidity: a lower bound against a model with a strict-convexity remainder, an independent upper bound, equality identifies the object with the model. |
| M7 | `Smooth-isometric-immersions-of-closed-surfaces-into-Euclidean-four-space-September-23-2026/build/introduction.tex` (333) | [strategy] | Start below the target ("short"), write the defect as a finite sum of rank-one, locally supported primitives, remove them one at a time by local moves plus an exact correction. Paid by: extra codimension (flexibility) and a monotone order. |
| M8 | `Universal-cover-splitting-for-compact-Kahler-manifolds-September-23-2026/build/intro.tex` (052) | [strategy] | Box filling: a map given on two faces of a box (Hartogs figure) extends uniquely to the box; a grid of boxes continues local product charts; monodromy on the simply connected cover gives the global map. Paid by: unique continuation of rigid (holomorphic) maps. |

Not opened beyond the catalogue: 001/032 (specialisation of Hodge classes), 016, 018, 027, 041,
062/063/067, 339, 348. Sweep B already covers the Dec arithmetic batch.

## 2. Running each mechanism on the f_z: where it fails

Notation (derived, standard in this repo): φ_z := f_z ∪ {z ↦ σz}, a bijection V(G) → V(K) that is
an isomorphism off the star of z; S_z := f_z⁻¹(N_K(σz)); K_z := G with z re-attached to S_z, so
φ_z : K_z ≅ K; g_zw := φ_w⁻¹φ_z : K_z ≅ K_w.

- **M1 (pigeonhole on conjugators).** Places = the n vertices; conjugator of place z relative to
  place w = g_zw ∈ Sym(V). *Failing step: the pigeonhole.* The conjugator range is not bounded
  against the number of places (n places, up to n! conjugators), there is no tower of finite
  levels and no compactness; at any deck-canonical level (degree classes, colour refinement)
  all f_z agree trivially, and at the discrete level nothing forces two to agree. There is also
  no reference map σ: in M1 the input is already one global homomorphism, here it is the output.
  What survives is the *detection* half (agreement on a small set forces agreement): §3.
- **M2 (linear map respecting a quadratic relation).** Graph analogue (UNVERIFIED citation:
  Kim–Makar-Limanov–Neggers–Roush 1980, Droms 1987; exterior face rings): G ≅ K iff some
  Φ ∈ GL_n(F) has Λ²Φ(N_G) = N_K, N_G := span{e_u ∧ e_v : uv ∉ E(G)}. This enlarges the transport
  group from S_n to GL_n, so sums of card maps become candidates. *Failing step:* for
  Φ = Σ_z P_{φ_z}, with M_{ux} := #{z : φ_z u = x}, the condition is
  M_{ux}M_{vy} − M_{uy}M_{vx} = 0 for every non-edge uv of G and edge xy of K. The diagonal terms
  z = w are fine; the cross terms z ≠ w are exactly "two card maps at once". No cancellation
  mechanism. The equivalence holds verbatim for tournaments (quantum affine spaces) and
  hypergraphs (Stanley–Reisner), so no graph-specific step either. Dead.
- **M3a (patching on disjoint discs).** The nerve {V∖z, star of z} is a star, so no cocycle
  condition: this is exactly "K ≅ G re-attached at z along S_z" (opening O2), already the
  repo's language. The auxiliary-cover step has no analogue: any operation on the unknown graph
  (join with K₁, double cover) does not commute with the deck (sweep B §5 made the same point).
  **M3b (two rigid structures).** Needs "henselian" = the card determines its one-vertex
  extension uniquely; that is card-rigidity (r38 O3a), the hypothesis, not a tool. Dead.
- **M4.** Constructs abelian, locally trivial twists; the abelian local-global group is already
  settled (fields_menu §7.1). Dead for both directions.
- **M5 (squeeze along a family).** *Failing step: the family.* The only path from G to K with
  structure is S_0 = N(z), …, S_k = S_z, switching one neighbour of z at a time; the intermediate
  graphs share one card with G and are not hypomorphic to it, so no invariant is constant along
  the path. Also, hypomorphism is symmetric in (G, K): a one-sided inequality Φ(K) ≥ Φ(G) for
  hypomorphs is an equality for free, so any squeeze must use a *relative* functional.
- **M6 (extremal rigidity, positivity of a quadratic form).** Derived: with c ≥ −λ_min (G, K are
  cospectral by Tutte, literature, UNVERIFIED here), F(X) := tr((A_G + cI) X (A_K + cI) Xᵀ) is convex on the Birkhoff polytope, and
  F(P) = 2·e(P) + c²n on permutations, e(P) = edges of G sent to edges of K. So
  **any doubly stochastic X with F(X) > 2(m − 1) + c²n certifies G ≅ K** (a convex function is
  maximised at a vertex). This is a genuine fractional-to-integral transport statement, specific
  to symmetric matrices. *Failing step: Jensen.* Every doubly stochastic X is a convex
  combination of permutations, and F(X) ≤ Σ λ_i F(P_i); if no P_i is an isomorphism the right
  side is ≤ 2(m − 1) + c²n. In particular the average of the φ_z never certifies. A certificate
  must already contain an isomorphism with weight near 1. Dead.
- **M7 (remove the defect primitive by primitive).** The defect of φ_z is rank-one and local
  (the star of z, pairs zv with v ∈ N(z) Δ S_z). *Failing step: the local move.* Composing φ_z
  with a transposition (a b) creates |N(a) Δ N(b)| new defects off z; it removes two defects
  only when a ∈ N(z)∖S_z, b ∈ S_z∖N(z) are twins in G − z. In general a defect-reducing move is an
  automorphism of the card carrying N(z) to S_z, i.e. the conclusion. No shortness order. Dead.
- **M8 (box filling).** The filling step is the checked two-card gluing (trivial Hartogs); the
  hypothesis "the two faces agree on the edge" is the two-card wall. What transfers is *unique
  continuation*: agreement on a small rigid set propagates. This is §3.

Common failing step of M1, M2, M5, M7, M8: one needs a statement about two cards at once, and
the mechanisms pay for it with something a finite deck does not have (infinitely many places,
a connecting family, flexibility, analytic continuation over a connected parameter space).

## 3. What survives: frame continuation (unique continuation for card maps)

Source: the detection step of M1 and the continuation step of M8 (also the standard fact that
an isometry is fixed by its 1-jet). Not found in `fields_menu.md`, `open_core.md`,
`attack_map.md`, `notes/rounds/` (grep: separating set, identifying, trace, pigeonhole, frame).

**Definition.** B ⊆ V *separates* G if distinct vertices outside B have distinct traces
N(u) ∩ B. (A separating B has |B| ≥ log₂(n − |B|); twin-free graphs with all |N(u) Δ N(v)| ≥ εn
have separating sets of size O(log n / ε).)

**FC (candidate Prop `FrameContinuation`, statement compiled, no Lean proof).** Let z ≠ w,
f_z : G − z ≅ K − z′, f_w : G − w ≅ K − w′, B ⊆ V∖{z, w} separating G, f_z = f_w on B, and
e(G) = e(K). Then G ≅ K. Only two cards and the edge count are used.

Paper argument (derived). Put B′ = f_z(B) = f_w(B). In K, the vertices outside B′ ∪ {z′} have
pairwise distinct traces on B′ (transport by f_z), and likewise outside B′ ∪ {w′}. For
v ∉ B ∪ {z, w}, f_z(v) and f_w(v) have the same trace, so they are equal unless f_w(v) = z′ and
f_z(v) = w′; this happens for at most one v*. If v* exists, counting vertices of K gives
f_z(w) = f_w(z) =: x, and the trace of x read through f_z and through f_w gives
tr_B(w) = tr_B(z), against separation. The same argument excludes z′ = w′. So f_z = f_w on
V∖{z, w}, counting gives f_w(z) = z′, and φ := f_z ∪ {z ↦ z′} is an isomorphism on both cards.
Every pair except {z, w} lies in one of the two cards; e(G) = e(K) settles {z, w}.

**Contrapositive for an exotic system (derived).** If K ≇ G then for all z ≠ w and all choices of
card maps, Fix(g_zw)∖{z, w} is not a separating set of G: exotic composites share with
non-trivial automorphisms the property that their fixed set never separates.

**Filter 1 (graph-specific).** The continuation works for any binary structure; the last step
does not.
- Tournaments: the pair {z, w} is decided by nothing: every tournament has C(n,2) arcs and the
  score of the deleted vertex is not recognizable (Stockmeyer pairs have different
  degree-associated decks, fields_menu §2).
- 3-uniform hypergraphs: two cards miss the n − 2 triples {z, w, u}; the edge count fixes their
  number only. (Kocay's pairs live exactly there.)
- Infinite graphs: no finite edge count; n = 2: no B exists inside V∖{z, w} = ∅ that separates,
  and the edge count is not recognizable (anchor K₂ vs 2K₁).

**Filter 2 (transport).** The map is φ = f_z ∪ {z ↦ f_w(z)}. The required compatibility drops from
the n − 2 common vertices to a separating frame.
**Filter 3 (not a restatement).** FC is an implication from two cards; it says nothing when no two
card maps agree on a frame. It is not equivalent to G ≅ K being derivable from the deck.
**Filter 5 (kill test, script, run).** `lean/Recon/Scratch/r79_arithgeom/fc_kill.py`, exhaustive
n ≤ 6: WLOG f_z = id (K = G re-attached at z to S, |S| = deg z, S ≠ N(z)); every isomorphism
f_w : G − w → K − w′ enumerated; agreement set tested for separation.

| n | (G, z, S, w, w′, f_w) instances | agreement set separates, equal edges, K ≠ G | same without the edge count |
|---|---|---|---|
| 3, 4, 5 | 208; 3 856; 50 400 | 0; 0; 0 | 8; 76; 504, all non-isomorphic |
| 6 | 711 240 | 0 | 3 984, all non-isomorphic |

So FC survives, and the edge-count hypothesis is necessary (the n = 2 mechanism reappears as
K = G ± the edge zw). The test attacks the lemma and its encoding only; it is no evidence about
the conjecture.

### 3.1 The pigeonhole consumer, and why it is not proposed

`RareFrame` (candidate Prop, statement compiled): if B separates G, G[B] is asymmetric and
s(G[B], G) + |B| < n, then G is reconstructible. Sketch: Kelly gives s(G[B], K) = s(G[B], G);
the n − |B| card maps avoiding B send B onto one of the s copies in K, each in one way; two
coincide; FC. Equivalently, in a counterexample every asymmetric separating induced subgraph on
b vertices has at least n − b copies. This is the Müller/Bollobás random-graph regime and a side
class with no consumer for its negation: **dead by the brief's rule**, recorded only as the M1
pigeonhole made exact.

### 3.2 Orbit-frame form aimed at the recorded H1 blocker (compiled proof)

`CardOrbitwiseOn` (r41/r48) asks for one card map f : (twist Q) − x ≅ G − x with
f v ∈ {v, τv} **for every v**. `orbitFrame` (theorem, compiled, axioms propext,
Classical.choice, Quot.sound): if τ is an involution, B is τ-closed with x ∉ B, f is orbitwise
**on B**, K and G have the same quotient traces onto B (the unordered pair
{Adj u b, Adj u τb}, for u ∉ B, b ∈ B), and the quotient traces onto B separate the τ-orbits
outside B, then f is orbitwise everywhere.

- Intended use: weaken the conclusion required of the blocker from all of V to a
  quotient-separating τ-closed frame. The quotient-trace hypothesis on K should be automatic
  for an aligned twist (the twist complements whole blocks, so it swaps the two adjacencies in a
  matching block and fixes empty and complete blocks). **Not typed or compiled here.**
- Not a restatement: the hypothesis on f is strictly weaker than the blocker's conclusion; the
  lemma is G-and-f-local and elementary.
- Graph-specific step: none inside the lemma (it holds for any binary relation). The
  graph-specific steps are in its consumers: the repo's "one orbitwise card map ⇒ cut" and H1
  (symmetric integral walk data). Stated plainly so that nobody credits the lemma with more.
- What is still missing, exactly: a reason for *some* card map to be orbitwise on *some* frame.
  The only source I see is card-nameable orbits (for example orbits whose degree d is unique
  with no orbit of degree d ± 1: every card map with x outside fixes such an orbit setwise).
  Whether the leaves have a quotient-separating family of nameable orbits is a G-only question
  that I did not evaluate (membership tables are excluded by the brief).

## 4. Lean artefacts

- File: `lean/Recon/Scratch/r79_arithgeom/frame.lean` (imports `Mathlib`, `Recon.Basic`).
- Command: `cd lean && borg schedule run --label r79arithgeom -- lake env lean Recon/Scratch/r79_arithgeom/frame.lean`
- Last output: `'Recon.Scratch.r79_arithgeom.orbitFrame' depends on axioms: [propext,
  Classical.choice, Quot.sound]`, job J2086 `status=0`.
- Statement-only (candidate Props, elaborate, no proof): `Separates`, `FrameContinuation`,
  `RareFrame`, `QTraceEq`, `OrbitFrame`.
- Full proof compiles: `orbitFrame : OrbitFrame` (about 55 lines; first attempt timed out in
  `tauto`, replaced by explicit rewrites).
- Not gate-shaped (namespace, `#print axioms` line); a builder would have to reshape it.

Exact statements:

```lean
def Separates {n : ℕ} (G : SimpleGraph (Fin n)) (B : Set (Fin n)) : Prop :=
  ∀ u v : Fin n, u ∉ B → v ∉ B → (∀ b ∈ B, G.Adj u b ↔ G.Adj v b) → u = v

def FrameContinuation : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (z w z' w' : Fin n), z ≠ w →
    ∀ (fz : Recon.card G z ≃g Recon.card K z') (fw : Recon.card G w ≃g Recon.card K w')
      (B : Set (Fin n)) (hz : z ∉ B) (hw : w ∉ B),
      Separates G B →
      (∀ (b : Fin n) (hb : b ∈ B),
        ((fz ⟨b, fun h => hz (h ▸ hb)⟩ : ({z'}ᶜ : Set (Fin n))) : Fin n)
          = ((fw ⟨b, fun h => hw (h ▸ hb)⟩ : ({w'}ᶜ : Set (Fin n))) : Fin n)) →
      G.edgeSet.ncard = K.edgeSet.ncard →
      Nonempty (G ≃g K)

def OrbitFrame : Prop :=
  ∀ (n : ℕ) (G K : SimpleGraph (Fin n)) (τ : Equiv.Perm (Fin n)) (x : Fin n)
    (f : Recon.card K x ≃g Recon.card G x) (B : Set (Fin n)),
    (∀ v, τ (τ v) = v) → (∀ b ∈ B, τ b ∈ B) → x ∉ B →
    (∀ v : ({x}ᶜ : Set (Fin n)), v.1 ∈ B → (f v).1 = v.1 ∨ (f v).1 = τ v.1) →
    (∀ u b, u ∉ B → b ∈ B → QTraceEq K G τ u u b) →
    (∀ u v, u ∉ B → v ∉ B → (∀ b ∈ B, QTraceEq G G τ u v b) → v = u ∨ v = τ u) →
    ∀ v : ({x}ᶜ : Set (Fin n)), (f v).1 = v.1 ∨ (f v).1 = τ v.1
```

## 5. Assessment and next obligation

- Confidence that §3 moves a leaf: **low**. It lowers the amount of agreement needed (from n − 2
  vertices, or all orbits, to a separating frame) and does not supply any agreement. No route
  from the deck to agreement on a frame is known to me; the degree-nameable source is a side
  class unless a leaf clause is shown to force it.
- Not claimed: that FC is new in the literature (no source searched; attribution UNVERIFIED);
  that either lemma shrinks a leaf.
- The one next fully quantified obligation, if the coordinator wants this line continued:
  a Lean proof of `FrameContinuation` (two-card, about 150 lines, uses only `Recon.Basic` and
  finite counting; the paper argument is in §3), then the bridge
  `∀ aligned twist Q, ∀ u ∉ B, ∀ b ∈ B, QTraceEq (twist Q) G τ u u b` from the r41 definitions,
  which would turn `orbitFrame` into the statement `CardOrbitwiseOnFrame → CardOrbitwiseOn`.
- Everything else in my three fields: **nothing survives the filters** (§2).
