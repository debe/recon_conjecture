# r79 cross-field: Algebra, Group theory, Topology

Nothing here is a result. No step is checked, no Lean file was written, nothing was compiled.
**Verdict: no idea from these three fields survives the five filters of the brief.** What follows
is the record: what was read, each mechanism in field-neutral form, the exact step where it stops
on our problem, and four derived by-products that are *not* ideas (each fails a named filter).

Tags: [ms] = stated in an openai/math manuscript, UNVERIFIED (unreviewed, model-written).
[derived] = my own paper argument, not refereed. [script] = one small script, one evaluator.

Notation (the repo's `DeckMaps G K σ f`, r77): relabel so σ = id; `f z` is a permutation of V
fixing z with `f z` an isomorphism G − z → K − z. Put G_z := (f z)·G, a labelled copy of G with
G_z = K off the star of z. Kelly gives deg_G z = deg_K z, so the defect G_z Δ K is a *balanced*
star: m_z pairs lost and m_z pairs gained at z. `comp f z w` = (f w)⁻¹ (f z).

## 1. Manuscripts read

All under `/home/db/repositories/math/preprints/`. Depth is stated honestly.

| # | Manuscript (folder) | Depth |
|---|---|---|
| M1 | `A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026/build/sections/{introduction,gluing}.tex` | intro "two stages"; gluing section with proofs of Lemmas `glue:perfect-intersections`, `glue:common-core`, `glue:factorization`, statement and half the proof of `glue:lifts` |
| M2 | `Quadratic-Stabilization-of-the-Canonical-Foulkes-Howe-Map-September-25-2026/build/paper.tex` | whole strategy, the diagonal criterion, Lemma `lem:shift` with proof, set-up of Prop. `prop:vanishing` |
| M3 | `Nonsingular-systems-of-equations-over-arbitrary-groups-October-5-2026/build/sections/{introduction,kernel}.tex` (Howie; uses the Kervaire companion) | strategy; the punctured-disk and level-set band construction in full; fixed-space and phase sections not read |
| M4 | `The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/build/sections/intro.tex` | "mechanism of the proof" only |
| M5 | `Rational-homology-and-Quillens-conjecture-September-24-2026/build/sections/01-introduction.tex` | cycle construction and propagation paragraphs only |
| M6 | `Strong-Ulam-Stability-Characterizes-Amenability-October-5-2026/build/strong-ulam-stability.tex` | introduction and construction outline only |
| M7 | `Parabolic-intersections-in-Artin-groups-September-23-2026/build/sections/01_intro.tex` | "from relative families to stabilizers" only |
| M8 | `Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026/build/introduction.tex` | "the proof" paragraph only; a construction, nothing to transfer |

Chosen by mechanism: M1 (gluing partial extensions), M2 (injectivity of a canonical map between
symmetric-group modules), M3 (solving for one unknown from many relations), M4 (local–global
counting by divisibility), M5 (existence by parameter count), M6 (almost-compatible ⇒ compatible),
M7 (subgroups as exact stabilisers). Not opened: cosmetic surgery (11k lines; by its catalogue
entry an invariant-of-filling argument), Hilbert–Smith, the chromatic papers, direct finiteness
(counterexample constructions).

## 2. Mechanisms, and where each stops

### M1. A rigid common core pins every local extension [ms]
- **Mechanism.** Homomorphisms β_i : U_i → Aut(T) all extend one α : A → Aut(T). If a subgroup Q
  normal in every U_i has α(Q) = Inn(T), then β_i(u) is forced by
  α(u q u⁻¹) = β_i(u) α(q) β_i(u)⁻¹, because Inn(T) has trivial centraliser in Aut(T). Forced
  extensions agree, so they glue to one β on ⟨U_i⟩ (Lemma `glue:common-core`). What pays: a
  centraliser-free image on a piece common to all domains. A second branch (core killed) glues a
  different extension from three rank-two faces; the dichotomy is paid by simplicity of T.
- **On our problem.** Domains U_i ↔ cards V∖z; β_i ↔ `f z`. The analogue of Q is a set R ⊆ V with
  (i) all `f z` (z ∉ R) equal on R, and (ii) traces x ↦ N(x) ∩ R injective off R (the "trivial
  centraliser"). Then `f z x` is forced for x ∉ R, the maps agree on overlaps and glue.
- **Failing step.** (i). In M1 the common α is a hypothesis: the β_i are restrictions of one
  another on overlaps, and the difficulty is extending over a *generated* group. Ours is the
  opposite: gluing is free (section 3.1), agreement on overlaps is the whole problem. Nothing in
  the deck makes two card maps agree on R unless G[R] has a unique copy in K.
- **Already in the library.** That hypothesis is the checked sibling line (`unique_copy_gluing`,
  `h1_rigid_connected`, RigidHub r48). M1 adds no new class. The simplicity dichotomy would need a
  normal-subgroup lattice of card maps; card maps form a coset of Aut(G − z), not a group.

### M2. Weight-string injectivity of a canonical map [ms]
- **Mechanism.** Surjectivity of Sym^b(Sym^a V) → Sym^a(Sym^b V) is turned, by an annihilator
  criterion, into: a symmetric form vanishing on a spanning family of "diagonal" tests is zero.
  Each step cancels a directional derivative D by ‖Dh‖² − ‖D*h‖² = (p − q)‖h‖² (Lemma `lem:shift`),
  injective when p > q. What pays: positivity of an inner product in the upper half of an sl₂
  string.
- **On our problem.** The same lemma on the Boolean lattice is the full-rank statement for
  inclusion matrices: the down map from level n to level n − 1 is injective on labelled data.
- **Failing step.** The deck is the down map followed by the quotient by Sym(V) on each level
  separately; the unlabelled map has a large kernel (`attack_map.md` §1, `fields_menu.md` §9). A
  linear, positivity-paid argument cannot use "the input is a single orbit". Dead as recorded;
  it is also verbatim for hypergraphs (filter 1 fails).

### M3. A putative obstruction realised as a planar surface with paired bands [ms]
- **Mechanism.** A hypothetical kernel element is drawn as a map from a punctured disk; level sets
  of the variable-circle maps give disjoint bands pairing occurrences of each unknown; a
  subadditive spectral phase, balanced against Euler characteristic, forces the one remaining
  boundary word to be trivial. What pays: planarity, Euler characteristic, a faithful trace, and a
  mapping-degree bound for unitary matrices (rational nonsingularity of exponent sums).
- **On our problem.** The partial permutation `comp f z w` (domain V∖{z,c}, range V∖{a,w})
  decomposes pairs of vertices into chains: adjacency is constant along a chain, and chains run
  from the 2n − 3 pairs meeting {a,w} to the 2n − 3 pairs meeting {z,c}. These are the bands.
- **Failing step.** A band carries one bit (adjacent or not) and there is no additive quantity
  with a global balance: no analogue of Euler characteristic or of the trace inequality. The
  chain decomposition alone is Kocay 1984, Lemma 1.3 (`card_maps_beyond_counts.md` §1.1). The
  degree argument needs a connected compact group; the relaxation of Sym(V) to O(n) or to doubly
  stochastic matrices lands in generalised cospectrality and fractional isomorphism, which agree
  by hypothesis (dead list).

### M4. Local–global equality by unbounded divisibility [ms]
- **Mechanism.** An alternating sum over chains equals a difference of counts; each error term is
  a tuple count shown divisible by p^h for every h, hence zero. What pays: a free action (index of
  a torsor) supplying the divisibility uniformly.
- **On our problem [derived].** Call φ ∈ Sym(V) *good at z* if φ restricts to an isomorphism
  G − z → K − φz. Good at two vertices plus equal edge counts ⇒ isomorphism. So
  n·|Iso(G,K)| + E(G,K) = Σ_{z,w} [G−z ≅ K−w]·|Aut(G−z)| = n·|Aut G| + E(G,G),
  E = number of bijections good at exactly one vertex. Aut(G) and Aut(K) act freely on these
  sets; inversion is an involution on the near-automorphisms of G.
- **Failing step.** The only groups acting are Aut(G), Aut(K) (trivial in the hard case) and, on
  H1 leaves, ⟨τ⟩. The mod 2 count under τ is Smith theory, recorded as FPK (`fields_menu.md`
  §6.2). There is no group whose order grows, so no "divisible by every p^h". And
  "E(G,K) = E(G,G)" is equivalent to G ≅ K (filter 3).

### M5. Existence because parameters outnumber constraints [ms]
- **Mechanism.** A nonzero cycle exists since the coefficient space (frames, bounded below by a
  PBW / Golod–Shafarevich series estimate) is larger than the number of boundary equations; a
  propagation step carries it to the ambient group.
- **Failing step.** This is the Lovász–Müller shape. Its vertex version needs the Nash-Williams
  inclusion–exclusion at order n, which collapses (`fields_menu.md` §8, dead end 3), and it is
  signature-generic.

### M6. Almost-compatible families near compatible ones [ms, positive direction cited there]
- **Mechanism.** (Kazhdan, quoted in M6.) An ε-homomorphism of an amenable group is corrected to a
  homomorphism by averaging the defect; the defect shrinks quadratically. What pays: an invariant
  mean. M6 itself builds the converse: pair comparisons compose exactly for a fixed set of
  markings and fail when a third is added, detected by a quadratic form.
- **On our problem.** Each `f z` is an "almost isomorphism" (defect in one star, 2·m_z ≤ n − 1
  pairs out of n(n−1)/2).
- **Failing step.** There is no group to average over: the index set V of the cards carries no
  action compatible with the maps, and the two-object groupoid {G, K} has no arrows yet. Averaging
  over Sym(V) is Prop AV (real fake hypomorphs exist, `fields_menu.md` §1.3). Permutation
  stability results enlarge the underlying set, as EPPA does (r14 t4: vacuous without a bound).

### M7. Subgroups as exact stabilisers of transported objects [ms]
- **Mechanism.** Each parabolic subgroup is the full stabiliser of a transported object in a
  faithful action; an intersection of two becomes a stabiliser inside the smaller group and is
  handled by induction on the rank.
- **On our problem.** Aut(K − z) ∩ Stab(w) = Stab_{Aut(K−z−w)}(N_K(w)∖z). The three groups
  Aut(K − z − w) ⊇ Aut(K−z)_w, Aut(K−w)_z are an amalgam-shaped triple, and K is coded by
  (K − z − w; two marked subsets; one bit).
- **Failing step.** This is the marked-deck statement MDS of r35–r38 (`open_core.md` §1) in group
  language. Stabiliser calculus relates the three groups on the K side and on the G side
  separately; it gives no arrow between the sides. "Needs control of Aut(G − {u,v})" (r77) stands.

## 3. Derived by-products (not ideas; each fails a filter)

### 3.1 The sheaf form, and why there is no obstruction class [derived]
For S ⊆ V let I(S) be the set of induced embeddings G[S] → K. For n ≥ 3 every pair of vertices
lies in some V∖z, so a family of sections on the cover {V∖z} that agrees on overlaps glues to a
unique element of Iso(G,K): I is a sheaf for this cover. This is the step that breaks at n = 2
(the pair {x,y} lies in no member; the nerve of the cover is S^{n−2}, disconnected for n = 2).
Obstruction theory wants the local sections to form a torsor under a sheaf of groups. Here
Aut(G − z) acts simply transitively on Iso(G − z, K − z), but these groups do not restrict:
an automorphism of G − z does not preserve V∖{z,w}. So there is no coefficient system and no
class; the "cocycle" `comp f z w` takes values in partial automorphisms of G and its triviality
is `iso_iff_comp_one` (r77). Fails filter 3, and the sheaf exists verbatim for tournaments and
hypergraphs (filter 1). Tits-style "the amalgam of corank-1 pieces determines a simply connected
object" stops at the same place: the deck gives the pieces without their inclusions.

### 3.2 Euler characteristic of the agreement complex [derived]
For φ ∈ Sym(V) let D_φ be the disagreement graph on V (pairs where φG and K differ). φ embeds
G[S] iff S is independent in D_φ, so the "good sets" of φ are the independence complex of D_φ.
Σ_φ i_k(D_φ) is a Kelly count for k < n, hence equal for (G,K) and (G,G). Summing with signs,
  (−1)^n (|Iso(G,K)| − |Aut G|) = Σ_φ I(D_φ^{G,K}; −1) − Σ_φ I(D_φ^{G,G}; −1),
and a term vanishes whenever D_φ has an isolated vertex. So only bijections that disagree at
every vertex contribute. This is Nash-Williams / ACKR inclusion–exclusion read on the Boolean
lattice; D_φ is also a graph for tournaments, so no step breaks there. Fails filter 1.

### 3.3 Where tournaments differ in module terms [derived; script for n = 6]
A graph is a 0/1 vector in the permutation module on unordered pairs (trivial character of S₂);
a tournament lives in the sign-twisted module. Consequence: for tournaments T, T′ the parity of
|D_φ| equals sgn(φ) up to a constant (`parity.py`, 5 random pairs at n = 6, all 720 bijections:
constant). For graphs |D_φ| ≡ e(G) + e(K) is constant and carries no sign. So in tournaments a
card map has a canonical sign tied to the parity of its star defect (and Aut of a tournament is
even); in graphs the corresponding datum is the *balance* of the star defect, which is exactly
Kelly's degree lemma. This sharpens filter 1 (it is the Egrot–Hirsch degree-associated remark of
`fields_menu.md` §2 in one line) but produces no map. Fails filter 2.

### 3.4 Holonomy group [derived]
The composites `comp f z w` satisfy comp(w,x)·comp(z,w) = comp(z,x) and generate a subgroup Γ of
Sym(V); δ(π) = πG + G is a coboundary 1-cocycle of Sym(V) in F₂[pairs] and each generator has δ
inside two stars. G ≅ K iff some generator has δ = 0. Finite order of a generator ρ gives only the
tautology (1 + ρ + … + ρ^{N−1})·δ(ρ) = 0. Restatement (filter 3).

## 4. Why nothing passes

Every mechanism in these fields that turns local maps into a global one pays with one of:
1. a **rigid common piece** on which the local maps are already known to agree (M1) — this is the
   checked unique-copy / rigid-orbit line, and the open leaves are exactly where it is absent;
2. a **group to average or count over** (M4, M6, transfer, Smith theory) — the only groups present
   are Aut(G), Aut(K) and ⟨τ⟩, and their contribution is FPK and Lemma S, both recorded;
3. a **linear positivity or dimension count** (M2, M5) — signature-generic and blind to the
   single-orbit condition;
4. a **conserved additive quantity along a geometric pairing** (M3) — the pairing exists (Kocay
   chains) but graphs supply no conserved quantity beyond one bit per chain;
5. an **amalgam with its inclusions** (M7, Tits, obstruction theory) — the deck forgets them.

No Lean obligation was typed because no first obligation survived filters 1–3; typing a
restatement would have been padding. No kill test was needed beyond the parity script in 3.3
(scratch only, not in the repo).

## 5. For whoever continues

- The one usable sharpening is 3.3: a graph-specific argument must *use the balance of the star
  defect* (m lost, m gained at z) in a way that has no meaning for an odd defect. Any O2 argument
  that would run with unbalanced stars is wrong by Stockmeyer.
- 3.1 names the n = 2 step for every gluing argument: "each pair lies in a card".
- M1's second branch (a different gluing when the core is killed) has no graph analogue I could
  state; if someone finds a simplicity-like dichotomy for card maps (prime J in MDS is the
  candidate, `open_core.md` §1), `glue:lifts` is the template to read.
