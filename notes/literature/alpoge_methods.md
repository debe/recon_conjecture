# Alpöge's methods (GRH with Claude; the Jacobian counterexample) and what they suggest for lemma ML

This note is paper only and nothing in it is checked. Its target is lemma ML of the signed-cover
problem (`notes/rounds/16.md` §2, `notes/rounds/17.md`). Under H1, with Q not a cut of M_τ, some
card map must preserve τ-orbits on the lift of a Q-odd cycle. Equivalently, Q is a cut. Or give a
counterexample.

Sources were opened on 2026-12-05. Tags:
- [P] primary source read in full text;
- [N] near-primary source read in full text (an expository paper by a named mathematician);
- [S] secondary source, journalism or blog;
- UNVERIFIED: not confirmed from any source I could open.

## 0. Sources and corrections to the brief

| Id | Source | Read |
|---|---|---|
| R | L. Alpöge, announcement note, 4 pp., 20 Nov 2026, https://alpo.ge/remark.pdf | [P], full text |
| RO | M. O. Rubinstein, *An outline of the shortened proof of the Riemann hypothesis*, v1.5.7, 29 Nov 2026, https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf | [N], abstract, §0, closing remarks, App. A intro |
| RP | Rubinstein's index page, same directory: timeline, file list, verifications | [N] |
| A | L. Askianakis (Stanford), *Recombining earlier mathematics in an AI-assisted proof: The Alpöge–Claude Lean proof of the Riemann hypothesis*, arXiv:2612.00887, 1 Dec 2026 | [N], full text |
| E | A. van den Essen, *An elementary way to find a counterexample to the Jacobian Conjecture*, arXiv:2609.17795, 15 Sep 2026 | [N], §§1–2 |
| Ga | S. Gao, *Counterexamples to the Jacobian conjecture in dimensions greater than two*, arXiv:2608.00222 v2, 4 Nov 2026 | [N], abstract, §§1, 3 |
| dB | M. de Bondt, *Alpöge's counterexample to the JC, Economic Stabilization, and Zhao's Vanishing Conjecture*, arXiv:2610.24889, 17 Oct 2026 | abstract only |
| JC | J. D. Cook blog, 21 Jul 2026; DataCamp blog; Fast Company 91577272 (HTTP 403, search snippet only); Smithsonian (HTTP 403) | [S] |

Corrections to the brief:
- arXiv:2612.00887 is by **Leonidas Askianakis**, not by Rubinstein et al. Rubinstein's material is
  the Waterloo page (RO, RP).
- I found **no** Scientific American or Nature article on either result. Two searches turned up
  only Fast Company, Smithsonian, SCMP, TechCrunch and blogs. Anything attributed to SciAm or
  Nature is UNVERIFIED.
- The proof is **announced** and the Lean development compiles: RP lists checks by Rubinstein,
  A. Sutherland (MIT), E. Arledge and B. Naskręcki. It is not refereed. A §2 says the endpoint
  side conditions are visible in the statement definitions. Whether the formal statements match
  the intended RH/GRH statements is a fidelity question this note does not settle.
- Alpöge's own post on the Jacobian counterexample (X, 19 or 20 July 2026; the sources disagree)
  was not opened. Its content is UNVERIFIED beyond what E and Ga quote.

## 1. What he actually did

### 1.1 GRH for Dirichlet L-functions (announced 20 Nov 2026)

**Scale and form.** The original Lean release has 175,187 files and 17,374,215 lines (A §1; RP).
L. Sernau and collaborators released a shortened Lean proof on 25 Nov: about 76k lines in its
compact edition and 300k in its readable edition (RP). Alpöge chose "to only present Lean": an
informal write-up "hit 250,000+ pages", which he calls unreadable "slop" (R, pp. 2–3).

**Toy-to-real transport, in his words** (R, p. 1):
- "I had us on the line of combining two quite different ideas present in a toy setting, one of
  which was already new and shocking ... I guided us to the right situation analogous to that toy
  setting, and then Claude began to leave me in awe."
- From the rest of R, the toy is RH over function fields (finite fields). The two ideas are:
  - (i) **Stepanov's method**: an auxiliary polynomial or determinant that vanishes to high
    multiplicity;
  - (ii) a Fourier-analytic, "sign-only" proof of Weil/Deligne, written "qN = M^k + R". It
    counts points on the "path quadric" x₁x₂ + x₂x₃ + ⋯ + x_{k−1}x_k by character sums. The
    left side has a definite sign, and "Gauss sum cancellation [is] replaced by iterated
    Parseval" (R, p. 3, footnote 3).
- R also mentions a third, earlier source: an OpenAI result using a "(2,3,6)-triangle group
  trick", which Alpöge read as "Stepanov without multiplicity". What that result is, is
  UNVERIFIED.

**Multiplicity and how it was mimicked** (R, p. 1):
- "In Stepanov's argument ... one uses a divisor involving multiplicity ... multiplicity is hard
  to find over the integers, corresponding to something like differentiating whole numbers."
- Claude suggested a chain of theta lifts of length √X for a von Mangoldt sum of length X, "in
  view of each mimicking multiplicity".
- Timeline items (R, pp. 3–4): "multiplicity 2 on O(2,n) via the natively-automorphic
  determinant" (item 4, "Stepanov with multiplicity one again; bootstrap!!"), then "Iterated theta
  lifts U(X₀) → ⋯ → U(X_m) ... wins multiplicity m" (item 8).
- A §6 (entry G31) gives the earlier form of this: in Stepanov 1969 (Math. USSR-Izv. 3,
  1103–1114) the competing costs are of orders p/m and m, so m is of order √p. Bost (Publ. IHÉS
  93, 2001) supplies the jet-height costs.

**The mechanism, as RO lays it out** (§0, Steps 5–10). This is the part worth abstracting.
- **Chebyshev's principle.** A positive integer that is divisible by many primes but is not too
  large bounds a sum over those primes from above.
- **Native multiplicity.** Derivatives of CM theta functions are *forced* to be divisible by
  powers of the primes inert in K = Q(√−d), "with rounding once per prime".
- **Size against divisibility.** A Gram determinant of many such vectors is bounded above by
  Hadamard's inequality. It is bounded below through the product formula: "the
  higher-dimensional version of 'a nonzero integer is at least 1'".
- **The main term cancels.** One enormous main term h appears in both bounds and cancels
  without ever being evaluated.
- **Iteration and the square root.** Each lift adds divisibility linear in m while the costs
  are quadratic in m. Taking m ≍ √x gives exponent ½.
- **Seesaw identity.** It turns indefinite-group lifts into finite matrices of CM theta
  derivatives, so the quantities become computable.

RO calls the lower bound (its Theorem C) "the hard part". It is new: twists, Hecke L-values,
Euler systems.

**How Claude was used** (R):
- Technical mastery where Alpöge lacked it: "I personally have little mastery of automorphic
  forms on higher rank groups".
- Breadth: "a rather harebrained tornado through the whole of number theory".
- Specific suggestions, such as the √X chain length.
- Lean-first verification at scale.
- A retrospective timeline that Claude assembled "after a thorough search". Alpöge warns that his
  paraphrases of the Claude-expert parts "might make zero sense".

### 1.2 The recombination finding (A)

- A examined 58 proof operations in the original release.
  - Each uses at least one substantive technique documented before 20 Nov 2026.
  - In 48, an earlier argument performs the whole inference for a comparable purpose.
  - In 7 of the other 10, earlier techniques combine to give the local conclusion.
  - A traced dependencies backward from 5 endpoint theorems and used graph clustering to choose
    passages; 803,528 of the 807,003 upstream declarations have no semantic assignment.
- **The main caveat ("common host").** An end-to-end reconstruction from prior work is
  conditional on one shared weighted prime-power estimate. The logical move is
  ∃i C(x,i) ∧ ∀i A(x,i) ⇒ ∃i (C ∧ A). It needs the arithmetic side to be universal: "two
  arguments may each have a suitable auxiliary object even when no single object works for both"
  (A §6).
- A's recommendation: retrieve earlier arguments *with their hypotheses* and check that the
  hypotheses can hold jointly.
- Example of reuse: Behrend's sphere construction of sets without 3-term progressions, used to
  choose the Iwasawa tower (R, item 19; A §1, §5).

### 1.3 The Jacobian counterexample (July 2026)

- **The map.** F : ℂ³ → ℂ³ has constant Jacobian determinant −2, degree 7, and is not injective
  (JC; E §2; Ga). JC gives the components:
  - F₁ = z(1+xy)³ + y²(1+xy)(4+3xy);
  - F₂ = y + 3x(1+xy)²z + 3xy²(4+3xy);
  - F₃ = 2x − 3x²y − x³z.
  (0, 0, −¼) and (1, −3/2, 13/2) both map to (−¼, 0, 0). I did not recompute this (no algebra
  run here). It is easy to check.
- **How it was found: not public.**
  - E §1: "it was not at all clear how the author had found this example, other than knowing that
    he had used AI, more precisely ... Claude Fable 5".
  - [S]: Akhil Mathew suggested the problem; Alpöge credited Claude Fable 5 with the work.
  - Whether it came from a search, a structured ansatz or symmetry reduction is UNVERIFIED.
- **Post-hoc structure, in three readings:**
  - (a) *Certificate of non-invertibility* (E §2, attributed to S. Maubach). F₃ = x(2 − 3xy −
    x²z) is reducible. A component of an invertible map is irreducible, so F₃ is a "fake
    coordinate".
  - (b) *Simplest-choice ansatz* (E). Start from the simplest reducible f whose gradient is
    unimodular, x + x²y. Magnus's theorem blocks dimension 2, so lift it to x + x²y + x³z and keep
    "making every time the simplest and most likely choice".
  - (c) *Geometry* (Ga §3, after Speyer, 23 July). The map is a "tangent sweep" of a plane curve,
    and the geometric degree counts the tangent lines through a generic point.
- **Follow-ups.** Gallagher's infinite family (20 July); stabilisation to other dimensions and
  degrees (dB); an Isabelle AFP entry `Jacobian_Counterexample` (seen in search results only,
  UNVERIFIED).

## 2. Method patterns

- **P1. Toy first, then the analogous situation.** Find the setting where the statement is a
  theorem with a short engine. Then find the real situation that *is* analogous, rather than
  forcing the toy proof (R, p. 1).
- **P2. Find the single quantity that does the work, then rebuild it natively.** In Stepanov's
  method that quantity is multiplicity. Over ℤ there is no derivative, so the substitute is forced
  p-divisibility from CM at inert primes: a *different* mechanism with the same numerical effect
  (R; RO Step 6).
- **P3. Size against divisibility ("a nonzero integer is at least 1").** Produce an integer that
  is nonzero, divisible by much, and bounded in size, and compare. Promote it to a Gram
  determinant when one integer is too weak (RO Steps 5, 8).
- **P4. Iterate to buy one unit per step, and balance the costs.** Each lift gains a unit of
  multiplicity at quadratic cost, which gives the √-scale (R, item 8; RO Step 10; A G31).
- **P5. Let the main term cancel without evaluating it.** Bound the same unknown h from above and
  below (RO Step 9).
- **P6. A sign-only (positivity) proof.** One side has a definite sign and the other is small, so
  there is no cancellation. Here this is the qN = M^k + R toy (R, footnote 3).
- **P7. Common host / joint hypotheses.** Arrange that one side is universal (∀), so the other
  side's witness can be reused. Audit that the hypotheses can hold jointly (A §6, §8.2).
- **P8. Recombination by retrieval.** Every step reuses a dated technique. The search is for the
  earlier argument together with its hypotheses (A).
- **P9. Certificate-first counterexample.** The witness is explicit, and its failure is
  certified by a cheap invariant (a reducible component). Structure is supplied by the simplest
  ansatz the known obstructions still allow (E; Ga).
- **P10. Lean-first, at scale.** Only the formal object is presented, and checkers judge it (R,
  p. 2). This is already this repo's rule; it is not developed below.

## 3. Translations to lemma ML

Notation as in rounds 16–17:
- P_i are the τ-pairs, M = M_τ, and p = |V(M)|.
- [Q] ∈ H¹(M; 𝔽₂).
- "Card map" means an isomorphism K − x → G − x with K = G^Q.
- FPK is the round-16 fixed-point Kelly lemma. It is paper only and was checked in the main
  session.

### T1 (P1). A toy ladder: level 0 is closed on paper, and the gap sits at levels 1 and 2

- **Level 0, pure switching (labelled).** Assume each pair-deleted signed quotient agrees *up to
  switching*: [Q] restricts to 0 on M − P for every pair P.
  - **Chord lemma** (elementary): if M is not a single cycle, then [Q] = 0.
  - *Proof.* A Q-odd cycle C would have to be Hamiltonian in M. M ≠ C, so M has a chord e of C.
    The chord splits C into C₁ and C₂, each missing an interior vertex of the other arc, and
    Q(C₁) + Q(C₂) ≡ Q(C). So one of C₁, C₂ is Q-odd and misses a vertex. Contradiction.
  - This argument is already in the repo:
    - t5 §FPD (line 315), "shortest Q-odd cycle is chordless";
    - `deep/quotient_descent/notebook.md` l. 264.
- **The same toy through ACKR** (A7 in `algebraic_methods.md`).
  - Encode a signature as the subset Y = {(e, σ(e))} of X̃ = E(M) × {±}. The switching group
    C⁰(M; 𝔽₂) then acts by *permuting* X̃: switching at S swaps (e,+) ↔ (e,−) for e ∈ δS.
  - ACKR Thm 2.1 applies to Y and Y′ = σ + Q. Set f(A) = #{S : A ⊆ (σ+δS)} − #{S : A ⊆ (σ+Q+δS)}.
    - f vanishes when A is a forest, since forest edges are independent under δ.
    - f vanishes when supp A misses a vertex of M, by the level-0 hypothesis.
  - A minimal T with f(T) ≠ 0 needs all 2^{|T|−1} traces of a fixed parity. Coboundary traces on T
    form a coset of codimension equal to the cycle rank of T. So T is a single spanning cycle of
    M, which is the chord lemma again.
  - So the function-field toy is closed, with a Müller-style counting engine.
- **Level 1, pair-level with quotient automorphisms.** For each P,
  r_P[σ+Q] = α_P^* r_P[σ] with α_P ∈ Aut(D̄ − P) decorated. The α_P need not extend and may differ
  from one P to another (coset freedom). This is exactly R1 `quotient_descent`. It closes when one
  D̄[I] is rigid (C1.15).
- **Level 2.** Vertex cards with fibre-breaking card maps. This is ML.
- **Lesson from Alpöge.** He did not push the toy proof up the ladder. He found a *native object*
  that produces the toy's key effect. Here the key effect of level 0 is "card maps respect the
  fibres off one pair". The native candidates are those that need no map:
  - FPK, through parity of τ-invariant sets;
  - the lone partner τv in G − v (the "pinned" lines, R2).
- **First lemma.** The chord lemma as a standalone graph fact. Lean: Mathlib has `Walk.IsCycle`
  (`Combinatorics/SimpleGraph/Paths.lean:82`) and `IsHamiltonian`
  (`Combinatorics/SimpleGraph/Hamiltonian.lean`), but no 𝔽₂ cycle space. Splitting a cycle walk
  at a chord is fiddly: about 300–600 lines. It is a useful leaf for any later reduction.
- **Verdict.** Clarifying, not new. It locates the whole difficulty at level 1→2: automorphic
  twists of pair-deleted quotients and fibre-breaking card maps.

### T2 (P7). Common host: make the cycle side universal; what remains is the apex

- Many conditional closures in rounds 16–17 have the form "∃ a good vertex or orbit (rigid,
  asymmetric quotient, FPD) *and* a Q-odd cycle avoiding it". They fail when the two witnesses
  never coincide, which is A's ∃C ∧ ∃A trap.
- **Universal form.** Let t(Q) be the least number of pairs meeting every Q-odd cycle. If
  t(Q) ≥ 2, then *every* pair P is avoided by some Q-odd cycle. So any ∃-witness for the
  rigidity side suffices, and no coincidence is needed.
- **The only non-universal case is t(Q) = 1, the apex.** After switching, Q ⊆ star(i). This is
  i4 #4 and R2's apex kernel O1. The common-host lens recovers the repo's apex dichotomy, which is
  a consistency check, not news.
- **What is new is A's audit recommendation**, applied to the conditional classes FPD, ONE, FP,
  PM⁺⁺, KF/KF′ and C1.15:
  - For each class, write the hypothesis as a predicate and record whether its witness must
    coincide with a Q-odd-cycle witness.
  - Record whether t(Q) ≥ 2 removes the coincidence.
  - Record whether the predicate can hold jointly with the step's residual hypotheses
    (¬half_pure, ¬mate, ...).
  - Round 16 already notes that these classes "may be empty inside the residual". A
    joint-satisfiability table makes that precise, and it is cheap.
- **First lemma (graph fact).** If t(Q) ≥ 2, then every vertex of M is avoided by some Q-odd
  cycle. Lean: about 50 lines once cycles and Q-parity are defined, since it is the negation of
  the definition of t.
- **Verdict.** Low risk and real hygiene. It turns each open ∃-closure into "close it at the apex
  only".

### T3 (P2, P3). FPK is "Stepanov without multiplicity". Where would more multiplicity come from?

- **The analogy.**
  - Stepanov counts Frobenius-fixed points with an auxiliary function vanishing to order m.
  - FPK counts τ-fixed vertex sets, and its information is one parity bit per isomorphism type.
  - The Siegel-type "Stepanov without multiplicity" corresponds to FPK used alone (R, p. 2). It
    closes ML only under orbit rigidity (FPD, ONE, FP).
- **Multiplicity by more involutions.** For every 2-subgroup H ≤ Aut(G) ∩ Aut(K) and every X with
  |X| < n:
  #{W ∈ Fix(H) : G[W] ≅ X} ≡ #{W ∈ Fix(H) : K[W] ≅ X} (mod 2).
  - Proof: Mathlib `card_modEq_card_fixedPoints`, `GroupTheory/PGroup.lean:314`, plus the
    checked Kelly induced count.
  - It is **thin**. The t5 §6 profile needs an asymmetric base, so Aut(G) ∩ Aut(K) is likely just
    ⟨τ⟩ there.
- **Multiplicity by more 2-adic depth (mod 4 and beyond).** This would need the number of *free*
  τ-orbits mod 2. That number is not a function of the deck; it would need FPK-level type
  information, which is circular. **Hollow** as stated.
- **The one non-hollow reading of P2.** The repo's dead end is that walk and spectral data
  (archimedean) are blind to [Q]. In Alpöge's proof, the decisive information is non-archimedean
  (divisibility by inert primes), and the size is archimedean. The Z/2 twist is a 2-primary
  object: in characteristic 2 the τ-module 𝔽₂^V is *not* semisimple, so the ± splitting that
  makes walk data blind disappears.
  - Candidate native objects: rank_𝔽₂(A + cI), the Arf invariant, and the 2-part of the Smith
    form of A or L.
  - This is R4 `gauss_sum_char2` (triage §3), and Alpöge's toy literally contains Gauss sums of a
    path quadric.
  - Pattern P4 suggests iterating the form: Gauss sums of A ⊗ B_k, the "path quadric over G".
    But over 𝔽₂ the rank of a tensor product factors, so this adds nothing beyond rank and Arf.
  - K13 records that reconstructibility of the 2-rank of coker L is open.
- **First lemma.** The 2-subgroup FPK above (Lean: moderate, about 200 lines).
- **Verdict.** FPK has the right shape: a fixed-point count that needs no maps. No second,
  independent source of 2-divisibility is in sight, and that is what P4 requires.

### T4 (P3, P5). Size against divisibility over the cards: hollow

- **Lower bound.** Lemma T: if [Q] ≠ 0, every card map moves a set meeting the lift of every
  Q-odd cycle.
- **Upper bound.** A card map can move u only within u's colour-refinement class in the card.
- Comparing the two would be a Chebyshev-type inequality, but the upper bound is the Q-blind
  radius (QB; K1, K15–K17). On CFI necklaces the two bounds are compatible.
- A Gram-matrix upgrade over pairs of holes runs into the two-hole agreement, which is
  equivalent to the conclusion, and into coset freedom.
- **Verdict.** Do not spend on it.

### T5 (P6). A sign-only (positivity) proof: hollow

- By Kelly, every deck-determined function of [Q] is supported, in Fourier terms on
  H¹(M; 𝔽₂), on cycles that avoid some pair.
- The deck sees r_P[Q] only up to the action of Aut(D̄ − P), which is level 1 of T1. An average
  over a coset has no sign.
- **Verdict.** Hollow unless level 1 is closed first.

### T6 (P1, used negatively). Failing settings as tests

Stepanov's method needs Frobenius and derivatives. Ask the same of any ML route.

| Setting | Why level 0 or level 1 fails there |
|---|---|
| Tournaments (Stockmeyer) | No involutory automorphism exists, so FPK and the whole τ-ladder are vacuous. The twist sits inside one antipodal pair (round 16 §6). A route that never uses that a graph card knows the missing vertex's degree would also "prove" the tournament case. |
| 3-uniform hypergraphs (Kocay 1987) | The twist lives in a vertex link, and for graphs a link is only a set. A route must use that graph links carry no internal structure. |
| Locally finite infinite trees (Bowler et al. 2017) | No finite count exists, so P3 and P5 (size bounds, a cancelling main term) are unavailable. A finite-counting route is safe here by design. |
| M a single cycle (ring of pairs) | Level 0 fails; this is the prism versus Möbius-ladder shape. Real vertex cards still see the twist through the lone τv (necklace N2 in t5). Any route that works only with pair-level data must special-case it. |

### T7 (P9). Certificate-first counterexample ansatz (neutral prior)

- **The Jacobian lesson.** Fix a cheap certificate of *failure* first (a reducible component). Then
  look for the simplest object that the known theorems (Magnus) still allow, and expect geometry
  to explain it afterwards.
- **Here.** Under H1 the certificate of G^Q ≇ G is linear algebra: a Q-odd cycle, by Prop ISO.
  What a counterexample must supply is the *hypomorphism*: for every x, a card map. The t5 §6
  profile says each must be fibre-breaking and lie in the wrong double coset.
- **Structured ansatz** (paper only; no enumeration, per user memory):
  - Write each card map as φ_x = π_{S_x} ∘ α̃_x, a partial swap after a lift of an automorphism
    α_x of the decorated pair-deleted quotient D̄ − P(x), with α_x^*[σ] = [σ] + [Q] on M − P(x).
  - Then add the half-pair correction at τx.
  - Symmetry reduction, as Stockmeyer used for tournaments: if one group acts transitively on the
    holes of each class *of the cards*, the n conditions collapse to one per class.
- **The tension to resolve first** (and where an attempt most likely dies): t5 §6 needs an
  asymmetric base D̄, while symmetry reduction needs the *deleted* quotients D̄ − P to be
  symmetric in a coherent way. Graphs whose every vertex-deleted subgraph is more symmetric than
  the whole are exactly the "pseudo-similar"-rich setting (Godsil–Kocay, K3).
- **First lemma (paper).** Characterise the decorated quotients D̄ for which every D̄ − P has an
  automorphism α_P with α_P^*[σ] − [σ] equal to the restriction of one fixed non-cut class.
- This is the R5 line `quotient_profile_construction`. It was blocked once by safeguards, and
  round 17 says to retry it at most once.
- **Verdict.** Worth one attempt. Either outcome is informative: an instance, or an obstruction
  that closes level 1.

### T8 (P8). Recombination by retrieval

- Apply A's procedure to our own residual. For each open item (O1–O7, the KF classes, the
  unpinned Kocay chain), list the nearest earlier argument *with its hypotheses*:
  - Kocay's partial automorphisms;
  - Godsil–Kocay pseudo-similarity;
  - Stanley 1984's Peck-poset proof of Lovász (orbit rank of an injective equivariant map);
  - Yang's 2-connected reduction;
  - Bondy 1969 on separable graphs without end vertices.
- Then mark which hypotheses fail jointly in the step.
- `card_maps_beyond_counts.md` and `algebraic_methods.md` already list the arguments. The new part
  is the joint-hypothesis column (as in T2).
- **Verdict.** Cheap and useful as a librarian task. It is not a proof route.

## 4. Ranking

1. **T2** (common host). It makes the cycle side universal for t(Q) ≥ 2, so every existing
   ∃-closure only has to hold at the apex. It comes with a joint-satisfiability audit of the
   conditional classes. Low cost, and it sharpens what O1 must do.
2. **T1** (toy ladder). Level 0 is closed on paper, by the chord lemma or by ACKR on E(M) × {±}.
   The gap is exactly the automorphic twists of pair-deleted quotients (level 1) and the
   fibre-breaking card maps (level 2). The chord lemma is a reusable Lean leaf.
3. **T7** (certificate-first ansatz). This is the Jacobian pattern applied to R5. The specific
   tension between an asymmetric base and symmetric deleted quotients is the first thing to
   settle.

Hollow, recorded so no one spends on them:
- **T4**: the size/divisibility ceiling equals the Q-blind radius.
- **T5**: positivity has no sign once averaged over cosets.
- **Higher-depth FPK in T3**: circular.

T3's 2-subgroup FPK is a cheap, sound Lean lemma, but probably empty in the profile.

## 5. Sources (URLs)

- L. Alpöge, remark (20 Nov 2026): https://alpo.ge/remark.pdf
- M. Rubinstein, index and outline: https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/ ,
  `rh-outline.pdf` v1.5.7
- L. Askianakis, arXiv:2612.00887: https://arxiv.org/abs/2612.00887
- A. van den Essen, arXiv:2609.17795: https://arxiv.org/abs/2609.17795
- S. Gao, arXiv:2608.00222: https://arxiv.org/abs/2608.00222
- M. de Bondt, arXiv:2610.24889: https://arxiv.org/abs/2610.24889
- J. D. Cook, "Locally everywhere does not imply everywhere" (21 Jul 2026):
  https://www.johndcook.com/blog/2026/07/21/jacobian-conjecture/
- DataCamp, "Claude Fable 5 and the Jacobian Conjecture":
  https://www.datacamp.com/blog/claude-fable-5-jacobian-conjecture
- Fast Company 91577272 (not readable, 403):
  https://www.fastcompany.com/91577272/jacobin-conjecture-anthropic-ai-levent-alpoge
- S. A. Stepanov, Math. USSR-Izv. 3 (1969) 1103–1114. Cited via A; not opened.
- Repo inputs:
  - `notes/rounds/16.md`, `notes/rounds/17.md`;
  - `notes/literature/algebraic_methods.md` (A5–A8);
  - `notes/literature/card_maps_beyond_counts.md`;
  - `deep/ideas/triage.md`, `t5.md`, `deep/quotient_descent/notebook.md` in the
    `…__walk_degenerate` sketch directory.
