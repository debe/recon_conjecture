# r79 cross-field: the reasoning traces of openai/math

> Correction (main session): section 2 is wrong where it says the fleet never looked for a marked
> inductive statement. Round 14 (`t1.md` §3.3, Theorem A) has it; see `review_traces.md`. `ColRC 3`
> is compiled, and `ColRC` at all orders is equivalent to the conjecture (`../r80/colrc_of_rc.lean.txt`).

Nothing here is a result. No step is checked. One Lean scratch file compiles locally
(`lean/Recon/Scratch/r79_traces/ColRC.lean`, exit 0, no gap markers, standard axioms); two
kill-test scripts ran (one evaluator each). **Verdict: one idea survives the five filters as a
change of the inductive statement (section 4). It is a frame, not a proof route: it contains no
graph-specific step.** A gauged variant is typed and untested beyond a script (section 5).

Tags: [tr] = stated in a trace under `/home/db/repositories/math/reasoning_traces/` (model-written
summaries of model reasoning; unreviewed; several end in claims of open problems; UNVERIFIED).
[derived] = my paper argument. [lean] = compiles locally. [script] = one script, one evaluator.

## 1. What was read

All ten traces, as text (`mezard-parisi-formula.tex`; the other nine by `pdftotext`). Read in
full: Mézard–Parisi, Heisenberg ferromagnet, two-point Chowla, free group factors, BasicSDP/UGC,
Vlasov–Maxwell. Kaplansky direct finiteness: sections 1–12 and 23 in full (13–22 are audits).
Arithmetic progressions, Mahler, irrationality exponent of π: section 1, every verbatim excerpt
with context, and the sections named below; the rest skimmed by heading.

## 2. Turning points (one line each) [tr]

| Trace | Wall | Move that changed the problem | Tried before |
|---|---|---|---|
| Mézard–Parisi | recovering a prescribed tree shape divides by products of small gaps | **mark** the hierarchy and shift every branching depth by one level, so each new split pays its own small factor; induct with "replace a descendant group by its conditional mean" | pinning, exact purity (too strong, given up), coarse partitions |
| Heisenberg | an averaged connectivity identity is self-consistent for any phase fraction; signed minors do not control a positive event | generating polynomial over permutations; deleting a vertex = extracting one coefficient, which preserves stability; then a **downward induction over all pin sets** (statement quantified over old pins E and tests T) | free-energy comparison, planted paths, single long path |
| Two-point Chowla | bounding a factor pointwise before the signed integration destroys the cancellation | keep the signed factors to the end; "if the total mixed difference is nonzero, some intersection of witnesses in the SAME hybrid covers all labels" (simultaneous witnesses from one nonvanishing sum) | counterexample hunt, entropy decrement (selects an unspecified scale), single prime band |
| Free group factors | every invariant agrees or is not known to be invariant ("rigidity leaves an uncontrolled conjugating unitary") | stop separating; build the isomorphism by absorbing one generator through small perturbations; recover a "missing root" by breaking symmetry (a biased law fixes the global shift) | ~40 invariants, each ending at the same uncontrolled change of generators |
| BasicSDP / UGC | local consistency does not give one global labelling | weaken the target to a constant gap and amplify; replace approximate consistency checks by **exact identification** of tables; "existence of one good fibre is not enough, need abundance" (randomise the union) | noise tests, tensoring, coordinatewise rounding (errors unsynchronised) |
| Vlasov–Maxwell | absolute force estimates lose a factor | integrate by parts **before** taking absolute values; count events instead of asking a uniform modulus | residence-time bounds, uniform directional stability |
| Kaplansky | ten obstruction routes (positivity, entropy, dimension) each lose information "to infinity" | **change sides**: build a counterexample from local cancellation on every line with a nonzero global sum created by deleted points ("holes"), embedded with high girth | sign lifting, coset constructions, spectral amplification |
| Arithmetic progressions | each density increment powers the old complexity | align all frequencies at once; **two budgets**: old precision may be used inside the proof of existence but must not appear in the output; increments relative to the structured set | sequential alignment, sparse counting, majorants ("upper moments cannot rule out holes") |
| Mahler | section induction, flags, entropy, tensorisation give no sharp constant | a double count over **all** bases with random phases: Σ_I P_I ≥ 1 and Σ_I P_I ≤ n!·|K||K°|/4ⁿ; "no deterministic explanation: for some phases two bases are feasible" | every inductive reduction "returns the original cone problem" |
| π exponent | height barrier | none; 19 sections end in "equivalent to approximant existence already". The useful habit: test each argument on the sibling where it must fail ("this would work for any transcendental, contradiction with Liouville") | — |

Common shape of the four traces that got past their wall (Mézard–Parisi, Heisenberg, AP, Chowla):
the statement was **enlarged by marks or pins until an induction had something to pay with**, and
the quantity was carried signed and simultaneously for all indices, not chosen once.

## 3. What this says about rounds 60–78

1. **We never induct.** Every leaf is a class statement at fixed n; minimality in n is unused.
   Round 37 recorded why the plain induction cannot run: "G and H share every card, so a
   smaller-depth hypothesis never meets a second graph". That is a statement about the *plain*
   conjecture. For a marked (coloured) statement the hypothesis at order n − 1 does meet a second
   graph (section 4). Not looking for the marked statement is the habit the traces contradict most
   directly.
2. **We look for a row; a column is enough.** Put M[w][z] = "the card map f_w sends z to σz".
   `CardOrbitwiseOn` (r41), `TwoCardDet` / PC+ (r74–77) and `iso_iff_comp_one` (r77) all ask for
   one card (or one pair of cards) whose map is right at every vertex: a full row. With a coloured
   inductive hypothesis one full column (one vertex named by every card map) closes
   (`pointStep`, compiled). Rounds 72 and 77 list two blockers, "a still vertex" and "recognition
   of N(z)"; under the frame the second is paid by the hypothesis.
3. **We choose once.** One hypomorph, one σ, one τ, one pair (r77: "a proof must choose its
   pair"; PC+ fails at single pairs of DT(9,3), DTS(148,3)). Mahler, Chowla and AP win with a
   sum over all choices. No averaged residual (Σ over pairs ≥ 1) has ever been typed. I could not
   name the quantity to average, so this is a critique, not an idea.
4. **Splitting is not changing the problem.** r42 and r59 already showed the negated clauses are
   free and several splits empty. The π trace is the same loop: 19 reparametrisations of one
   barrier. In the traces that moved, the statement changed; the case tree did not grow.
5. **H1 / noH1.** The split is not the obstacle. What is wrong is that both leaves carry no
   inductive hypothesis. In the frame of section 4, H1 would be a resource: a τ-orbit {x, τx} is a
   natural unordered named pair (section 5), not a case.
6. **Neutral prior, structurally.** Kaplansky's trace changed sides after ten failed
   obstructions and asked what a counterexample is made of (local cancellation, holes, girth). We
   have conjunct witnesses (CE12) but no abstract description of a consistent exotic card-map
   system. Not proposed here: I have no construction, and the user's rule excludes small-n hunts.

## 4. Idea T: the coloured statement as the inductive statement

### 4.1 Statement [lean, definitions]
Colours are names in ℕ. `ColHypo G c H d`: one bijection σ with d(σx) = c x and, for every x, a
card isomorphism G − x → H − σx preserving colours. `ColIso`: a colour-preserving isomorphism.
```lean
def ColRC (n : ℕ) : Prop :=
  ∀ (G H : SimpleGraph (Fin n)) (c d : Fin n → ℕ), ColHypo G c H d → ColIso G c H d
def PointStep (n : ℕ) : Prop :=          -- some colour class is a singleton
  ColRC n → ∀ (G H : SimpleGraph (Fin (n + 1))) (c d : Fin (n + 1) → ℕ),
    ColHypo G c H d → (∃ z, ∀ y, c y = c z → y = z) → ColIso G c H d
def CoreStep (n : ℕ) : Prop :=           -- no singleton class; hypothesis at all smaller orders
  (∀ m, 3 ≤ m → m < n → ColRC m) → ∀ (G H : SimpleGraph (Fin n)) (c d : Fin n → ℕ),
    ColHypo G c H d → (∀ z, ∃ y, y ≠ z ∧ c y = c z) → ColIso G c H d
```

### 4.2 What compiles [lean] (theorems, not candidate Props)
- `rc_of_colRC : (∀ n, 3 ≤ n → ColRC n) → ReconstructionConjecture` (constant colouring).
- `pointStep : ∀ n, 2 ≤ n → PointStep n`. Proof: every coloured card map sends the named vertex z
  to σz; a degree count at z over two further vertices gives z ~ x ⇔ σz ~ σx
  (`adj_named_iff`); the cards at z and σz, coloured by (old colour, adjacent to z), are
  coloured-hypomorphic at order n (`colHypo_del`); the hypothesis gives a coloured isomorphism,
  which extends over z (`colIso_of_del`). Type-generic core `point_step_type`, transport
  `colRCType_of_colRC`, `colHypo_congr`.
- `rc_of_base_core : ColRC 3 → (∀ n, 4 ≤ n → CoreStep n) → ReconstructionConjecture`
  (strong induction; the named-vertex step is discharged).
- `not_colRC_two : ¬ ColRC 2` (the `Basic.lean` anchor).
`ColRC 3` and `CoreStep` are open. `CoreStep` is not a restatement of `ColRC`: it carries the
coloured statement at every smaller order as a hypothesis.

### 4.3 How the inductive step goes, and where it stops [derived]
Order the instances by n, and at fixed n by the number of colour classes (fewest first, so the
plain case comes first and already has all coloured statements below n).
- **Named vertex.** If all card maps can be chosen to send z to σz, colour z alone: the pair is
  coloured-hypomorphic with a singleton class and `pointStep` closes it. The hypothesis is used on
  (G − z; N(z)) and (K − σz; N(σz)), which are *not* isomorphic a priori. This is the second
  graph that plain induction never meets.
- **Recognisable refinement.** If a partition of V is respected by every card map (example: the
  two sides of a degree gap, deg ≥ t versus deg ≤ t − 2), the pair is coloured-hypomorphic for
  the finer colouring at the same n. Useful only with the order "more classes first"; the two
  orders cannot be combined at one n. Not typed.
- **Stop 1: the core.** No vertex is named. In the frame "z is named" is equivalent to: for every
  graph H on n − 1 vertices the rooted counts s((H, r), (G, z)) agree with those of (K, σz) root
  orbit by root orbit. Plain hypomorphism gives only their sum over the root orbits of H (copies
  of H through z). Separating the root orbits is the wall "information at the deleted vertex"
  (O1) in one sentence; the frame does not reduce it.
- **Stop 2: exchangeable vertices.** A repeated pair (G − x ≅ G − y) is named only as a set. The
  round-38 statement MDS has unordered marks {A, C}, so it is *not* an instance of `ColRC (n−2)`.
  Section 5 types the variant that would absorb it.
- **Stop 3: the library is plain.** A minimal `ColRC` counterexample need not be monochromatic.
  With the order "plain first", stage P(n) is plain reconstruction at n given `ColRC` below n
  (the present leaves, now with a hypothesis), and stage C(n) is new: one graph G with two
  colourings c, c′ and equal coloured decks must have an automorphism carrying c to c′. For one
  marked vertex C(n) follows from `pointStep` ("rooted-hypomorphic vertices are similar"); in
  general it is open and is pseudo-similarity territory (r45–47).
- **Truth.** `ColRC` implies the conjecture. The converse is claimed in the literature for
  coloured graphs (Weinstein, Pacific J. Math. 57 (1975) 33–, msp.org/pjm/1975/57-1/p33.xhtml;
  UNVERIFIED, search excerpt only, the equivalence sentence was cut off). The
  padding argument I can write needs the conclusion to match the cards at pad vertices, so I do
  not rely on it. If `ColRC` were strictly stronger and false, the frame would be useless; hence
  the kill test.

### 4.4 The five filters
1. **Graph-specific.** No step of the frame breaks for tournaments or 3-uniform hypergraphs:
   `pointStep` is signature-generic (its degree count is a score count). It is consistent with
   Stockmeyer and Kocay only because the hypothesis `ColRC m` is false there at small orders
   (monochrome counterexamples). So the frame fails this filter *as a proof route*: the
   graph-specific step has to be supplied inside `CoreStep`. Infinite graphs: no induction on n.
   n = 2: `not_colRC_two`; `adj_named_iff` needs two vertices besides z, so the step starts at
   order 3 → 4.
2. **Transport.** It produces agreement of all card maps at one vertex, and converts that into
   G ≅ K. It does not produce the agreement.
3. **Not a restatement.** The new obligation ("some z is named by every card map") speaks about
   one vertex, and its sufficiency is paid by the hypothesis at order n − 1. Honest limit: given
   that hypothesis it is equivalent to G ≅ K, as any necessary and sufficient condition is.
4. **Typed.** Section 4.1; consumers `rc_of_base_core`, `pointStep` compiled.
5. **Kill test** [script]: exhaustive over all vertex-coloured graphs, all colourings, orbits
   under the colour-preserving group, decks as multisets of coloured cards. `ColRC n` has no
   violation for 3 ≤ n ≤ 7 (18, 163, 2448, 79 980, 5 010 688 coloured classes); the test finds
   the two expected violations at n = 2. This checks the encoding, not the conjecture.

### 4.5 What it would feed
A second reduction of the root with children `ColRC 3`, `CoreStep` monochrome, `CoreStep` with ≥ 2
colours (kernel implication = `rc_of_base_core` after a two-line split). The present leaves sit
under the monochrome child and gain the hypothesis. First consumer inside a leaf: none found.
Cheapest tracer: a vertex whose degree is at distance ≥ 2 from every other degree is named in
every card; r72 `degSep_level_half_pure` says no leaf vertex is degree-separated (its definition
was not compared with mine), so the tracer is probably void on the leaf. The frame pays off only when some argument names a vertex by non-degree data.

## 5. Gauged variant (candidate, typed, not an idea yet)

```lean
def GColHypo (s : ℕ → ℕ) G c H d : Prop := ∃ σ : V ≃ W, ∀ x, ∃ e : card G x ≃g card H (σ x),
  (∀ y, d (e y).1 = c y.1) ∨ (∀ y, d (e y).1 = s (c y.1))
def GColRC (s : ℕ → ℕ) (n : ℕ) : Prop := ∀ G H c d, GColHypo s G c H d → GColIso s G c H d
```
Each card may apply the colour involution s. With colours 0–3 = (in A, in C) and s swapping 1
and 2 this is the unordered-marks shape of MDS and of a repeated pair. [derived, not typed] If a
pair {x, y} is sent to {σx, σy} as a set by every other card map, then (G − x − y; N(x), N(y)) and
its K-counterpart are gauged-hypomorphic at order n − 2 and `GColRC` there gives G ≅ K. For an H1
involution the pair is a τ-orbit, and the target becomes a column statement: **one τ-orbit that
every card map preserves**, against `CardOrbitwiseOn`, which asks one card map to preserve every
orbit. Under the hypothesis both are equivalent to G ≅ K; they are different things to prove.
- [script] `GColRC` (4 colours, swap 1 ↔ 2, no condition on the deleted vertex): no violation for
  3 ≤ n ≤ 6 (125 120 classes at n = 6).
- I cannot derive `GColRC` from the conjecture; it may be strictly stronger. No pair step is
  compiled. Next obligation: the pair analogue of `pointStep`, with `GColRC (n − 2)` as hypothesis.

## 6. Moves from the traces that did not survive

- **Simultaneous witnesses from a mixed difference** (Chowla). With g_z(φ) = "φ is a card
  isomorphism at z", Σ_φ (1 − g_z)(1 − g_w) = n! − a_z − a_w + |Iso(G, K)|. Restatement; the same
  identity as `algebra.md` M4 and 3.2. Filter 3.
- **Coefficient extraction preserving stability** (Heisenberg). Vertex deletion is x_z = 0 on the
  multivariate independence polynomial; stability gives inequalities for one graph, no map.
  Filter 2.
- **Double count over all charts with random phases** (Mahler). No candidate for P_I. Untyped.
- **Bias to fix a global shift** (free group factors). Generic weights make every statement
  trivial because weighted hypomorphism is not given. Filter 3 in reverse: the hypothesis is lost.
- **Build the isomorphism by a flow** (free group factors). The discrete analogue is the ladder
  from the discrete colouring (trivial) to the constant one; each merge of two classes with no
  recognisable refinement is the core. Absorbed into section 4.3.
- **Change sides** (Kaplansky). See section 3, item 6.

## 7. Reproduce

- Lean: `cd lean && lake env lean Recon/Scratch/r79_traces/ColRC.lean` (exit 0; prints axioms
  of `rc_of_steps`, `not_colRC_two`, `colHypo_del`, `colIso_of_del`, `point_step_type`,
  `pointStep`, `rc_of_base_core`: `propext`, `Classical.choice`, `Quot.sound`). Imports
  `Mathlib`, `Recon.Basic` only.
- Scripts (session scratchpad, not in the repo; numpy only):
  `/tmp/claude-1000/s/425738153279/scratchpad/kt/colrc.py 7` (20 s through `borg schedule`),
  `/tmp/claude-1000/s/425738153279/scratchpad/kt/gauged.py 6` (2 s). Method: vertices sorted by
  colour; orbit representatives of the Young subgroup on edge bitmasks by min-propagation; card
  key = (colour vector of the card, orbit representative); decks sorted and compared.
- Next fully quantified missing lemma (builder-ready, small): `ColRC 3`.
  Next real obligation: `∀ n, 4 ≤ n → CoreStep n`; no route.
