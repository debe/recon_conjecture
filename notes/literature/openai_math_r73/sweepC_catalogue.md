# Sweep C (round 73): openai/math, the full catalogue and the process

Librarian sweep, 2026-12-27. The source is the read-only clone `/home/db/repositories/math`
(openai/math, HEAD `0364b3e06d`, Dec 25 update; 382 families, 764 manuscripts, Lean library
`lean/OAI` on Lean v4.34.1). **Nothing here is checked. Nothing is claimed for the conjecture
or for any target.**
- Every openai/math item is "openai/math manuscript, UNVERIFIED" (their `review: unchecked`).
- The wall (rounds 66–71) is `OddSplitTarget` (r71), `MirrorTarget` (r70), `TransportTarget`
  (r69) and `RoomTarget66` (r66): G-only or aligned re-attachment statements under integral
  H1. The residual is Kocay-type (`r71/odd/handoff.md` §5).
- Sorting rule (`fields_menu.md` §0): a field counts only for **transport**. Another
  invariant that separates G from K adds nothing.

## 0. Verdict

1. **No family supplies the missing step for any of the four targets.** No manuscript treats
   decks, pseudo-similarity, partial automorphisms, double cosets of stabilisers, switching
   classes or two-graphs. I grepped `CONTENTS.md`, `overview.tex`, every preprint `README.md`
   and the TeX sources. This confirms the 2026-12-12 survey for the Dec 14/19/25 releases
   (families 385–387, all number theory).
2. **Family 133** (parity lifts) is still the nearest item, but only for the Z/2 form of ML,
   not for the odd r71 residual. Its per-projection dichotomy was already mapped in
   `r28/outside.md`: dead for transport (K9/K12), except in the untwisted case, which PM⁺
   closes. Its core compiles in our pin (§4.1).
3. **Family 122** (trace reconstruction) does not transfer (§4.2). The deck is exact, so
   TV/Hellinger bounds say nothing. Its statistic layer is our Kelly layer (checked
   `kelly_hom_count`), which is blind beyond n − 1 vertices.
4. **Family 243** (CPT and witnessed symmetric choice) gives a vocabulary for the wall, not a
   tool (§4.3).
5. **Process (§5):** adopt P1 (comparator as an additional CI judge), P2 (an "outside this
   statement" line in fidelity records) and P6 (module-split Scratch drafts; tested, no trusted change).

## 1. How the scan was done

- All 382 headlines and abstracts read (373 by the `**NNN.` pattern, 379–387 anchored; 045,
  061, 070, 123 and 163 do not exist). Keyword greps over the catalogue and TeX: reconstruct,
  deletion, deck, card, hypomorph, Kelly, Ulam, isomorph, automorph, switching, signed,
  two-graph, Seidel, homomorphism, Weisfeiler, CFI, walk, adjacency, eigenvalue, orbit,
  involution, double coset, partial automorphism, association scheme, Hadamard, Ramsey,
  graphon, Möbius, rigid.
- Lean greps over 4069 files (`≃g`, `induce`, `adjMatrix`, `MulAction.stabilizer`, `Doset`);
  every Lean file cited below was opened.

## 2. Hits, with a mapping onto the wall

Each entry gives: family; manuscript under `preprints/`; claim (UNVERIFIED); mapping.

- **133**, WL complexity: `Parity-lifts-and-bounded-treewidth-witnesses-for-Weisfeiler-Leman-equivalence-September-25-2026/`
  and three companions (identification EXPTIME-complete, n^{Ω(k)} bounds, variable dimension).
  - Lean: `OAI/Combinatorics/ParityLifts/` (117 files).
  - Mapping: §4.1. A separator for the Z/2 form behind `TransportTarget`. Not CFI-type for
    r71, since ρ is odd and H¹(Z₂, Z_m) = 0.
- **122**, trace reconstruction: `quantitative-lower-bounds-for-trace-reconstruction-September-24-2026/`,
  `Uniform-quasipolynomial-time-trace-reconstruction-October-5-2026/`,
  `A-latest-anchor-induction-…-October-5-2026/`.
  - Mapping: §4.2. Irrelevant to all four targets.
- **243**, CPT ≠ P, WSC > CPT: `Choiceless-polynomial-time-with-counting-does-not-capture-polynomial-time-September-23-2026/`
  and `Witnessed-symmetric-choice-is-strictly-stronger-…-September-24-2026/`.
  - Mapping: §4.3. F₃-CFI gadgets need colour classes of size ≥ 3. H1 makes the
    colour-refinement classes the τ-orbits, of size ≤ 2 (W2), so they cannot occur in our leaf.
- **161** Sidorenko counterexample (`A-counterexample-to-Sidorenkos-conjecture-September-23-2026/`):
  the expansion of t(H, A + D) is what r71 `trace_formula`/`ret_unique` already does for D at u.
  Irrelevant.
- **177** F₂ coboundary expanders (`Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/`;
  Lean `OAI/Combinatorics/Coboundary/`): expansion constrains non-cocycles, and [Q] is a cocycle
  class ("Q is not a cut iff some cycle is odd" is checked `cut_iff_cycles_even`). Analogy only.
- **179** circulant Hadamard (`The-circulant-Hadamard-conjecture-September-23-2026/`): the r66 W7
  blocks with (B^Q)² = 4I are symmetric weighing matrices, already classified by McKee–Smyth.
  Irrelevant.
- **131** switch chain (`Polynomial-Mixing-of-the-Switch-Chain-…-September-25-2026/`): an edge
  swap, not Seidel switching. False friend.
- **197** Kaplansky char 2 (`A-Counterexample-to-Kaplanskys-Direct-Finiteness-…-Two-September-23-2026/`):
  a central Z/2 sign-lift x_i y_j = z x_k y_l. It constructs a twist; it does not detect one.
  Analogy only.
- **009, 031** Bogomolov–Pop and Uchida (`The-Bogomolov-Pop-reconstruction-theorem-September-23-2026/`):
  "maps of invariants come from maps of objects", the flavour of `TransportTarget`. The mechanism
  (valuations, then projective geometry) has no finite-graph analogue. Irrelevant.
- **168** KL invariance, **205/210** Saxl/Foulkes (plethysm; no link to the permutation-module
  methods in `groups_and_harmonic.md`, UNVERIFIED), **186** sharp thresholds: irrelevant.
- **False friends:** 229 (Potts broadcast "reconstruction" on trees), 238 (Thorp shuffle
  "deck"), 241 (Turing-degree rigidity, an infinite poset).
- **Other graph families, irrelevant** (no deck, no card maps): 089, 113, 120, 126, 157, 165,
  170–174, 178 (spectral, hence blind), 180, 181, 184, 189, 190; 211, 213, 214, 219, 231
  (random or infinite graphs).
- **Irrelevant en bloc** (headline and abstract read):
  001–069 arithmetic/algebraic geometry; 071–101 analysis and convexity; 102–142 complexity
  and algorithms (no graph isomorphism) outside the hits; 143–160 dynamics and combinatorics;
  193–209 algebra; 212–239 probability and physics; 240–259 logic and groups; 260–303 physics
  and operator algebras; 304–378 topology, geometry, PDE; 379–387 tensors, LP, 4-spheres,
  transcendence, Diophantine, ERH, Beal, BSD (382 already assessed 2026-12-13).

## 3. Lean API pointers (read only; Lean v4.34.1; never import, port only after a fresh compile)

| File (under `lean/OAI/`) | Declarations | Use for us |
|---|---|---|
| `Combinatorics/ParityLifts/LiftCounts.lean` | `homSolutionsEquiv`, `homogeneousTranslate`, `homCount_lift_le`, `homCount_lift_strict_iff`, `binary_alternative` | Z/2 per-projection dichotomy; core compiles locally in our pin (§4.1) |
| `Combinatorics/GraphThreshold/CopyOrbits.lean` | `copyOrbit`, `copy_incidence_identity` | Kelly-style double count under a group action; we have checked Kelly counts |
| `Combinatorics/TriangleRemoval/Spectral/ClosedWalkFamily.lean` | `trace_adjMatrix_eq_closedWords` | tr A^r = number of closed words; we have checked `closed_tie` |
| `Combinatorics/Coboundary/Expansion.lean` | `delta_linkLift`, `delta_insert` | F₂ cochains on `Finset V → k`; we have our own cut API |
| `Combinatorics/ParityLifts/GraphIso.lean` | `iso_WLEquivalent` | WL is iso-invariant; not needed |

## 4. Deep reads (method sections) and first obligations

### 4.1 Family 133, parity lifts (openai/math manuscript, UNVERIFIED)
- **Statement** (`build/sections/01-introduction.tex:76`):
  - Setting: k ≥ 4. A finite choice system C has k + 1 domains (joint convention) or k
    domains (separate convention).
  - Construction: uncoloured graphs X₀, X⋆ of size O_k(|C|).
  - Claim: X₀ and X⋆ are k-WL equivalent iff C has no successful choice. A choice is
    detected at round 2 (joint) or round 1 (separate).
- **Proof idea** (Lemma "lift-duality", `03-parity-lifts.tex:82`):
  - For a fixed projection φ : F → G, the lifts are the solutions of Mz = b, with M
    independent of b. For X₀ they form the kernel; for X⋆ a translate or the empty set. Hence
    hom(F, X₀) ≥ hom(F, X⋆), with no cancellation across projections.
  - Strictness holds iff a dual F₂ certificate (s, r) exists, and then every type mass is 1,
    so a separating F surjects onto every template type.
  - The new step relative to Roberson and Neuen–Seppelt: orient each tree-decomposition edge
    toward an odd side; a sink bag then contains every main type.
- **Mapping.**
  - It applies to `TransportTarget` (ML with the twist given by e), not to `OddSplitTarget`.
  - `r28/outside.md` already did the port. For G = lift(σ) and K = lift(σ + Q) the
    per-projection Δ = 2^c(χ_σ − χ_{σ+Q}) has indefinite sign, so the route is dead (K9/K12)
    unless G is untwisted (closed by PM⁺).
  - "F covers every type" gives |V(F)| ≥ #types, which is weaker than W2.4 (≥ n).
- **Typed first obligation (compiled; NOT recommended for funding).**
  - `Recon.Scratch.SweepC.affine_card_dichotomy` in `lean/Recon/Scratch/sweepC_r73/affine_probe.lean`
    (Mathlib only; exit 0, no warnings):
    `(L : E →ₗ[ZMod 2] H) (c : H) : card {z // L z = c} = 0 ∨ card {z // L z = c} = card {z // L z = 0}`.
  - It is the porting kernel of `homCount_lift_le`. Its only consumer is the r28 identity,
    whose downstream use is dead.
- **Estimate.**
  - The dichotomy: trivial (done).
  - The lift-count identity for our `twist G τ σ`: medium, 300–600 lines.
  - Bag orientation: hard; tree decompositions are not in Mathlib.

### 4.2 Family 122, trace reconstruction (openai/math manuscripts, UNVERIFIED)
- **Statements.**
  - (LB, `introduction.tex:7`): for every fixed deletion probability q ∈ (0, 1), exact
    worst-case reconstruction of binary words needs n^{Ω(log log n)} traces. Their Lean
    challenge is `ComparatorChallenges/TraceReconstruction.lean`.
  - (UB): quasipolynomial samples and time for a known rational retention probability.
- **Proof ideas.**
  - LB, hidden displacement: exact common mass between the trace laws of k and k + 1 copies
    hides fair orientation bits. Complementary Prouhet–Thue–Morse signed patterns, whose
    generating polynomial vanishes to high order at 1, are smoothed by a binomial offset. A
    forced binary subtree amplifies this across scales.
  - UB: nonlocal low-order statistics, moved from traces to input coordinates by a
    generating-function identity (the DOS/NP line); multiscale propagation; a PSD
    moment-completion test of a wrong prefix.
- **Transfer to the vertex deck: no.**
  1. *Exact.* The deck is the exact law of one uniform 1-vertex deletion. TV, Hellinger and
     sample counts collapse to equality of laws, so the LB machinery is empty here.
  2. *The statistics are the Kelly layer.* The generating-function identity inverts deletion
     on subword counts, and Kelly's lemma does this exactly for graphs, for patterns with fewer
     than n vertices (checked `kelly_hom_count`). The graph itself sits at order n, where
     hypomorphy says nothing (W2.4). The open part is transport.
  3. *Order is essential.* The complex-analytic step (Σ x_i z^i, Thue–Morse vanishing at 1)
     uses positions. Graphs have only S_n-orbits and no one-variable polynomial.
  4. *The word analogue is the k-deck problem,* which lives at small k, while our deck is at
     k = n − 1. Known bounds, from arXiv:2201.12671 §1 (primaries UNVERIFIED):
     - Scott: k = O(√(n log n)) suffices;
     - Dudík–Schulman: k ≥ exp(Ω(√log n)) is needed;
     - Foster–Krasikov: k ≤ (2√ln 2 + ε)√n suffices.
  5. *PSD completion is another separator.* SOS levels track WL (Atserias–Maneva;
     UNVERIFIED here), and under H1 2-WL already separates G from K.
- **Typed first obligation:** none, because what it suggests is already checked. Red-team use
  only: Thue–Morse cancellation builds equal-low-order pairs, and small-n hunts are pointless.

### 4.3 Family 243, CPT and witnessed symmetric choice (openai/math manuscripts, UNVERIFIED)
- **Statements.**
  - (a) F₃ linear consistency in a vocabulary of eight binary relations is a polynomial-time,
    isomorphism-invariant query that CPT with counting cannot express (Blass–Gurevich–Shelah).
  - (b) One witnessed-symmetric-choice occurrence strictly increases expressive power.
- **Proof idea for (b).**
  - Upper side: order a grid, fix a spanning tree, and choose edge states outside it. Two
    candidates are linked by a local translation composed with a circulation around the new
    edge and its tree path. Keep only composites that are automorphisms fixing the history.
  - Lower side: K-supports for a central subgroup K ≤ Aut ("a small orbit forces a short
    support"), transferred to hereditarily finite objects.
- **Mapping.**
  - The deck is "choiceless": it carries only isomorphism-invariant data.
  - `OddSplitTarget` asks for a witnessed choice: ρ ∈ S_B·S_A, with the certificate
    β ∈ Aut(X) in `Split`.
  - The tree-plus-circulation gauge is our `cut_iff_cycles_even` pattern.
  - So this is a restatement of the transport wall in logic. The support theorem bounds what
    invariant computation can see; we need a positive construction of β.
- **Typed first obligation:** none fundable ("card-map choice at u is irrelevant up to
  Aut(G − u)" is the trivial half of the compiled `h1_cardmap_iff`).

## 5. Process and tool sweep

**How their pipeline works.** Sources: `README.md`, `history.md`, `lean/README.md`,
`formalization.yaml`, `lean/docs/*.md`, `ComparatorChallenges/*`, `OAI/Internal`, `OAI/Tactic`,
and the 10 reasoning-trace PDFs.
- *Production.* About 4000 problems posed at about 3 h of compute each, filtered for
  significance into 382 families; later reports build on earlier ones. About 42% of top-line
  results are formalized; the Lean is agent-written and not human-reviewed.
- *Judge.*
  - The trusted part is `ComparatorChallenges/<X>.lean` (definitions plus `sorry`ed
    statements) and a JSON config.
  - The config fields: `challenge_module`, `solution_module`, `theorem_names`;
    `definition_names` (non-empty in 1 of 473); `permitted_axioms` (the standard three in all
    473); `enable_nanoda` (2 of 473).
  - `leanprover/comparator` (with `lean4export` and the `landrun` sandbox) checks that the
    exported solution constants have exactly the challenge's statements and only the allowed
    axioms. nanoda is an optional second kernel.
- *Fidelity.* Each `lean/docs/NNN.md` has an English "Scope" that names what is **outside**
  the formal statement. For example, 161.md: "The separate forcing-conjecture consequence in
  the paper is outside this statement".
- *Large developments.* Hundreds of small files plus a `Main.lean` (ParityLifts: 117);
  `autoImplicit false`; `patches/` port dependencies to their pin; generated certificate parts
  up to 5.6 MB; `decide +kernel` in 5914 files, `native_decide` in none.
- *Meta tooling* (forbidden in our gate): `OAI/Internal/RootAlias.lean` (`initialize` plus an
  attribute), `ProofLocalInstance.lean` (an `elab` tactic), and `OAI/Tactic/MonoidalDiagram/`
  (certificate rewriting).
- *Prompts and traces.*
  - Prompts are exact specifications: `TARGET AND DEFINITIONS`, `ASSERTION TO ESTABLISH`, what
    counts as a positive or negative resolution, `RESEARCH DIRECTION`, "a useful first
    milestone", and explicit traps. Examples of traps: "any proof restricted to sofic … groups
    must identify its restriction"; "verify the argument recovers the elementary finite-group
    case"; "unproved word equalities are not a certificate".
  - Runs are very long (the π trace has 37+ phases), with repeated audits, stress-tests and
    circularity checks.
  - Withdrawals and fixes are versioned in `history.md` (Oct 7: three papers withdrawn).

**Practices we could adopt** (anything trusted needs the human `trusted-change` label):

| # | Practice | Cost | Benefit | Advice |
|---|---|---|---|---|
| P1 | Comparator (+ lean4export, landrun; nanoda optional) as an **additional** CI judge: challenge = `Statements/S_<id>.lean`, solution = `L_<id>` | Trusted change to audit/CI; installs pinned to v4.36 (none installed here; v4.36 support UNVERIFIED); CI minutes | Independent replay of the exported environment. Later it might allow **relaxing lexical bans** that hurt builders (`structure`, `attribute`, `instance`, `notation`, double quotes), since identity is checked on exported terms | Yes, additive first; decide on relaxations after a trial |
| P2 | "Outside this statement" line in fidelity records and in round reports for compiled targets (e.g. "`OddSplitTarget` ⇔ `OddTwistTarget`; does not cover (PE)") | Reviewer template | Catches English overreach | Yes, cheap |
| P3 | Prompt skeleton for `think`/`deepthink`: target and definitions; what counts (a compiled artifact); first milestone; **trap list** (tournaments, hypergraphs, infinite graphs, the n = 2 anchor, "where does symmetry of A enter"); refutation certificate format | Edit setup prompts | Fewer paper drifts; makes the r71 §5 sanity check mandatory | Yes, cheap |
| P4 | Mandatory stress-test/circularity pass before a handoff types a residual | One handoff section | Mirrors their audits | Fold into P3 |
| P5 | `formalization.yaml` (schema v0.4) exported from the ledger | Small script | External legibility only | Low |
| P6 | **Module-split Scratch drafts.** r71 is 4437 lines, of which 3624 are r70 verbatim, re-elaborated every compile. Instead: `lake env lean -o <priv>/Recon/Scratch/…/Base.olean Base.lean`; symlink `.lake/build/lib/lean/Recon/{Basic.olean,Checked,Statements}` into `<priv>/Recon/`; run `LEAN_PATH=<priv>:$LEAN_PATH lean Next.lean` (private root first) | None trusted (no Lake change); one build script per line | **Tested:** `sweepC_r73/import_probe.lean` imports `affine_probe` through a private olean (2.8 s, exit 0), alongside `Recon.Basic` and `Recon.Checked.L_kelly_hom_count` | Yes. Gate submissions stay single-file |
| P7 | `decide +kernel` certificate parts | — | Our rules exclude small-n enumeration as research | No |
| P8 | Their meta tooling | — | Forbidden by our gate | No |

**Do not copy** their selection effect (4000 problems posed, significant ones kept) or their
claims (unreviewed, some withdrawn): every openai/math claim is UNVERIFIED.

## 6. Sources opened this session
- openai/math (HEAD `0364b3e06d`): `CONTENTS.md`, `history.md`, `README.md`;
  `lean/{README.md, formalization.yaml, lakefile.lean, docs/{122,133,161,177,243,379}.md}`;
  `ComparatorChallenges/{README.md, TraceReconstruction.*, ParityLifts.*}`, `OAI/Internal/*`;
  TeX of the 122, 133 and 243 papers; all 10 `reasoning_traces/*.pdf` (read: Kaplansky,
  BasicSDP, π, free group factors).
- Golm–Nahvi–Gabrys–Milenkovic, *The gapped k-deck problem*, arXiv:2201.12671 §1 [secondary]:
  https://arxiv.org/abs/2201.12671 (k-deck bounds; primary sources UNVERIFIED).
- Repo: `notes/rounds/66–71.md`, `fields_menu.md` §0/§12, `r28/outside.md`, r69–r71 handoffs.
