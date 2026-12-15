# Red-team review of the round 30 descent drafts

Inputs: `../r30_descent/handoff.md` and the Scratch sources `r30_descent{,_barrier,_leaf,_exterior,_latin}.lean`.
The archive copies in `../r30_descent/*.lean.txt` match the sources (SHA-256 checked again). The
`WitnessCorrectionBarrier` definition is byte-identical to `../r30_forcing/barrier.type.lean.txt`, and so
are `OffStar`, `lift`, `fill` and `altFill`. The parent already reproduced the compilation, so this review
checks what the drafts mean.

Nothing here is checked. These are compiled Scratch drafts and a sketch-level review. No gate, ledger or
lease action was taken.

## Probe (compiled)

`lean/Recon/Scratch/<STEP>/r30_descent_review.lean` (SHA-256 `986fcfef…81dc`) gives exit 0. In
`r30_descent_review_axioms.lean`, all six `#print axioms` lines list only `propext`, `Classical.choice`
and `Quot.sound`. The definitions `targetRel`, `Dfin`, `MinPair`, `Coherent` and `Extends` are copied
verbatim from `r30_descent_exterior.lean`, and `NearIso`/`ofNearIso` from `r30_descent.lean`.

- **P1 `latin_hyps`.** In any Latin family, every pair `x ≠ y` has `Dfin e x y = univ` together with
  `MinPair`, `Coherent` and `Extends`. So the hypotheses of `exterior_rigid_descent` hold with the
  "support" equal to the whole vertex set.
- **P2.** Take `n = 5`, `G = H = ⊥`, `σ = 1`, and filled maps `p0 = 1`, `p1 = (2 3)(3 4)`, `p2 = (3 4)`,
  `p3 = (2 4)`, `p4 = (2 3)`. The theorems `probe_D`, `probe_holes_outside`, `probe_minPair`,
  `probe_coherent` and `probe_inner_cards` show that `MinPair ee 0 1` and `Coherent ee 0 1` hold with
  `Dfin ee 0 1 = {2,3,4}`, and that **neither hole 0 nor hole 1 lies in D**. `Extends` then concerns
  three cards. This pair is isomorphic and is not `GlobalMin`. It shows only that minimality plus
  coherence does not put `x, y` into `D`.

## 1. Fidelity of definitions: PASS, one wording caveat

| Def | Lean (line) | Matches English? |
|---|---|---|
| `NearIso` | descent.lean:29 | yes. `nearIso_iff` (64) is a genuine two-way characterisation |
| `RigidDeck` | descent.lean:268, leaf.lean:20 | yes: rigid cards and pairwise nonisomorphic cards |
| `Dfin`, `Sfin` | exterior.lean:31, 35 | yes. `Sfin` is the image under `p_x` (equal to the image under `p_y`) |
| `MinPair` | exterior.lean:73 | yes: local minimality, with `z, z'` ranging over `D` only |
| `Coherent` | exterior.lean:94 | yes |
| `UniqueExterior` | exterior.lean:85 | yes: injective on `E`, preserves induced adjacency on `E`, and equals `p_x` there |
| `GlobalMin` | exterior.lean:477 | yes. It takes the **minimum over families with the fixed σ**, as the handoff says (l.173 "same σ") |
| `Extends` | exterior.lean:484 | yes |
| `LegalDescent`/`MinDescent` | descent.lean:345, 406 | yes. These quantify over all σ' |

GlobalMin caveat. Part 1's "minimum" ranges over all alignments, but Part 2's `GlobalMin` uses a fixed σ.
The Lean is faithful, but the dichotomy's Latin branch (exterior.lean:570) reads "every family **with
this σ** is Latin". The exact residual (handoff l.295–303) quantifies `∀ σ`. That asks more than the
induction needs: one alignment chosen to minimise would do. Logically this changes nothing, see §3.

Vacuity. The combination MinPair, Coherent and nonisomorphic is not contradictory for a trivial reason:
- by P1, it holds in any Latin family of a counterexample, should one exist;
- the 2K₃ hand example (handoff l.280) is correct, and I re-checked it. The Latin square is `(12),(02),(01)`
  on one triangle and the identity on the other. It satisfies MinPair and Coherent with `|D| = 3 < n`.
  The pair is isomorphic, and this is MinPair, not GlobalMin.

## 2. Legal-change part: these are restatements, and the leaf tie is genuine

- **`legalDescent_iff` / `minDescent_iff` / `anyDescent_iff`** (descent.lean:356, 421, 381) are
  trivial restatements, as claimed. (⇒) is well-founded descent on ℕ, and (⇐) is vacuity, because a
  family of isomorphisms implies hypomorphism. They do **not** show that descent fails. They show that a
  descent lemma of this shape is not a reduction. The same equivalence holds for every class, including
  classes known to be reconstructible, and every minimal-counterexample proof can be written in this
  form. Handoff point (a) ("the descent statement is the leaf") is correct but carries no evidence of
  non-viability.
- **The real content is the rigid-deck part.**
  - `rigid_family_unique` (288): under `RigidDeck G`, σ and every filled map are forced.
  - `rigid_potential_constant` (459): any function of the tuple of filled maps is constant over families.
  - `rigid_no_descent_at_min` (316): a single-family minimum admits no improving family.
  - `rigid_class_iff_collision` (771): the rigid part of a class is exactly "the unique family has a
    collision".

  Together these show that on rigid-deck pairs there is no legal move, so a descent proof there must
  already prove the collision directly. They do **not** show that such pairs exist, either as
  counterexamples or inside the leaf.
- **`leaf_covers_rigid_parent`** (leaf.lean:66) really connects to the frozen statements. The hypothesis
  is literally `Recon.Statements.S_<leaf>`, and `ParentPred` is tied to `S_<parent>` by `rfl`
  (`parent_statement_eq`, 43), as is the leaf (`leaf_statement_eq`, 46). Because these are `rfl` ties,
  the local paste is definitionally the frozen class.

  Two remarks:
  1. The proof uses only `hR.2`, through `aut_trivial`, so the leaf in fact contains every
     **asymmetric** parent member. This is stronger and needs no card rigidity.
  2. Nobody has shown that `ParentPred ∧ RigidDeck` is nonempty (UNVERIFIED). "The move set is empty on
     a part of the leaf" is a statement about a region that might hold no graphs at all. That does not
     affect the dead-end verdict, because a counterexample could be rigid-deck.
- `one_card_descent_iff` (474) covers only changes that keep the target hole `u`. Realignments and
  simultaneous two-card changes are not in it, so "the one-card step" (handoff (d)) is correctly
  restricted.

## 3. Order descent: the Lean is sound, but the prose overclaims in two places

All the theorems say what their Lean types say. I checked `maps_D`, `latin`, `column`, `trace_ne`,
`trace`, `support_is_module`, `glue`, `small_hypomorphic`, `card_ge_three`,
`exterior_extend_reconstruct` and `min_counterexample_dichotomy` step by step. They are correct, and
`small_hypomorphic` does not even need `MinPair`.

**Flaw F1 (prose and docstrings; the Lean itself is correct).** Neither "strictly smaller" nor "the
support is a module" is guaranteed by `exterior_rigid_descent`, `support_is_module` or
`exterior_rigid_reconstruct`.
- `D` can be the whole vertex set: P1 shows the hypotheses hold in every Latin family with
  `Dfin = univ`.
- In that case `support_is_module` is vacuous, because there is no `b ∉ D`.
- The "small" pair `(G[univ], H[univ])` is `(G, H)` itself.
- The hypothesis `hRC` of `exterior_rigid_reconstruct` (exterior.lean:439) becomes "every graph on n
  vertices is reconstructible", which is circular.

Affected text:
- handoff l.9–11 ("carries a strictly smaller hypomorphic, nonisomorphic pair");
- exterior.lean:387–389 and 434–436.

Only `exterior_induction_step` (538) carries the needed `hlt : |D| < n`. The dichotomy handles
`|D| = n` correctly through its Latin branch, so the dichotomy is not affected.

**Flaw F2 (unproved inference).** Handoff l.310–311 ("For `|D| = 3` this is one card and is the rung 3
situation") and exterior.lean:587–589 ("it concerns one card when the support has three elements")
assume `x, y ∈ D`. Nothing proves that. `x ∉ D` means `p_y(x) = σx`, and P2 exhibits MinPair, Coherent
and `|D| = 3` with `x, y ∉ D`, so that Extends concerns three cards. The Lean statement of
`extends_of_inner` is correct, but its docstring is not. Whether a `GlobalMin` pair of a nonisomorphic
pair must contain its own holes is open. The identification of B1 at `|D| = 3` with rung 3 is
therefore a sketch claim.

**Is `hIH` usable in the tree? No.**
- No statement under `lean/Recon/Statements/` has an order-induction hypothesis (I grepped for it).
- A class leaf cannot supply reconstructibility of all smaller graphs, because `G[D]` need not lie in
  the class.
- The handoff says this correctly (l.319–323).

**The residual (handoff l.295–303) is equivalent to the conjecture outright, not "as strong given the
induction".**
- If the residual holds, then `exists_globalMin` plus the dichotomy gives RC by strong induction.
- If RC holds, the residual is vacuous, because of the `¬ Nonempty (G ≃g H)` premise.
- So it is a reformulation. Splitting it into B1/B2 is a description of the work left, not a reduction.
- Note also: if `|D| < n` the collision conjunct is automatic (take any `a ∉ D`), and if `|D| = n`
  Extends is automatic. So the residual reads exactly "at a GlobalMin pair of a counterexample,
  `|D| < n` and Extends hold".

## 4. Latin lemmas: PASS, faithful and not vacuous

- **`latin_almost_regular`** (descent.lean:832) bounds G-degrees against H-degrees within 1. The prose
  conclusion "G is regular or has exactly the degrees d, d+1" also needs `deg_T0` (from the checked
  import). That one step is on paper and is easy.
- **`latin_two_degree`** (latin.lean:36) matches the prose: low vertices other than `z` map onto `N_H(σz)`.
  - I re-checked the hand example: P3, σ = id, filled maps `(12), (02), (01)`, d = 1. The family is
    Latin and all six instances of the conclusion hold. So the hypotheses are satisfiable at n = 3.
  - The proof also shows that the low class has exactly d + 1 vertices (`hℓ`). This is a useful extra
    constraint, but it is not exported.
- **`latin_change_trivial` / `latin_all_card_rigid`** (169, 188) are faithful: every card automorphism is
  trivial. `hAll` is over families with the fixed σ.
  - Remark (UNVERIFIED, paper only): `hAll` can plausibly hold in isomorphic pairs. Take a GRR of odd
    order with rigid cards and σ(x) = x². The unique family is then Latin. So the Latin branch alone
    gives no contradiction, consistent with the handoff.

## 5. Sanity-check claims

- **Tournament check at order 3: CORRECT** (re-done by hand).
  - The cyclic triangle 0→1→2→0 and the transitive triangle a→b→c, a→c, aligned 0↦a, 1↦b, 2↦c.
  - Each card is a single arc, so the card maps are forced.
  - `p_0 = p_2 = (0↦a, 1↦b, 2↦c)`, and `p_1 = (0↦c, 1↦b, 2↦a)`.
  - D = ∅ for the pair (0, 2). The common map reverses the arc 2→0.
  - At n = 3, Extends holds vacuously and a collision exists, so both disjuncts of the dichotomy fail
    for tournaments. Part 2 therefore cannot prove too much.
- **Where undirectedness is used in Part 2: CORRECT, and narrower than stated.** Only the `|D| = 0`
  subcase of `card_ge_three` uses it, through `extend_of_source_aut`, `deg_extE` and `deg_T0`. The
  `|D| = 1` and `|D| = 2` subcases are direction-free.
- **Minor prose errors (no Lean impact):**
  - **F3.** Handoff l.340–343 says "In a tournament the hypothesis can never hold". The twin hypothesis
    `htw` of `swap_nearIso` *can* hold in a tournament. What fails is the conclusion: the swap reverses
    the arc between c and d.
  - **F4.** Handoff l.344–346 says `rigid_iso_iff_collision` goes "through `extend_of_source_aut`" and
    so through `one_bit`. In fact `extend_of_source_aut` uses the degree identity (`deg_extE`/`deg_T0`),
    not `one_bit`. The principle is the same, but the dependency is different.
  - **F5.** Handoff l.355–356 says "What fails there is the induction hypothesis". At the minimum
    tournament counterexample order, n = 3, `hIH` is vacuously true, and what fails is step 5. The next
    bullet says exactly this, so the two bullets are inconsistent.

## Overall: what these drafts actually show (compiled Scratch, not checked)

1. Card maps are near-isomorphisms, and legal changes are coset translations.
2. Any ℕ-potential descent over legal changes is **equivalent** to the class statement. That makes it a
   restatement, not a refutation of descent.
3. In a rigid-deck pair, the family is unique and there are no moves.
4. Rigid-deck parent members, and in fact all asymmetric ones, lie in the leaf. This is tied to the
   frozen statements by `rfl`.
5. At a locally minimal coherent pair:
   - the support is a module, vacuously so if `D = univ`;
   - it carries a hypomorphic pair;
   - an isomorphism of that pair glues;
   - `|D| ≥ 3` in a nonisomorphic pair.
6. With `|D| < n` and strong induction on the order: the dichotomy "¬Extends, or every σ-family is
   Latin".
7. Latin-family constraints: degrees within 1, the two-degree incidence rule, and trivial card
   automorphisms.

None of this reduces the frozen leaf. The `hIH` hypothesis is not available below the root, and the
stated residual is equivalent to the conjecture. The dead-end recommendation for legal-change descent is
reasonable, but its evidence is the rigid-deck uniqueness, not `legalDescent_iff`.

No concrete counterexample to any compiled statement was found, which is expected because they compile.
The flaws are F1 and F2, which are overclaims in the prose and docstrings, and F3–F5, which are minor
prose errors.
