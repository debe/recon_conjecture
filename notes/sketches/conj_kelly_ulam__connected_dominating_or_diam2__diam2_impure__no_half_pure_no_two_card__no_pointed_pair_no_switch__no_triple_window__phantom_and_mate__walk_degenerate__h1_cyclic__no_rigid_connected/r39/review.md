# Round 39 red-team review: reduction r1 of `<S>` (children g, q, p, r)

`S` = `…__walk_degenerate__h1_cyclic__no_rigid_connected` (197 characters).
`SIB` = the checked sibling `…__h1_cyclic__h1_rigid_connected`.
Status: nothing checked, nothing submitted. This review is a development handoff, not acceptance.
I found no concrete flaw in the Lean. The findings below are fidelity notes, a relevance
assessment and the id-length consequence.

## 1. Do the drafts prove the exact child strings? Yes (reproduced independently)

Method:
- `/tmp/claude-1000/s/425738153279/scratchpad/rt/gen.py` builds one file per child.
- Each file puts `def S_RT_<slug> : Prop := <statement_lean read verbatim from reduction.json>`
  inside `namespace Recon.Statements` / `open SimpleGraph` (the desk preamble). The def comes
  **before** any draft code, so no draft definition is in scope when the statement elaborates.
- The unmodified draft body follows, then
  `theorem RT_final_<slug> : Recon.Statements.S_RT_<slug> := Recon.Checked.L_<S>__<slug>.main_thm`
  and `#print axioms`.

| Child | Draft | Result |
|---|---|---|
| g | `r39_no_exotic.lean` | exit 0; axioms `[propext, Classical.choice, Quot.sound]` |
| q | `r39_fixed_quotient.lean` | exit 0; axioms `[propext, Classical.choice, Quot.sound]` |
| p | `r39_pinned_pair.lean` | exit 0; axioms `[propext, Classical.choice, Quot.sound]` |

Other checks:
- **Forbidden tokens.** A grep with the gate's `FORBIDDEN_WORDS` list and the patterns for `#`,
  double quotes, `instance`, `@[` and `set_option` finds nothing in the three drafts.
- **Imports.** Only Mathlib, `Recon.Basic`, checked `L_SIB`, and checked/statement modules of
  `found_matching_twist_normal_form` and `found_pinned_parity_reconstruction`. There are no
  circular imports, and no draft imports S or another child.
- **Reduction dry run.** `gate.py check-reduction notes/sketches/<S>/reduction.json --dry`, rerun
  by me, prints `dry run ok, children would be: [<S>__g, <S>__q, <S>__p, <S>__r]` and
  `PRECHECK PASSED`, exit 0. The dry run builds the R-file against generated child statement
  modules and the real `S_<S>`, so the kernel checks `S_g → S_q → S_p → S_r → S_<S>`.
  `git status` is unchanged afterwards.
- The drafts are not yet in gate form. Each still needs its child-statement import and the
  final one-line theorem, as the handoff says. They were not prechecked because the child
  steps do not exist yet.

## 2. Fidelity of the English

- **g: faithful.**
  - (i) the rigid pair part, (ii) at least two fixed vertices and (iii) the exotic datum all
    match their binders, including the count equation and the "no matching edge leaving S"
    condition.
  - S may be empty, and the English does not say otherwise.
  - "Covers the checked h1_rigid_connected graphs" is correct. `no_exotic_of_connected`
    (compiled in the draft) derives ¬exotic from cut-connectedness and |F| ≤ |P|.
  - Note: g also admits τ = id. Its H1 then says the integral kernel is 0, rigidity is trivial
    and an exotic datum is impossible, because S = ∅ forces |supp π| = 0. These graphs are
    outside S's class, since walk_degenerate needs kernel rank ≥ 2. Harmless.
- **q: the "decorated quotient … asymmetric" paraphrase is faithful.** Hand argument, not
  compiled:
  - An `e` commuting with τ maps fixed vertices to fixed vertices and moved to moved. So `e`
    preserves orbit sizes and induces a permutation ē of the τ-orbits of G − x.
  - When orbit sizes are preserved, the unsigned type (a~b ∧ a~τb, a~b ∨ a~τb) holds exactly
    when the block edge count is preserved. That count is 2·#{a~b, a~τb} for a (2,2) pair,
    2·(a~f) for a (2,1) pair and (a~b) for a (1,1) pair.
  - The case a = b gives (false, a~τa), so it encodes the matching edge, that is, the
    self-block.
  - The type is constant on orbit pairs, so every decorated-quotient automorphism lifts to such
    an `e`.
  - The conclusion "e v = v ∨ e v = τ v for all v" says ē = id.
  - Hence QR(x) holds if and only if the decorated quotient of G − x has no nontrivial
    automorphism. The English overstates nothing.
- **p: faithful.**
  - Conditions (1)–(3) are word for word the hypotheses of the checked
    `S_found_pinned_parity_reconstruction`. "Inverted by τ" matches
    `τ(κx) = y → κy = τx`, which is κτκ = τ.
  - The English honestly says that the real span form of H1 is replaced by the integral form.
- **r: faithful.**
  - Clause (a) is ¬∃τ(H1 ∧ rigid ∧ two fixed ∧ ¬exotic), which is the same as
    ∀τ (H1 ∧ rigid ∧ two fixed → exotic). Clauses (b) and (c) are the negations of A_q and A_p.
  - The S-predicate part of r is the parent predicate, confirmed by the kernel in the dry run.
- **Nit (policy, not mathematics).** The slugs g, q, p and r do not say what each step claims
  (§5). The id length forces this; see §6 below.

## 3. Vacuity, restatement and strictness

- **No contradictory hypotheses.** I re-checked the handoff's hand witnesses with
  `redteam_meet.py`'s encoders:
  - The paw, with τ swapping the two degree-2 vertices, is in class g: H1 holds, the pair part
    is rigid, |F| = 2 and there is no exotic datum.
  - P3, with τ swapping the leaves and x the centre, is in class q.
  - Class p equals the checked found_pinned class (next item), so it is as non-vacuous as that
    class.
- **No conclusion smuggled in.** No hypothesis mentions Reconstructible, Hypomorphic or an
  isomorphism to another graph. (p's condition (2) compares cards of G with each other, as the
  checked root does.)
- **No restatement.** g, q and p are standalone classes that never mention S's predicate, and
  the gate's text check passes. r is S's predicate ∧ ¬A_g ∧ ¬A_q ∧ ¬A_p.
- **The R-file is real.** It uses three `by_cases` and passes `⟨hG, a, b, c⟩` to the r
  hypothesis. It is kernel-checked in the dry run.
- **Strictness of r is undecided.** r's class is contained in S's class syntactically, but it
  is strictly smaller only if A_g ∨ A_q ∨ A_p meets S's class. No member of S's class is known
  (round 28). I looked for evidence in `notes/sketches/<S>/redteam_meet.py`.
  - **What the probe encodes.** A cheap superset of S's class: connected, co-connected, both
    diameters ≤ 2, integral kernel rank ≥ 2, some H1 involution exists, every H1 involution
    has a cyclic matching graph, and no involution is in the SIB class. It omits the conjuncts
    half_pure, two_card, pointed_pair, switch, triple_window, phantom and mate, and it does not
    encode A_p.
  - **Exhaustive n ≤ 7:** no graph lies in the cheap superset at all
    (`small_graphs.py counterexample … --n-max 7`: NO WITNESS after 1249 checks).
  - **Random G(n, 1/2), n = 8 and 9, 700 samples each:** 4 graphs pass the cheap superset, and
    3 of them satisfy A_q: `GcNjdG`, `GrjeOw` and `HWfjdPF`. For `GcNjdG` the H1 involution has
    |F| = 2, its pair part is not rigid, and its fixed card is quotient-rigid. None of the 4
    satisfies A_g.
  - **What this shows.** q is not vacuous against the cheap part of S. Whether these graphs
    satisfy the omitted conjuncts is not checked, so this is evidence, not membership in S.
  - The tool's own `--random` sampler uses a random density p, and it found no witness at
    n = 8 or 9 in 2000 samples each. My G(n, 1/2) script is
    `/tmp/claude-1000/s/425738153279/scratchpad/rt/wit.py`.

## 4. Is g a generalisation of SIB, and is p's bridge correct?

- **g is a generalisation at the level of hypotheses.**
  - g's hypotheses are SIB's with cut-connectedness and |F| ≤ |P| replaced by ¬exotic, which
    they imply by `no_exotic_of_connected`.
  - g covers the following new classes outright:
    - rigid pair part with exactly two fixed vertices and any matching graph, because an
      involution supported on F∖{x} cannot move a single vertex;
    - τ = id with trivial kernel.
  - Strictness as a class inside S's class is undecided. The probe found no graph in the cheap
    superset with A_g.
- **p's `real_of_integral` is correct.**
  - Hand check: V = span(walk vectors, degree indicators) is defined over ℚ, so V^⊥ has an
    integral basis. Integral H1 then makes V^⊥ τ-antisymmetric. A τ-invariant f is orthogonal
    to every antisymmetric g (reindex by τ), so f lies in V^⊥⊥ = V. Lean compiles it anyway.
  - `S_found_pinned_parity_reconstruction` (checked) quantifies over `[DecidableRel G.Adj]`,
    which p instantiates classically. It takes exactly real H1 plus conditions (1)–(3) and
    concludes `Reconstructible G`, and that is all `main_thm` uses it for.
  - The converse also holds. A real-span H1 makes the symmetric part of a kernel vector
    orthogonal to itself. So class p *equals* the checked root's class, and p closes no graph
    that the checked root does not. Its only new content is the ℤ→ℝ bridge, which lets the
    root's graphs be removed from S's class.

## 5. Bookkeeping split?

- **q is a genuine new theorem.** It uses one fixed vertex with no rigidity or matching-graph
  hypothesis, so it reaches |F| = 1 and non-rigid pair parts. It is also the only child with
  evidence of meeting the cheap superset of S.
- **g has partly the closed pattern.** Its clause ¬exotic is exactly the obstruction in the
  checked proof (`carrier_or_exotic`), count equation included, and r(a) is "the obstruction
  is present". This is the same shape as `IntClass2` in round 37. Unlike `IntClass2`, g
  contains natural new subclasses: rigid with |F| = 2, and more generally rigid with no fixed
  card having an involutive automorphism supported on F∖{x}. So it is not a pure relabelling.
- **p is a port of a checked root, not new content.** It is still a legitimate child, since
  the bridge is real.
- **r carries the residue.** That is fine. g, q and p each close real graphs as standalone
  theorems. Whether any of those graphs lies in S's class is not established.

## 6. Step-id length (confirmed)

- **Lengths.** `len(S) = 197` and `desk.MAX_ID_CHARS = 200`. `child_id` rejects
  `len(parent__slug) > 200`, so a slug has at most one character. g, q, p and r give 200-character
  ids.
- **r cannot be reduced.** Every grandchild id would be at least 203 characters. Neither can any
  later reduction of g, q or p. The same applies to every future reduction of S: every child
  of S is a leaf.
- **The E-twin cannot be reduced at all.** `…dominating_edge_impure…__h1_cyclic__no_rgd_conn`
  is exactly 200 characters. So g, q and p cannot become its children. The drafts would port
  verbatim, but only as roots, which need approval.
- **Negated twins still work.** `gate.py base_id` strips `_neg` and does not check the length,
  so a `<child>_neg` of 204 characters stays submittable. The filename `L_<id>_neg.lean` is 211
  bytes, under the 255-byte limit per path component.
  - **Ceiling.** If the limit is raised, the build artefacts (`L_<id>_neg.olean` and the like)
    cap ids at roughly 240 characters.
- **Rename does not help.** `desk.py rename` moves root steps only, so S cannot be renamed.
  The options are raising `MAX_ID_CHARS` or re-rooting, and both are trusted changes for a
  human to decide.

## Recommendation

Submit as is if a human accepts the consequences in §6. Recording r makes it a leaf that can
only be closed by a direct proof or by its `_neg`. I found no Lean, fidelity or circularity
flaw. Optional and not blocking:
- say in the reduction record that p's class equals the checked found_pinned class;
- say that g's ¬exotic clause is the checked proof's own obstruction;
- cite the cheap-superset witnesses for q (`GcNjdG`, n = 8) as evidence, not membership.
