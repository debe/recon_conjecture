# Round 48 red-team review: `RigidHub` / `TwoRigid` (R = `…__h1_cyclic__no_rigid_connected__r`)

Reviewer: Opus red team. Status: **nothing checked, nothing submitted**. This review is a
development handoff, not acceptance. No desk write, no gate check, no git or borg write. I
did not edit any author file.

Files I added: `notes/sketches/<R>/redteam_rigidhub.py` (a literal check on one named
graph, not a search) and this review. Scratchpad copies of the core were compiled outside
the repository.

## Verdict per item

| # | Item | Verdict |
|---|---|---|
| 1 | Proof chain, checked lemmas at their true statements | **sound** |
| 2 | Non-vacuity: C19^5 − v satisfies `TwoRigid` literally | **sound** (reproduced independently) |
| 3 | Novelty and relevance to the leaf `RBody` | **unclear**: new relative to the H1-layer siblings, but there is no evidence that it shrinks `RBody` |
| 4 | Fidelity of the "asymmetric quotient deletion" hypothesis | **sound** (verbatim). Two harmless wording nits. |
| 5 | Gate-readiness of `r48_core.lean` as a root `found_rigid_hub` | **sound** after a mechanical rename. It needs a proposal, two fidelity passes and human approval. |

No concrete flaw found.

## 1. Proof chain: sound

- **Reproduced.** I compiled a copy of `r48_core.lean` (sha256 `66a2b719…`, the same bytes as
  the `.txt` copy) with `lake env lean`. It exits 0. Both `rigidHub_reconstructible` and
  `twoRigid_reconstructible` depend on `[propext, Classical.choice, Quot.sound]`.
- **The class predicate is the real one.** After the namespace closes, at root level,
  `example : Recon.ClassReconstructible Recon.Scratch.R48.RigidHub := …rigidHub_reconstructible`
  typechecks. So this is `Recon.ClassReconstructible` from `Basic.lean`. The file defines no
  local variant: it declares no `ClassReconstructible`, `Reconstructible`, `card` or instance.
- **Imports are checked on origin/main.**
  - `found_pair_deletion_descent`, `found_pinned_parity_reconstruction` (helpers
    `alignedTwist`, `isoOfGlobalCut`, `reconstructibleOfAligned`), `found_pinned_normal_form`
    and `found_matching_twist_normal_form` are all `checked`.
  - `…__no_rigid_connected__p` (helper `real_of_integral`) is `checked` too.
  - The local branch `main` is stale (it points at #66), so I read `origin/main`.
  - `git diff origin/main` on `Checked/`, `Statements/`, `Basic.lean` and the Lake files is
    empty, and `lake build --no-build` on the imported modules reports up to date. The oleans
    are not stale.
- **The descent is used at its frozen statement.** `cut_of_rigid_hub` applies the checked
  theorem term `Recon.Checked.L_found_pair_deletion_descent …` and takes `.2`, which is part
  (b) of `S_found_pair_deletion_descent`. Its hypotheses `hk` (K is τ-invariant) and `hi`
  (orbit size 2 from `t u ≠ u`) are derived in the file and not assumed. Part (b)'s conclusion
  gives a cut only on pairs off `i`, and the file uses it only there:
  - `hS'` is applied at `(u, a)` and `(u, b)` with `atO u ≠ atO u'` and `atO a, atO b ≠ atO u'`,
    all of which come from `Step`;
  - the star at `u` is closed only through `cut_of_flag`.
- **The new logic is correct as F2 bookkeeping.** `glue_aux`, `step_aux` and `flag_aux` are
  closed by `tauto`. `hedge` treats the extra `a = t b` edges of `MOff` through `ot`.
  `cut_of_flag` handles the case where `u` has no matching neighbour (`b := True`).
- **Not circular.** Nothing imports `S_R` or any child of it. The core does not mention the
  leaf.

## 2. Non-vacuity on C19^5 − v: sound

I wrote my own script, `redteam_rigidhub.py`, and ran it on the graph6 string itself.

- **The graph.** It decodes to n = 18 with 85 edges, isomorphic to C19^5 − v. It is
  connected and co-connected, with both diameters ≤ 2, so the metric part of `D2H1` holds.
- **τ is unique.** Brute-force VF2 gives |Aut| = 2, so there is exactly one nontrivial
  involution τ. It is fixed-point free, with 9 orbits.
- **Integral H1 holds.** I checked it in exact rational arithmetic (sympy, not modulo a prime).
  The Lean form is: every integer f orthogonal to all `w k` and to all degree-class indicators
  is τ-antisymmetric. Three facts give the equivalence:
  - the condition is linear, and W^⊥ over ℚ is spanned by integer vectors;
  - W^⊥ ⊆ Anti is equivalent to Sym ⊆ W, because τ is a permutation, so Anti^⊥ = Sym;
  - W ⊆ Sym, because τ is an automorphism, and I asserted this on every column.

  rank W = 9 = dim Sym, so H1 holds. The `w` of the statement is unique (`w (k+1) = A w k`),
  and k ≤ n suffices by Cayley–Hamilton.
- **`rigidAt`.** I decided it by enumerating all 8! permutations of the other orbits, with
  orbit sizes and every block (internal ones included) preserved. 8 of the 9 orbits are rigid.
  The orbit {7, 10} in networkx labels has 2 block-preserving permutations.
- **`TwoRigid` has 84 witness pairs (u, u').** This matches the author. The witness
  (u, u') = (0, 1) has block(u, u') = 4, so `¬ matching u u'` holds. The matching neighbours of
  u are {4, 5, 12, 13}, in 2 orbits. So the reachability clause is genuinely used and not
  satisfied by one orbit alone.

`RigidHub` follows by the compiled `rigidHub_of_twoRigid`.

Fidelity of my encoding to the Lean text:

- membership is invariant under relabelling, so using networkx labels is harmless;
- `fromRel` is symmetrised and irreflexive, and so is my `reach`;
- the `matching`, `block` (ordered sum, internal block = 2 × edges) and `rigidAt` quantifier
  ranges are transcribed literally.

What is not covered: membership is a Python computation, not a Lean proof. `decide` at
n = 18 is impractical, and `native_decide` is banned.

## 3. Novelty and relevance: unclear

**Not a re-proof of the H1-layer siblings.** C19^5 − v lies in `RigidHub ∩ D2H1` and in none
of `h1_forest`, `h1_rigid_connected`, `__g`, `__q`, `__p`, nor in the class of
`found_pinned_parity_reconstruction`:

- the orbit matching graph has 20 edges on 9 orbits, so it is cyclic, and τ is the unique
  integral-H1 involution (`h1_unique`, local Lean);
- τ has no fixed vertex, so the q, g and rigid-connected clauses (which need a fixed vertex,
  or F2) are vacuous;
- p2 (unique partner) fails at every moved u. My script finds exactly one extra partner b,
  coming from the rotation that maps {0, u, 2u} to {−u, 0, u}.

So `RigidHub` is not contained in any of these classes. That is a computation on one named
graph, not Lean. Round 44 left the q, g, p and RC clauses unreviewed, and this covers them for
this graph.

**There is no evidence that it narrows the actual leaf.** By round 44, C19^5 − v is excluded
from `RBody` by the earlier checked conjuncts T+, T, W3 and PC+, and its W3 verdict was red-teamed
literally there. So the only known member of `RigidHub ∩ D2H1` is already covered by the
checked `pointed_triple_window`.

- `RigidHub ∩ RBody` is unknown, which is consistent with no member of `RBody` being known
  at all.
- I have no paper argument either way.
- Inside `RBody`, a `RigidHub` hub u must fail p2 or p3 (since ¬PIN holds for the unique τ),
  and nothing visible forbids that.
- `statement_iff_rest` removes `D2H1 ∩ RigidHub`. That set is nonempty, but on the one known
  example the removal lands in territory the leaf had already excluded.

Honest summary: this is a sound, new reconstructible class as a local artifact. Its effect on
the open leaf is unproven, and possibly nothing.

**Ledger mechanics.** R's id is exactly 200 characters (`MAX_ID_CHARS = 200`), so R can
never be reduced: any child id would be too long. The "new exact remainder" therefore cannot
be recorded as a reduction. It can count only as:

- a new root, for example `found_rigid_hub` (proposal, two fidelity passes, human approval);
- later used inside a direct proof of `S_R`.

**Novelty against rounds 16–27.** The round-17 gluing over Ω₀ was not read by me. **Unclear.**

## 4. Fidelity of the rigid-orbit hypothesis: sound

`RigidHub`'s `rigidAt`, `TwoRigid`'s `rigidAt` and `RigidAt` are character for character the
hypothesis of part (b) of `S_found_pair_deletion_descent`. They are also clause (1) of `__p`:
the same `orb`, `Ω`, `atO` and `block` chain, `Equiv.Perm {p : Ω // p ≠ i}`, preserving
`p.val.val.card` and all `block p.val q.val`.

The English "decorated quotient (orbit sizes, all block counts, internal ones included) minus
the orbit of u has no nontrivial automorphism" is faithful. Blocks to the deleted orbit are
not recorded, and that matches the English.

Nits (none of them affects soundness):

- **(a) Extra edges in the gluing graph.** The docstring says "matching graph minus the
  orbits", but the gluing graph in `RigidHub`/`MOff` also has the edges `c = t e`, including
  inside the deleted orbits. They are harmless:
  - x and τx have the same matching neighbours, so an x–τx edge only joins x and τx;
  - it merges no two orbits, and same-orbit pairs are already a disjunct of `Step`;
  - inside a deleted orbit it is an isolated edge.
- **(b) `TwoRigid` uses vertex-level reachability without `c = t e` edges.** Suppose the only
  matching neighbours of u are one orbit {x, τx} and x has no other allowed matching
  neighbour. Then `TwoRigid` fails even though the English "lie in one component" might
  suggest it holds. This makes `TwoRigid` only stricter. `RigidHub` covers that case.
- **(c) "Not a perfect matching".** The block wording is exact: a τ-invariant block of 2 edges
  is a perfect matching exactly when `matching u u'` holds.

## 5. Gate-readiness: sound (modulo the lifecycle)

I made a gate-shaped copy in the scratchpad:

- the namespace becomes `Recon.Checked.L_found_rigid_hub`;
- it adds `import Recon.Statements.S_found_rigid_hub`;
- it ends with the one line `theorem Recon.Checked.L_found_rigid_hub : Recon.Statements.S_found_rigid_hub :=`.

That copy **passes `gate.lexical_check`** (forbidden words, `#`, quotes, instances,
attributes, `set_option`, imports against the checked set, shape), called read-only from
`tools/gate.py`.

I also tested statement isolation. A mock statement with the `RigidHub` body inlined (the
`by classical exact` form, as in `__p`) is accepted by
`example : S_mock := rigidHub_reconstructible` in a fresh compile, exit 0.

The real wrapper check (a separate statement module) can only run after a freeze. Precheck
requires a frozen statement.

## Summary for the caller

- The compile is reproduced and the axioms are standard. The class is Basic's, and checked
  part (b) is used at its frozen statement.
- C19^5 − v literally satisfies `TwoRigid`, including integral H1 in exact arithmetic.
- `RigidHub` is not contained in the H1-layer siblings (p, q, g, rigid_connected, forest).
- Its only known `D2H1` member is already in the checked W3, so whether it meets `RBody` is
  unknown, and it may narrow nothing.
- R cannot be reduced (id at the cap). To count, the core must become a new root through
  approval.
- No concrete flaw.
