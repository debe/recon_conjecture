# r56_pmplus red-team review (Lean-backed), 2026-12-26

Scope: option B (`walk_diag` + `diag_twin`) as reduction r1 of the frozen leaves `<R>__x__rest__r` (D) and
`<E>__x__rest__r` (E). Nothing here is checked. Local compilation is a development artifact. The review found
no concrete flaw. That makes it a development handoff, not acceptance.

## What I re-ran myself (pinned toolchain, `borg schedule run --label r56rt -- lake env lean …`)

| Probe (`lean/Recon/Scratch/<R>/`) | Content | Result |
|---|---|---|
| `r56_review_BD.lean`, `r56_review_BE.lean` | copies of the gate-test files (mock child def + L body) | exit 0, 0 errors, only `__` name-linter warnings; final L axioms `[propext, Classical.choice, Quot.sound]` |
| `r56_review_stmt.lean` | both B_D children rendered exactly as `render_statement` would (import `Recon.Basic` only, `open SimpleGraph`, def + `_neg`) | exit 0: both child statements elaborate in the trusted shape |
| `r56_review_R.lean` | leaf statement module + rendered children + `R_candidate_B_D` theorem | exit 0, standard axioms |

Text identity, checked by script: bundle `walk_diag` text = `child_walk_diag.statement.txt` = mock def body (B_D and B_E).
L candidate body = gate-test body, apart from the `#print axioms` line. `diag_twin` = `(<leaf statement_lean body,
byte-identical to the frozen record>) ∧ ¬ (<walk_diag body>)`, for D and for E. Leaf records on origin/main:
frozen, 0 reductions, so `R_<leaf>_r1` (confirmed by `gate.py next-reduction`) is correct.
Gate lint: I ran the gate's own `lexical_check`, read-only, on all four L candidates and both R candidates.
All pass: forbidden words including in comments, `#`, double quotes, imports (`S_/L_found_matching_twist_normal_form`
is checked on main, child statement module), namespace shape, final line `theorem L_… : S_… := by`.
The child bodies pass the desk `STATEMENT_FORBIDDEN` check. Lengths: 1226 and 20579 (D) / 20607 (E), under 32000.

## 1. Fidelity of `walk_diag`

- H1: verbatim the leaf's integral H1, which is also the hypothesis of the checked normal form.
- M: `fromRel (i < τ i ∧ j < τ j ∧ ¬(i~j ↔ i~τj))`. The relation is symmetric under the automorphism (`mg_adj`).
  If j is a representative, τ i is not one, so the two orbits are distinct, and "exactly one of i~j, i~τj"
  is exactly "the 2×2 block is a perfect matching". This is faithful.
- B: `if a<τa ∧ b<τb then [a~b]−[a~τb] else 0`. This is supported on representatives as claimed. Its diagonal
  entry is −[a~τa], which the English leaves implicit but which matches the formula. B^Q multiplies by −1 on
  `s(a,b) ∈ Q`. Since Q ⊆ E(M) is loopless, the diagonal is never negated. Quantifiers: all k, all i.
- Cut: `Q = (M ⊓ fromRel (i∈S ∧ j∉S)).edgeSet.toFinset`, for some S. Faithful.
- G-only: yes. No deck, no second graph and no leaf conjunct appears, and τ is existential inside the class.
- Not vacuous, and not trivially true for the wrong reason. It is a real reconstruction statement, closed by
  `wd_reconstructible` through the checked normal form.
  **Witness** (`redteam_wd_witness.py`, 0.2 s, one graph, Lean encoding literal on Fin 12):
  W1 = X1 × K2 with τ the sheet swap. rank(walk + degree vectors) = 6 = #orbits, which is H1, because every such
  vector is τ-invariant, so span = Sym ⇔ Sym⊥ = Anti. E(M) = X1, which contains the triangle {0,2,4}. Of the 64
  subsets Q ⊆ E(M), 32 have the diagonal tie (k = 0..24 suffices: the difference of the two diagonal sequences
  satisfies a recurrence of order ≤ 24). They are exactly the 32 cuts. So W1 ∈ WD with cyclic M.
  Remark: every uniform-sign cover lies in PM+ ⊆ WD, since the sign of a cycle is then (−1)^length.
  Whether W1 lies in the leaf class: not checked. No leaf member is known.

## 2. Sibling `diag_twin`

`(leaf) ∧ ¬∃τ, H1 ∧ WD` unfolds to: some H1 involution exists (a leaf conjunct). Every H1 involution has cyclic M
(a leaf conjunct). For every H1 τ there is a Q ⊆ E(M) with the diagonal tie and no S with Q = cut(S). This is
exactly the intended remainder, and the English says the same.
`tie_dichotomy` (compiled) describes it correctly. A non-cut tie Q kills the left disjunct, so it forces a Q-odd
cycle p of M with every vertex on two Q-odd cycles of length |p| of opposite G-sign. The hypotheses of
`tie_dichotomy` are only the involution and the automorphism, which H1 supplies.
The R proof is a case split on G alone: `Classical.em (WD-body)`. It is sound whether or not the sibling is
smaller than the leaf. Whether some H1 graph violates WD (that is, whether the sibling is non-empty for a reason
beyond the leaf) remains UNVERIFIED.

## 3. Use of the Hagos tie and fixed points (read line by line)

- `closed_tie` takes only `3 ≤ n` and `g : ∀ x, card G x ≃g card K x` into the checked `hagos_induction`
  (namespace of the checked `…walk_degree_corank_one`, imported transitively). It has no τ hypothesis.
- `wd_cut` gets the identity card alignment from `hcards`. `wd_reconstructible` gets it from the checked NF
  applied to `H.comap σ`, and closes with `NF.2.1 S`.
- Fixed points: no fixed-point-free hypothesis appears anywhere. `Bm_pow`'s `hfix` is discharged by
  `A y (τj) = A y j` at τy = y. Non-representatives, including fixed vertices, are handled by `Bm_pow_nonrep`
  (k+1) and `pow_zero` (k = 0). `sym_part` uses the checked `pm_rows`. No hidden assumption.

## 4. A vs B

Submit **B**. The same L file closes both families (`wd_of_pure`, `pure_of_pmplus` compile), and
`twin_of_rest_D : ChildRest_D → ChildTwin_D` compiles. So B's sibling implies A's, and any proof of A's sibling
transfers to B. B's sibling also carries the stronger, directly usable hypothesis (a non-cut tie for every H1 τ).
A is only the paper form; it adds no checked content.

## Verdict: GO for option B (D and E lines), with these fixes before `check-reduction`

1. Required: bundle `"by": "<reducer label>"` is a placeholder. Set the real actor label.
2. Required: `proof_file` points to `lean/Recon/Scratch/<leaf>/reduction.lean`, and that directory does not exist
   yet for either leaf. Create it, copy in `R_candidate_B_{D,E}`, and put the bundle at
   `notes/sketches/<leaf>/reduction.json`.
3. Strongly recommended: shorten the sibling slug. Child ids are 223 (D) and 226 (E) against `MAX_ID_CHARS = 236`.
   With `diag_twin`, the sibling, which carries the hard core, can be reduced once more only with slugs of
   ≤ 11 (D) or ≤ 8 (E) characters, and after that essentially never. Use `r`, the existing convention, or
   `nwd`. The id is then 215 (D) or 218 (E). Renaming after the fact is not possible for non-roots.
   `walk_diag` closes immediately, so its slug length does not matter.
4. After the reduction is accepted, run `gate.py precheck <leaf>__walk_diag` on `L_candidate_B_*`. The child steps
   must exist before precheck can run, so this is the first time the real gate can be run on the file.
