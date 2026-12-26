# r58_side option B: independent red-team review (2026-12-26)

Verdict: **GO**, after the minor fixes below. I found no concrete flaw in the Lean, the bundle or
the R shape. This is a development handoff and not an acceptance. Nothing is checked until
`gate.py check-reduction` and the two L checks land green on main.
`<D>` = D-noH1 leaf, `<E>` = E-noH1 leaf (both frozen, `reductions` empty).

## 1. Compilation (reproduced)
- `borg schedule run --label r58rt -- lake env lean Recon/Scratch/<D>/r58_side.lean` exits 0 with no
  errors and no warnings. There are 19 `#print axioms` lines: 17 give `[propext, Classical.choice, Quot.sound]`
  and `key` and `coreIso` give `[propext, Quot.sound]`. The file has no `sorry`. `r58_side.lean.txt` is byte-identical.
- `r58_side_gate_test_B_D.lean` and `_B_E.lean` exit 0. The only warnings are the 2 `__` name-linter warnings in each.
  Axioms are the standard three. The MOCK `def` text (line 9) is byte-identical to `child_pair_rigid.statement.txt`.
  Below the mock, `L_candidate_B_{D,E}.lean.txt` equals the gate test except for the trailing `#print`.
- Lint: there are no forbidden tokens (sorry, axiom, #, double quotes, class, instance, etc.) in
  `L_candidate_B_{D,E}` or `R_candidate_B_{D,E}`. The namespace and the final one-line theorem have the
  gate shape.

## 2. Fidelity of `pair_rigid`
- The predicate is **G-only**. It mentions only `n`, `G`, `Adj`, `neighborSet.ncard` and `induce`, and no binder is missing.
  The binders are `∃ s z` (or `∃ r z`) / `∀ r v` (or `∀ s v`) / `∀ f` / `∀ w`, with an inner `∀ u` for "isolated".
- **Reconstructibility logic** (checked inference by inference against `mainB`). Take the hypomorph
  σ, φ and set `r := φ_z⁻¹(σs)` and `v := φ_s⁻¹(σz)`. Then `f := φ_s⁻¹∘φ_z` restricted to
  `G−{z,r}` maps onto `G−{v,s}`. This is `coreIso` and needs `r≠z` and `v≠s`, both of which are derived.
  - The window follows from deg_H(σs) = deg_G(s), which is `deg_T0` and uses `3 ≤ n`.
  - The marking follows in both directions through the card maps (`L1`, `L1'`), because a value ±1 off an isolated value never occurs in H.
  - The conclusion gives σz~φ_z(w) at non-isolated w, `L2` gives it at isolated w, and the count of deg z gives it at r.
  - So the hypothesis is used only on the one `(r, v, f)` that the hypomorph actually provides. The source form
    fixes `r` and takes `s := σ⁻¹(φ_z r)`. This is sound.
- n = 2 sanity check. K₂ satisfies B vacuously (r = s, v = z, empty card), but K₂ is not reconstructible. The proof
  gets past this only through `hn : 3 ≤ n` in `deg_T0`, which is correct. Tournaments: the degree step fails.
- Imports are Mathlib plus three checked modules. I confirmed all three are on `origin/main` with ledger status `checked`
  (read-only `git show`): `L_kelly_edge_count`, `L_kelly_card_edges_add_degree` and
  `L_…diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`. The L file also imports its own
  child statement module. Nothing imports the leaf statement, so there is no circularity.
- English vs Lean:
  - The window ("deg r − [z~r] ∈ {deg s − 1, deg s}") matches.
  - "Isolated" matches.
  - The marking ("preserves the G-degree of isolated-degree vertices") matches.
  - The conclusion is restricted to non-isolated w, which matches.

## 3. Usefulness
- I wrote an independent encoding in `redteam_pair_rigid.py`; it does not import `witness.py`. It recomputes both handoff
  witnesses exactly:
  - `I_NtmP]ug` is C0, noH1, plain-rigid at 53/90 pairs, and in B.
  - `H^ooXKN` is C0, noH1, plain-rigid at 22/72 pairs, and in B.
  - `witness.py verify` reproduces both.
- `small_graphs.py counterexample --claim redteam_pair_rigid.py --n-max 7` returns a witness at once: C5 (`Dhc`) is
  C0, noH1 and in B. **Note:** B holds *vacuously* for any graph in which every degree value is isolated
  (no two consecutive degrees, e.g. every regular graph), because the conclusion ranges only over non-isolated w.
  This is consistent with the proof, where the degree count handles all vertices. The leaf already excludes such graphs, because its
  first conjunct forces deg y − deg y′ = ±1.
- Counts of C0 ∧ noH1 (cheap superset of the leaf, D line), compared with B:
  - Exhaustive n ≤ 7 gives 1, 0, 10 graphs at n = 5, 6, 7, and **all are in B**. At n = 7 all 10 are plainly pair-rigid.
  - Random sampling, 6000 G(n,p) draws with p ∈ {.4,.5,.6}, gives 13/13 at n = 8 and 19/19 at n = 9 in B.
  - Tool sampling with 2000 graphs per n at n = 8, 9, 10 gives 2/2, 2/2, 0/0.
  - **No graph in C0 ∧ noH1 ∧ ¬B was found.** ¬B is not empty in general: Petersen minus an edge is noH1 and ¬B,
    but it is not C0.
  - Reading: the side class is not a sliver. On the sampled cheap superset it absorbs everything, so the sibling
    `¬B` clause is, empirically, very restrictive. It cannot be tested on the literal leaf, because the leaf has
    no known member (round 44).
- Can the leaf clauses make leaf ∧ B empty? I re-derived the handoff's two remarks (`two_card` and
  `half_pure`) and found no contradiction. I did not find any inference leaf ⇒ ¬B, so the split is not shown to be vacuous.
  The worst case is a redundant hypothesis, which costs effort but carries no soundness risk.
- Literature: I found no source that states this "pair-card rigidity" criterion. It is of the same "one card map
  extends" type as the arguments in Bollobás (1990) on reconstruction number 3, which relate it to pairwise distinct
  2-deleted subgraphs. Attribution **UNVERIFIED**, as the bundle already says.

## 4. Bundle checks
- `gate.py next-reduction` (read-only) gives `R_<D>_r1` and `R_<E>_r1`, which match the R candidates. The child order in
  each bundle is [`pair_rigid`, `no_pair_rigid`], which matches the R type `S_…__pair_rigid → S_…__no_pair_rigid → S_<leaf>`.
- `no_pair_rigid` is byte-equal to `pre + "(" + <leaf body from the ledger> + ") ∧ ¬ " + <side body> + ")"` for both
  D and E (script check). The bundle `statement_lean` fields equal the .txt files.
- Id lengths and statement lengths, all within the caps (ids ≤ 236, statements ≤ 32000):
  - D: 185 / 188 (with `_neg`: 189 / 192).
  - E: 195 / 198 (`_neg` 199 / 202).
  - Statements: 1639 / 11148 (D) and 1639 / 11176 (E).
  - No child restates or names the parent, there are no duplicates, and no step ids are already taken (none exist on main).

## Required fixes before submission
1. **Placeholders.** Set `"by"` to the builder label. Copy `R_candidate_B_D.lean.txt` to
   `lean/Recon/Scratch/<D>/reduction.lean` and `R_candidate_B_E.lean.txt` to `lean/Recon/Scratch/<E>/reduction.lean`.
   Neither exists yet; the E Scratch dir exists. Then run `check-reduction --dry` first. The R file itself has not been
   compiled in gate form, because its child modules do not exist yet; only the inline-def analogue `reduction_B_{D,E}` has been compiled.
2. **English (minor, statement_en of `pair_rigid`).**
   - "With no isolated degree value this is plain pair-card rigidity" is inaccurate. It should say that plain pair-card
     rigidity *implies* it, since B restricts r to the degree window.
   - Explain or drop the letter `h` ("distinct vertices h, z"; h is s in the target form and r in the source form).
   - Optionally add: "if every degree value is isolated the condition holds vacuously".
3. Submit `pair_rigid` L checks for both D and E. They are separate step ids with the same Prop, so two checks are needed.

Files: this review, `redteam_pair_rigid.py` (claim + count driver; faithful to the Lean binders for
C0, noH1 and B; the other leaf conjuncts are not encoded).
