# r63 red-team review (BIGSEP line)

Nothing here is checked. "Compiles" means local `lake env lean`. "Script" means one explicit graph or a seeded
random sample with exact or prime-modular arithmetic. "Sketch" means a paper argument. `<R>` is this step id, and the
leaf is `<R>__x__rest__r__r__r__r`. Date 2026-12-26. Scripts and logs are in `r63/redteam/`. None of them is a result.

## 0. Compilation (reproduced)

`lake env lean Recon/Scratch/<R>/r63_bigsep.lean` was run via `borg schedule` and took 13 s.
- It exits 0 with no errors and no `sorry`.
- The sha256 equals the one in `compile.log`.
- All twelve `#print axioms` lines show `[propext, Classical.choice, Quot.sound]`.
- Lines 1–3407 are `r62_cheap.lean` verbatim (the only changes are `R62C→R63B` and the dropped `#print` block); I checked this by diff.
- Imports: Mathlib, checked `L_kelly_hom_count` and checked `walk_diag`. Nothing is imported from Scratch, so the imports are not circular.

**No concrete Lean flaw found.** The findings below are about meaning and prose.

## 1. `hypo_profile`, `hypo_rooted_copy`: faithful. "Unconditional" overstates the hypotheses

- **The size condition is correctly derived.** `pm_cheap_two` gives ties for `k' ≤ m := n − s₀`. `pins_exact_tie`
  needs `k + |J|·s₀ ≤ m`, so the requirement is `k + (|J|+1)·s₀ ≤ n`. With `J = []` this is `k ≤ n − s₀`, as claimed.
- **The conclusion is the induced copy.** It gives the same kernel (so the copy is injective when `ι` is), adjacency in
  both directions (`↔`), the same root vertex, and the pins.
- **Prose.** The lemma still assumes `H1 ∧ SpanBound s₀ ∧ TreeSpan t ∧ s₀ + t ≤ n` and identically aligned cards.
  - Handoff Verdict 3 ("a card-aligned hypomorph K of an H1 graph … for all k ≤ n − s₀") drops `TreeSpan t` and
    `s₀ + t ≤ n`.
  - It is "unconditional" only in the sense that it has no rigidity side condition.
- **No over-quantification.** Every use of `s₀` is either a theorem hypothesis or an existential in `BigSepClass`.
  `SpanBound` is monotone, so a larger `s₀` only enlarges the requirement `k + (|J|+2)·s₀ ≤ n`. The `CheapCutTarget`
  flaw (r62 §5) does not recur.
- **Warning for any future target.** It must stay existential in `s₀`, as `BigSepClass` is. A phrasing of the form
  "∀ s₀ t, SpanBound s₀ → TreeSpan t → s₀ + t ≤ n → ∃ ι ρ J, k + (|J|+2)·s₀ ≤ n ∧ …" is outright **false**: take
  `s₀ = n − t_T` (by monotonicity, since `s' ≤ t_T ≤ n/2`). Then `k ≤ 2t_T − n ≤ 0`, but `ρ : Fin k` forces `k ≥ 1`.

## 2. `upset_inversion`, `exact_tie`, `pins_tie`, `pins_exact_tie`: faithful, and genuinely induced

- **`upset_inversion` is correct Möbius inversion** over a finite poset, by downward well-founded induction.
- **The type is the full induced type.** `ty X φ = (kernel, pulled-back X-adjacency)`. Equality of the Prop-valued
  relations is pointwise `↔` (via `funext`/`propext`), so it captures equalities and inequalities, adjacencies and
  non-adjacencies.
- **The order is the right one.** `a ≤ ty X φ` is definitionally `Resp a.1 a.2 X φ` (`le_ty` is `Iff.rfl`). This is
  the hom count of the quotient pattern (`cs_as_rh`, with `|Quot E| ≤ |V|`, or 0 if an `A`-loop is collapsed). So the
  exact count at `a = ty G ι`, with `ι` injective, is the number of rooted **induced** embeddings of `G[ι]`, not just
  injective homomorphisms.
- **`pins_tie` is correct.**
  - The difference vector `z ↦ csP_K(…, φ u = z) − csP_G(…)` is orthogonal to every `rh P σ G` with `|P| ≤ s₀`:
    `csP_wedge` reduces each such sum to the inductive hypothesis on `V ⊕ Fin k'`, which still has `j` pins.
  - `SpanBound` then makes the vector τ-antisymmetric. The pinned count is `d(y) + d(τy) = 0` when `τy ≠ y`, and
    `2d(y) = 0` when `τy = y`.
  - The budget `|V| + (j+1)·s₀ ≤ m` is spent correctly (`k' ≤ s₀ ≤ m` for the swap step `e4`).

## 3. `cut_of_ties`, `big_sep`, `BigSepClass`, `bigsep_reconstructible`: faithful. The rigidity datum is non-vacuous where it matters, with one degenerate branch

The statements say what the handoff says:
- (A) the pinned induced count gives a copy `φ₀` in `G^Q`;
- (B) rigidity plus the tie with one extra pin forces each non-fixed `u` into its orbit;
- (C) `labeq`/`block_sw`/`cut_of_labels` turn an orbit-preserving copy of a pair-covering `G[U]` into a cut.

`hrig` mentions only `G`, so the class is G-only. `bigsep_reconstructible` instantiates `m = n − s₀` correctly.

Degeneracy checks:
- **`ι` not injective.** This is harmless: `φ` must have the same kernel, and duplicates only raise `k`.
- **`J` = all of `Fin k`.** `hrig` is then trivial. The cost is `p + (p+2)·s₀ ≤ n` with `ι` = one representative per
  pair. This is intended and sound.
  - **Prose:** this is *not* "the `cheap_cut` regime up to a constant". `CheapClass` needs `p·s₀ + 1 ≤ n`, and the
    fully pinned BigSep cost exceeds that by `p + 2s₀ − 1`, which is not constant. So `BigSepClass ⊉ CheapClass` in
    general.
- **`ι` itself always qualifies,** so `hrig` is never vacuous for lack of maps.
- **Fixed vertices are unconstrained in `hrig`.** This is correct: step C uses only the pairs. The script checks the
  stronger condition, which makes it conservative.
- **Degenerate branch (new; sound, and irrelevant to the leaf).** If `τ = id`, then `hcov` and `hrig` are vacuous
  (take `k = 1`, `J = []`).
  - The class then contains every `G` with `H1 G id` (walk vectors plus degree indicators span ℚⁿ, i.e. controllable
    graphs), `TreeSpan G id t` and `2t + 1 ≤ n`, using `s₀ = t`.
  - Script `redteam_tau_id.py` (log `tau_id.log`) found 105 such G(n,½) graphs on n = 9–13. One example is n = 11
    with t = 5, edge list in the log.
  - These are reconstructible for a trivial reason (`MG = ⊥`, so every card-aligned K equals G), so soundness is
    untouched.
  - The leaf excludes them: its clause "∀ τ, H1 → ¬ MG acyclic" fails for `id`.
  - **Consequence:** any claim that "BigSepClass is large or non-empty" must restrict to `τ` with a cyclic MG.
- **The scripts test the Lean condition (`J = []`).**
  - `rigid_check.py` enumerates injective maps that preserve adjacency both ways and fix the root.
  - It includes all representatives in `U`, so `hcov` holds.
  - It uses `|U| = n − 2s₀`, which is exactly `k + 2s₀ ≤ n`.
  - It checks the stronger rigidity condition (fixed vertices included).
- **Independent re-check** (`redteam_rigid_indep.py`: networkx VF2 induced-subgraph matching, Lean-exact rigidity in
  which fixed vertices are free; log `rigid_indep.log`):
  - W8 (U from seed 0, root 0): 1 embedding, RIGID.
  - C4 (seed-0 U): rigid at exactly 4 of 9 roots (3, 4, 14, 15), which matches `rigid_small.log`.
  - T8 (`U={0,2,…,14,17,18}`, x = 18): 2 embeddings, the second being `τ∘ι` (the root is τ-fixed). RIGID.
  - cct_L25 (U from seed 0, x = 0): 1 embedding, RIGID.
- `SpanBound`/`TreeSpan` membership of these graphs is still a script fact (r62). For cct_L25, `s₀ = 6` is an upper
  bound (from `TreeSpan 6`), not the least cost. That is fine, because the class is existential.

## 4. Is the class large? Is there a leaf-forced obstruction?

**Generic graphs.** Among generic H1 graphs it is large, at script level. `redteam_bigsep_random.py` (`bigsep_random.log`)
uses random τ-invariant graphs with 2p + f = 18–26. Membership is certified crudely: `s₀ = t = t_T`, and `U` is one
random representative per pair plus extra vertices, with `|U| = n − 2t_T`. Results:
- 130 of 140 samples are certified members;
- all of them have a cyclic MG;
- 49 also meet the leaf's metric clause (diam G ≤ 2 and diam Gᶜ ≤ 2).

These samples are **not** leaf members: the leaf's WF and pair-card clauses were not checked, and generic graphs fail
the WF clause. So largeness says nothing about the leaf.

**Leaf clauses.** No clause forces a rooted, non-orbit-preserving embedding of a pair-covering `G[U]`. These are the
closest signed near-symmetries the leaf supplies:
- **Clauses (f)/(h), the odd-order κ clauses.** For every H1 τ and every non-fixed `u` with `rigidAt(atO u)` and a
  unique `τu`, they give `κ ∈ Aut(G − {u, τu})`. This κ has odd order, commutes with τ, and changes some G-degree
  parity, so it is **not** orbit-preserving.
  - The parity change means `x` or `κx` is MG-adjacent to the pair `{u, τu}`, so `κ` does not extend over `u`.
  - `hcov` forces `U` to meet `{u, τu}`, which blocks these κ. That is a design point worth keeping.
  - **Caution for the "local form" (handoff §5):** if `U` is allowed to avoid a pair, these κ restricted to
    `U ⊆ V − {u, τu}` are exactly non-orbit-preserving embeddings. They break rooted rigidity whenever `κ` fixes the
    root.
- **Clause (d).** Under pair-rigidity with ≥ 2 fixed points, it gives `π ∈ Aut(G − x)` that moves only τ-fixed
  vertices. That is harmless for the Lean `hrig`, which leaves fixed vertices free. But it can make the script's
  stronger check report a false "not rigid".
- **Clause (e).** It gives quotient (unsigned) symmetries only. A lift exists iff the sign defect is a coboundary,
  so no signed embedding follows.
- **The last clause (`pr` child).** For every `s ≠ z` it gives an isomorphism `G − {z, r} ≅ G − {v, s}`, where `r`
  and `v` are chosen by the adversary.
  - The isomorphism is unrooted, and nothing is known about how it treats orbits.
  - Its domain need not contain a prover-chosen `U`, so it gives no obstruction.

Conclusion: the handoff's §4 ("not derivable from the leaf") is confirmed. No obstruction is visible either. The blocker
remains genuinely open, and its G-only negation consumes nothing.

## 5. Verdicts

1. `hypo_profile` and `hypo_rooted_copy` are faithful. The size `k + (|J|+1)·s₀ ≤ n` is right. There is no
   over-quantification. In the prose, "unconditional" drops `TreeSpan t` and `s₀ + t ≤ n`. Any future target must
   stay existential in `s₀`; the ∀-form is false.
2. `exact_tie`, `upset_inversion`, `pins_tie` and `pins_exact_tie` are faithful. The inversion is over induced types
   (kernel plus two-sided adjacency), not over injective homomorphisms.
3. `cut_of_ties`, `big_sep`, `BigSepClass` and `bigsep_reconstructible` are faithful and G-only.
   - Rigidity is non-vacuous when `p ≥ 1`.
   - There is a degenerate, sound branch at `τ = id` that the leaf excludes.
   - The fully pinned regime is not "cheap_cut up to a constant".
   - The scripts test the Lean condition (a stronger one, in fact). The independent VF2 re-check agrees on W8, C4, T8
     and cct_L25.
4. The class is large among generic τ-invariant H1 graphs (script level). That is not evidence about the leaf. No leaf
   clause forces an obstruction. The odd-order κ of clauses (f)/(h) is blocked only by `hcov`, so it threatens the
   local form, not `BigSepClass`.
