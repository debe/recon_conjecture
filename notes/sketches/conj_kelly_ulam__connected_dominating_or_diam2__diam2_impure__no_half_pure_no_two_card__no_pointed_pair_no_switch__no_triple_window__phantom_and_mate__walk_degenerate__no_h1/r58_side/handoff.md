# r58_side: a G-only side family of the no-H1 leaves, closed by one filled card map

Status: **sketch-level Lean artifact. Compiles locally; nothing is checked, nothing submitted.**
No `gate.py`, no desk write, no git, no borg messaging was run. 2026-12-26.

`<D>` = this directory's step id (D-noH1), `<E>` = its dominating-edge twin (E-noH1); both `frozen`.
Paper sources read: r35 `double_coset/notebook.md` Claims 1, 2, 7, 8, Theorem 8′; r37
`profile_marking/notebook.md` Claim 3, Theorems N, R, K; r38 `orbitals/notebook.md` §2, O3.

## Files

| File | What |
|---|---|
| `lean/Recon/Scratch/<D>/r58_side.lean` (= `r58_side.lean.txt`, 756 lines) | development file, namespace `Recon.Scratch.R58` |
| `lean/Recon/Scratch/<D>/r58_side_gate_test_{A,B}_{D,E}.lean` | gate-shaped L candidate + MOCK child statement def |
| `L_candidate_{A,B}_{D,E}.lean.txt` | gate-shaped L-files (A = gap-rigid, B = marked pair-rigid; D/E = leaf line) |
| `R_candidate_{A,B}_{D,E}.lean.txt`, `reduction_draft_{A,B}_{D,E}.json.txt` | R-file and bundle drafts, NOT submitted |
| `child_gap_rigid.statement.txt`, `child_pair_rigid.statement.txt`, `child_rest_{A,B}_{D,E}.statement.txt` | exact child Prop texts |
| `aux_plain_pair_rigid.statement.txt`, `aux_paper_o3a.pred.txt` | the degree-free corollary and the paper family (not children) |
| `body_A.lean.txt`, `body_B.lean.txt`, `incl.lean.txt`, `gen.py.txt` | single source of the namespace bodies and the generator |
| `witness.py`, `evalw.py`, `witness.log` | two script-checked witnesses (evidence only) |
| `compile.log` | commands, outputs, sha256 |

Compile: `cd lean && borg schedule run --label r58 -- lake env lean Recon/Scratch/<D>/r58_side.lean`
→ exit 0, 0 errors, 0 warnings, no `sorry`; 19 `#print axioms` lines, all within
`[propext, Classical.choice, Quot.sound]`. The four gate-test files: exit 0, 0 errors (2 naming-linter
warnings each on `__` names). Imports: Mathlib; checked modules `L_kelly_edge_count`,
`L_kelly_card_edges_add_degree`, `L_…diam2_impure__no_half_pure_no_two_card__pointed_pair_symmetric`
(helpers `extE`, `extE_a`, `extE_adj`, `deg_extE`, `deg_T0`, `ncard_sum`); the two leaf statement modules.

## Paper check (short)

r35 Theorem 8′ (gap + `J = G − x − y` card-rigid at `z`) and r38 O3(a) composed with r37 Theorem R are
complete, but the route through the marked-deck statement is not needed. The direct argument is: fill the
card map `φ_z : G − z → H − σz` with `z ↦ σz`; it is an isomorphism `G → H` as soon as it respects
adjacency to `z`. On vertices of the special degree this is the degree count; on the rest it is the
rigidity, applied to `φ_s⁻¹ ∘ φ_z` for a second card `s`. Two things came out of formalising it:

1. **The repeated card `G − x ≅ G − y` is not used** for the plain form (Theorem 8′). It is used only to
   turn a card map carrying `C = N(y)` to `A = N(x)` into a colour-preserving one, which is what O3(a)'s
   hypothesis speaks about (`paperO3a_sub_gapRigid`, compiled).
2. **The degree gap is not needed either.** It only supplies premises that weaken the rigidity hypothesis.
   The last bit `z ~ r` (r = the vertex sent to `σs`) comes from `deg_H(σz) = deg_G(z)`.

## The side-family Props (G-only: no deck, no second graph)

`deg v` = `(G.neighborSet v).ncard`. A degree value is *isolated* if no vertex has degree one more or one
less. Full one-line texts are in the `child_*.statement.txt` files.

- **A, `gap_rigid`** (what the brief asked for, minus the repeated card):
  `∃ x y z`, distinct, `deg x = deg y`, no other `w` with `deg w ∈ {deg x − 1, deg x, deg x + 1}`, and
  `∀ v ∉ {x,y}, ∀ f : G.induce {x,y,z}ᶜ ≃g G.induce {x,y,v}ᶜ`,
  `((∀ w, y ~ f w ↔ y ~ w) ∨ (∀ w, x ~ f w ↔ y ~ w)) → ∀ w, v ~ f w ↔ z ~ w`.
- **B, `pair_rigid`** = target form ∨ source form of *marked pair-card rigidity*. Target form:
  `∃ s z, s ≠ z ∧ ∀ r v, r ≠ z → v ≠ s → (z ~ r → deg r = deg s ∨ deg r = deg s + 1) →`
  `(¬ z ~ r → deg r = deg s ∨ deg r + 1 = deg s) → ∀ f : G.induce {z,r}ᶜ ≃g G.induce {v,s}ᶜ,`
  `(∀ w, isolated (deg w) → deg (f w) = deg w) → ∀ w, ¬ isolated (deg w) → (v ~ f w ↔ z ~ w)`.
  Source form: the same body under `∃ r z, r ≠ z ∧ ∀ s v, s ≠ z → v ≠ s → …`.
- **Plain pair-card rigidity** (corollary, inside B's target form, no degrees):
  `∃ s z, s ≠ z ∧ ∀ r v, r ≠ z → v ≠ s → ∀ f : G.induce {z,r}ᶜ ≃g G.induce {v,s}ᶜ, ∀ w, v ~ f w ↔ z ~ w`.

Inclusions, all compiled: paper family (repeated card ∧ gap ∧ `(J; C)` card-rigid at `z`) ⊆ A ⊆ B.

## What compiles (all full proofs; no statement-only items except the sibling Props)

- `key` (no deck): the core step of A for `{s, t} = {x, y}`.
- **`gapRigid_reconstructible : Recon.ClassReconstructible (fun n G => A)`**.
- `coreIso` (no deck): `p` an isomorphism off `z`, `q` off `s`, `p r = q s`, `p z = q v` ⇒
  `q⁻¹ ∘ p` restricts to `G.induce {z,r}ᶜ ≃g G.induce {v,s}ᶜ`.
- `mainB`: `G`, `H` hypomorphic through `σ`, `φ`; `s ≠ z`; `extE (φ z) r = σ s`; rigidity for that
  `(z, s, r)` ⇒ `Nonempty (G ≃g H)`. Contains the degree window, the isolated-degree marking (both
  directions through a card map) and the count at `z`.
- **`mprS_reconstructible`**, **`mprR_reconstructible`** : `Recon.ClassReconstructible` of the target form
  and of the source form. **`pairRigid_reconstructible`** : the degree-free corollary.
- `gapRigid_sub_mprR : A → (source form of B)`, `paperO3a_sub_gapRigid : paper family → A`.
- `S_gap_rigid`, `S_pair_rigid` (inline child texts) with `gap_rigid_closed`, `pair_rigid_closed`.
- Reduction shapes `reduction_{A,B}_{D,E} : S_side → ChildRest → Recon.Statements.S_<leaf>`;
  `restB_of_restA_{D,E} : ChildRestA → ChildRestB`; `leaf_{D,E}_of_restB`.
- **Statement-only (open candidate Props, NOT theorems):** `ChildRestA_{D,E}`, `ChildRestB_{D,E}` =
  `Recon.ClassReconstructible (fun n G => (<leaf body, verbatim>) ∧ ¬ <side family>)`.

## Gate-shaped candidates (not submitted)

| Option | side child | sibling child | id lengths D / E (cap 236) | sibling statement chars (cap 32000) |
|---|---|---|---|---|
| A | `<leaf>__gap_rigid` | `<leaf>__no_gap_rigid` | 184, 187 / 194, 197 | 10151 / 10179 |
| B (recommended) | `<leaf>__pair_rigid` | `<leaf>__no_pair_rigid` | 185, 188 / 195, 198 | 11148 / 11176 |

`gen.py` ran the gate's `FORBIDDEN_RE` and `shape_check` (imported read-only) on the four L texts: pass.
The L-files import only Mathlib, three checked modules and the child statement module. The E child has
the D child's Prop (self-contained copy). `restB_of_restA_*`: B leaves no more than A.

## What the sibling gains

`¬ B` is a usable hypothesis, G-only: **for every ordered pair `s ≠ z` there are `r ≠ z`, `v ≠ s` in the
degree window and an isomorphism `G − {z,r} → G − {v,s}` preserving isolated degrees that does not carry
`N(z)` to `N(v)` at some vertex of non-isolated degree** (and the same in source form). So every ordered
pair of a sibling member lies in a 2-card coincidence that does not lift to a card isomorphism
`G − r → G − s`. This is the object rounds 45–47 kept meeting, now as a clause.

## Does the leaf make the side family empty?

Not decided. No member of D-noH1 is known at all (round 44), so strictness of the split on the literal
leaf family cannot be exhibited. What can be said:

- **Witnesses (script, evidence only, `witness.log`).** `I_NtmP]ug` (n = 10, asymmetric): both diameters
  2, no integral-H1 involution, in A at 11 triples (e.g. `(x,y,z) = (2,7,0)`) and plainly pair-rigid at 53
  of 90 pairs. `H^ooXKN` (n = 9): both diameters 2, no integral-H1 involution, plainly pair-rigid at 22 of
  72 pairs. So A and B meet the plain family "diameter ≤ 2 both ways ∧ no integral-H1 involution" that
  round 42 relates the leaf to. **Neither is a leaf member**: the round-44 evaluator (`eval_leaf.py`,
  evidence only, its clause transcriptions only partly reviewed) puts both in the sibling families P,
  GLUE, D, PP, TW, PH, BS4, WR (and CR1 resp. SW).
- **`two_card` clause (GLUE), paper remark, not compiled.** Plain pair-rigidity at `(s, z)` with
  `r = s, v = z` says every automorphism of `G − z − s` preserves `N(z)`; then the factorisation half of
  the clause holds at `(u, v) = (z, s)` with `h = id`. So a leaf member that is plainly pair-rigid at
  `(s, z)` has a second induced copy of `G − z − s`. No contradiction follows.
- **`half_pure` clause (P), paper remark, not compiled.** If `z` has a unique degree, the clause gives an
  impure coincidence `G − z − b ≅ G − z − b′`; plain pair-rigidity at `(s, z)` forces `b, b′ ≠ s`. The
  sub-family "rigid at `(s, z)` for all `s`, `z` of unique degree" is disjoint from the leaf; the `∃ s`
  family is not excluded.
- No other clause mentions pair-card isomorphisms through a prescribed pair. The diameter clauses and the
  no-H1 clause do not exclude the family (witnesses).

## Where the argument fails elsewhere (sanity)

- Tournaments: `deg_H(σ v) = deg_G(v)` needs "the card at `v` has `|E| − deg v` edges"; every tournament
  card loses `n − 1` arcs, so the count at `z` and the isolated-degree marking both go.
- 3-uniform hypergraphs: what is missing at `z` is its link, not one bit per vertex.
- Infinite graphs: the count at `z` needs finite degrees and `|E|`.

## Limits (honest)

- The family is of Kocay / Bollobás type ("one card map extends"). It does not touch the case where every
  pair has a non-lifting coincidence, which is where the leaf's known difficulty sits.
- Once the side child is checked, the sibling statement is logically equivalent to the leaf; the gain is
  the extra hypothesis `¬ B`, not a smaller proposition.
- `S_gap_rigid`, `S_pair_rigid` are candidate child texts: no fidelity review, no approval.

## Next obligation (one)

Submit option B as a reduction of `<D>` and `<E>` (bundle drafts above; `gate.py check-reduction --dry`
first), then `gate.py check` the two L candidates. If a larger side family is wanted before that, the one
cheap enlargement is a further premise that holds for `f = φ_s⁻¹ ∘ φ_z` and may be added to the marking
in `mainB`: the virtual degree sequence. Fully quantified, for the fixed `z, s, r, v, f` of the body:

`∀ k : ℕ, {w : ({z, r}ᶜ : Set (Fin n)) | (deg w.1 = k ∧ (G.Adj v (f w).1 ↔ G.Adj z w.1)) ∨`
`(deg w.1 = k + 1 ∧ G.Adj z w.1 ∧ ¬ G.Adj v (f w).1) ∨ (deg w.1 + 1 = k ∧ ¬ G.Adj z w.1 ∧ G.Adj v (f w).1)}.ncard`
`+ {u : Fin n | u = s ∧ deg s = k}.ncard = {w : Fin n | w ≠ z ∧ deg w = k}.ncard`.

Not compiled; paper reason: `deg_H(φ_z w) = deg_G(w) − [w ~ z] + [f w ~ v]` and equal degree sequences.
