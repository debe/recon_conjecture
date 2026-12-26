# Round 55, line f2chain: chain-level Borsuk–Ulam / gluing card maps over 𝔽₂ (fields_menu §6.1)

Status: **nothing checked, nothing submitted, no gate or desk command run.** Everything below
is a local compiler artifact (Scratch) or is marked paper. Target of the round: `CutBlocker`
(`r40/handoff.md` Step 3). This line contributes no step towards it.

## Verdict: DEAD (kill test (a), compiled; (b) follows)

The identity the sketch aims at, `Q(Z) = Σ_x σ(defect cycle of f_x on Z̃)`, is a correct
statement, but it is an identity in **arbitrary families of vertex functions**. It holds for
every graph `K` on the same vertex set, every `τ`-equivariant family `f x : V → V` (not card
maps, not homomorphisms, not injective) and every choice of path corrections. So it carries no
information about card maps, hence none about transport, and nothing beyond (or even up to)
Lemma T. The explicit fake is the family `f_x = id` for all x.

Mechanism (three lines). Let `ρ` be the sheet function of the cover `G → G/τ` (`ρ∘τ = ρ + 1`).
The voltage cocycle pulled back to the total space is exact: `π^*σ = δρ`. So for any 1-chain
`w` of `G`, `σ(π_# w) = ⟨ρ, ∂w⟩`, and for a chain map `σ_G(Φ̄ e) = ⟨ρ, ∂Φ₁ ẽ⟩ = ⟨ρ, Φ₀ ∂ẽ⟩`.
Only the **vertex part** `Φ₀` enters, and `Φ₀^T ρ` is again a sheet function as soon as `Φ₀` is
equivariant of odd degree. That is the whole content of `Φ̄^*[σ] = [σ] + [Q]`; the images of
edges under the card maps, their adjacency, and `Q` never enter.

## Compiled (Scratch; exit 0, no `sorry`, no warnings; axioms `propext, Classical.choice, Quot.sound`)

- File: `lean/Recon/Scratch/<R>/r55_f2chain_vacuity.lean` (583 lines, `import Mathlib` only,
  namespace `Recon.Scratch.R55F2`). Copy: `r55_f2chain_vacuity.lean.txt` here.
- Command: `cd lean && borg schedule run --label r55 -- lake env lean Recon/Scratch/<R>/r55_f2chain_vacuity.lean`.
  Output and sha256: `compile.log` here.
- Not gate-shaped (`def`s, docstrings, `#print axioms`). Not a step, not a reduction.

Encoding: vertices `Fin n`; `τ : Fin n ≃ Fin n` with `hinv : ∀ v, τ (τ v) = v`,
`hfree : ∀ v, τ v ≠ v`; 1-chains are `Sym2 (Fin n) → ZMod 2`.
`sheet τ v := if v < τ v then 0 else 1` (0 on `rep = min x (τ x)`, as in `CutBlocker`);
`bd w v := ∑ e, if v ∈ e ∧ ¬ e.IsDiag then w e else 0`;
`vol ρ w := ∑ e, w e * (ρ a + ρ b)` for `e = s(a,b)` (this is `σ(π_# w)`);
`glue0 f v a := ∑ x, if x ≠ v ∧ f x v = a then 1 else 0` (vertex part of `Σ_x (f_x)_#`, zero at
the hole); `glue1 f c e d := (∑ x, if x ∉ e then single (e.map (f x)) d else 0) + c e d`
(edge part plus correction `c`); `rep`, `M`, `twist` copied from `CutBlocker`.

| Declaration | Statement (abridged) |
|---|---|
| `vol_eq_pair_bd` | `vol ρ w = ∑ v, ρ v * bd w v` (π^*σ = δρ) |
| `naturality_vertex_only` | `K` arbitrary, `Φ0`, `Φ1` arbitrary with `bd (Φ1 s(u,v)) = Φ0 u + Φ0 v` on `K`-edges, `Φ0 (τ v) (τ a) = Φ0 v a`, `∑ a, Φ0 v a = 1` ⟹ `∃ γ, (∀ v, γ (τ v) = γ v) ∧ ∀ u v, K.Adj u v → vol (sheet τ) (Φ1 s(u,v)) = (sheet τ u + sheet τ v) + (γ u + γ v)` |
| `cycle_identity` | same hypotheses, `p : K.Walk a b`, `b = a ∨ b = τ a` ⟹ voltages of the image chains along `p` sum to `sheet τ a + sheet τ b` (= σ_K of the projected closed walk) |
| `glue0_equiv`, `glue0_deg`, `glue1_chain` | for an ARBITRARY `f` with `f (τ x) (τ v) = τ (f x v)` and `Even n`, the glued data satisfy the three hypotheses, given corrections with `bd (c s(u,v)) = δ_{f v u} + δ_{f u v}` |
| `sketch_identity_any_family` | the sketch's `Φ = glue` satisfies the naturality identity for every such `f`, every `K`, every such `c` |
| `Q_form_any_family` | with `K = twist G τ Q`, `Q ⊆ (M G τ).edgeSet`, `τ ∈ Aut G`: for every such `f`, `c` there is a τ-invariant `γ` with, on every `K`-edge `uv`, `G.Adj u v'` and `vol (glue1 f c s(u,v)) + (sheet u + sheet v') = [s(rep u, rep v) ∈ Q] + (γ u + γ v)`, `v' := if s(rep u, rep v) ∈ Q then τ v else v`. This is `σ_G(N e) = Q(e) + δγ̄(e)`, `N := Φ̄ + id`: **the first lemma, for arbitrary functions** |
| `twist_edge_voltage` | the edge-level relation `σ_K + σ_G = Q` used above |
| `identity_vacuous` | `G` connected, `K` arbitrary, `f` arbitrary equivariant ⟹ chain data supported on `G.edgeSet` with vertex part `glue0 f` exist and satisfy the identity (no `τ ∈ Aut`, no twist, no card hypothesis) |
| `identity_family_instance`, `glue0_id`, `glue1_id` | the fake `f x v = v`: `Φ0 = id`, the image part of `Φ1` vanishes (multiplicity `n − 2` is even), `Φ1` = corrections only |
| `hole_term_endpoints`, `hole_pair_cancel` | for any function `g`, the voltage of the `g`-image of a walk is `ρ(g a) + ρ(g b)`; the two holes `x, τx` of a pair off the cycle contribute 0 in total, whether or not `f_x` is fibre-preserving there |
| `no_sheet_of_fixed` | `τ x = x → ¬ ∃ ρ, ∀ v, ρ (τ v) = ρ v + 1` |

## Kill tests (task step 1)

(a) **An 𝔽₂ fake exists, in the strongest form.** `identity_vacuous` / `Q_form_any_family`:
the identity holds for arbitrary equivariant function families and arbitrary `K`. Unlike
Prop AV (real fake hypomorphs must be constructed), no construction is needed: the identity is
insensitive to everything but the end points of lifted paths. Sanity rule of the brief
("anything derived from aligned cards must not hold for a non-hypomorphic pair"): the identity
has no alignment hypothesis at all, `K` is arbitrary, so it holds for every non-hypomorphic
pair with a free τ (take `f_x = id`). The round-54 necklace itself has τ-fixed vertices, so the
free-case statement does not literally apply to it; see "Fixed points" below.

(b) **N carries no constraint, in particular none beyond Lemma T.** Paper, short:
- `Φ̄(z) = Σ_{x∈R} π f_x(Z̃ ∖ x) + Σ_{e∈z̃} π c(e)` (R = one hole per pair, Z̃ the full lift).
- For a hole off Z̃, `π f_x(Z̃)` is `π` of a closed 1-cycle of `G`, so `σ` of it is 0 always
  (compiled form: `hole_term_endpoints` + `hole_pair_cancel`). The "defect term" of such a hole
  vanishes identically; it does not detect whether `f_x` moves vertices across orbits on Z̃.
- The holes on Z̃ plus the corrections then sum to `Q(z)` identically (`Q_form_any_family`).
  "Some Z with all defect terms zero" is therefore a restatement of `Q(Z) = 0`.
- `Φ̄_*` on `H₁(D̄)` is not an invariant of the family: changing the corrections by cycles of
  `G` changes it by an arbitrary element of `Hom(H₁(D̄), ker σ)` (`im π_* = ker σ` for connected
  `G`). Its only choice-free part is `σ∘Φ̄_*`, which is `σ + Q` for every family.
- Lemma T uses that one card map is an isomorphism block by block along Z̃. The identity does
  not use the homomorphism property at all, so it does not even recover Lemma T.

(c) **Filter.** The intended failing ingredient was `τ` (a tournament has no involutory
automorphism; a 3-uniform hypergraph has no 1-dimensional complex). After (a) the question is
empty: the compiled identity holds for any vertex set with a free involution and a connected
target graph, hypomorphic or not, so the argument excludes nothing in any setting.

(d) **The derivation itself.**
- Φ exists and is well defined up to the choice of corrections: path corrections need `G`
  connected; τ-equivariant choices are possible on non-inverted edges; on an inner pair edge
  `u–τu` an invariant correction exists because `G` has the same inner edge (paper). The
  compiled statements do not need `Φ₁` equivariant, so this point is moot.
- "Extended by zero at x": `(f_x)_#` kills the vertex x and the edges at x (`glue0`, `glue1`).
- ε-degree `n − 1` is odd for `F = ∅` (`glue0_deg`).
- `Φ̄^*[σ] = [σ] + [Q]` is **right** (`cycle_identity`, `Q_form_any_family`), for every
  equivariant odd-degree chain map.
- **Two corrections to the sketch.** (i) `Φ̄_* = id + N` with N "supported on fibre defects" is
  wrong as stated: a fibre-preserving `f_x` contributes each edge with multiplicity `n − 2 ≡ 0`,
  so the images of the card maps contribute nothing to the main term and `id` comes entirely
  from the corrections (`glue1_id`). (ii) "ML follows if some Z has all defect terms zero"
  needs all holes, which is weaker than Lemma T (one hole), and is circular by (b).

Why this was predictable (paper, one line): both `K` and `G` are 1-dimensional free ℤ₂-complexes
with `w₁ ≠ 0`, `w₁² = 0`; an equivariant map from `K` onto the lift of one σ-odd cycle of `G`
always exists, so no Borsuk–Ulam obstruction is available (this is the remark of fields_menu
§6.2, which already applies to §6.1).

## Fixed points (task step 3)

`F ≠ ∅` breaks the construction at its first step and there is nothing to repair:
- no sheet function exists (`no_sheet_of_fixed`): the cover is branched at a fixed vertex, the
  action on `C_*(G)` is not free, the extension class is not defined on `G/τ`;
- for `|F| = 1`, `n` is odd, so `Σ_x (f_x)_#` has even degree `n − 1` and the naturality
  identity degenerates to `Φ̄^*σ = 0·σ_K` (paper); restricting the sum to holes in the pair part
  restores odd degree on pair vertices, but card maps need not send the pair part to the pair
  part, so the parity of `#{x : f_x(v) ∉ F}` is uncontrolled (paper);
- a ℤ₂-complex with a fixed point receives equivariant maps from everything (constant map), so
  the vacuity of the free case only gets worse.

## Blocker and next obligation

There is no remaining formal blocker on this line: its first lemma compiles, and it compiles
for arbitrary function families, which is the kill. No smaller lemma on this line is missing.

What a successor would have to avoid (paper, for triage): any functional on chains of `G` that
is pulled back from the quotient is exact upstairs and sees only end points. A chain-level
argument can constrain card maps only through a pairing that is **not** of the form `π^*(·)`,
or in a dimension where gluing corrections are not automatic. For higher-dimensional complexes
(clique or Hom complexes) the same pattern is expected: corrections exist exactly in the
connectivity range of the target, where equivariant chain maps exist unconditionally
(UNVERIFIED, obstruction-theory heuristic, not worked out).

Suggested bookkeeping for the coordinator (not done here): mark fields_menu §6.1 and shortlist
item 2 dead with a pointer to this file; candidate kill-list entry "characteristic-class
naturality on the τ-cover of a graph is end-point parity (`π^*σ = δρ`)".

## Literature

No new literature fact is used. Wu–Yang arXiv:2607.19276 and Babson–Kozlov are cited in
fields_menu §6.1 at [abs] level only; nothing here depends on them. Lemma T: `t4.md` §4.2 of
the `…__walk_degenerate` step (paper). Tournament automorphism groups have odd order: standard,
UNVERIFIED here.
