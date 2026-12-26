# r60 colhagos handoff: the smallest inner-coloured instance of the coloured Hagos tie

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = explicit graphs or exact
linear algebra over pattern graphs; no search over n for the conjecture. "Sketch" = paper argument.
No gate, desk write, git or borg message. `<R>` = this step id. 2026-12-26.

## Verdict

1. **The instance as posed (card-aligned, equal degrees, no H1) is false. Compiles.**
   `not_genTriTie`, `not_genInnerTie`. The calibration pair is an *isomorphic* pair: `K8` is `G8`
   (n = 8) with two pseudo-similar vertices exchanged; the hypothesis is exactly the posed one, no
   weakening. So no induction that uses only card alignment and `A = Aᵀ` gives a degree-coloured
   tie for closed 3- or 4-walks. The graph-specific ingredient is H1 through the checked `pm_rows`
   (rows of `A_K − A_G` are τ-antisymmetric).
2. **Under H1 the instance compiles in Kelly's range, not for all n.** `deg_inner_instance_ind`:
   `H1 G τ`, `K` identically card-aligned, `KrylovBound G r`, at most `D` distinct degrees,
   `1 + 3·D + max(r, D) ≤ n` ⊢ the closed 4-walks `v, x, y, z, v` with `deg x = a`, `deg y = c`,
   `deg z = b` are counted alike in `K` and `G` at every `v` (colours literally the degree letters
   of `IsGen`). General forms: `deg_ind_tie` (any nonempty word of degree indicators, length `L`,
   `1 + L·D + max(r, D) ≤ n`), `degword_tie` (degree-power colours). A pure G-colour at an inner
   position is transported here; round 58 reported no mechanism for that.
3. **Mechanism (pairing method, PM), compiles:** `pm_stage1`: for H1 `G` and aligned `K`, the
   rooted homomorphism counts of EVERY pattern on `k` vertices with `k + max(r, D) ≤ n` agree at
   every vertex. Proof: the difference `g` is τ-invariant; its pairings with walk vectors and
   degree powers are global counts of the pattern with a tail or pendant vertices, tied by the
   checked `kelly_hom_count` (`k + j < n`); H1's annihilator form gives `g = 0` (`pm_principle`).
4. **Exact blocker, compiles as an equivalence:** `colHagos_iff_globalTie : ColHagosTarget ↔
   GlobalTieTarget`. The index-wise coloured tie is equivalent to GLOBAL counts of the coloured
   closed walk with a tail of every length (and every number of pendant edges) at the base point:
   homomorphism counts of connected patterns of all sizes. Kelly's lemma gives those on fewer than
   `n` vertices; the rest is open. Stage 1 with path and star decorations cannot give the
   generator words of length 3 that the cut argument needs: H1 forces `r + D − 1 ≥ n/2`, so
   `max(r, D) > n/4`, while three generator letters need `4·max(r, D) + 1 ≤ n` (sketch arithmetic).
   The degree-only instance of item 2 is strictly weaker than those words.
5. **Bounded Kelly double counts do not close (script, exact rank):** the linear system "card
   homomorphism ties + H1 leaf rule" has full rank up to 5 edges and corank 1 at 6 edges. A Hagos
   induction for `tA + sD` fails for a stated reason: deleting `v` changes `D` on all of `N(v)`,
   a diagonal perturbation of rank `deg v`, not rank one.

## 1. Files, commands

| What | Path (Lean under `lean/Recon/Scratch/<R>/`, archive `*.lean.txt` here) |
|---|---|
| kill witness (imports `Recon.Basic`) | `r60_colhagos_kill.lean` |
| main file: graded ceiling, PM, instances, blocker | `r60_colhagos_graded.lean` |
| development copies of two blocks (Mathlib only) | `r60_colhagos_bridge.lean`, `r60_colhagos_ind.lean` |
| compiler output, sha256 | `compile.log` |
| scripts + logs | `pseudo{,2,3}`, `stock`, `homsys{,_run,_check}`, `feedback`, `pm_w2{,b}`, `pm_lift`, `lap_w2`, `bridge_check` (`.py`, `.log`) |

`cd lean && borg schedule run --label r60 -- lake env lean Recon/Scratch/<R>/<file>` (about 10 s).
The main file is, up to the marker `ROUND 60 ADDITIONS`, a verbatim copy of round 58's
`r58_coltie_main.lean` (Scratch modules cannot be imported). Imports: `Mathlib`, and from
`Checked/`: `L_kelly_hom_count`, `L_<R>__x__rest__r__walk_diag` (brings `L_found_matching_twist_normal_form`).

## 2. Compiled statements (proofs, not probes)

Namespace `Recon.Scratch.R60K`: Props `GenTriTie`, `GenInnerTie` (posed form, words
`[deg = a, deg = b]`, `[deg = a, deg = c, deg = b]`); `K8_iso : Nonempty (G8 ≃g K8)`; `cards8`;
**`not_genTriTie`**, **`not_genInnerTie`**. `G8`: triangles `0 2 4`, `3 5 7`, edge `2 7`, tail
`5 1 6`; at vertex `2` the graph `K8` has the closed walk `2,1,6,1,2` with degrees `(2,1,2)`, `G8` none.

Namespace `Recon.Scratch.R60G`, round-60 part:
- `no_bad_of_gen_tie_len`, `ColHagosLen L` (Prop), **`even_of_colHagosLen`**: the tie for the
  generator words of length `L` gives no `Q`-odd closed sequence of length `L + 1` (`L = 3`:
  4-cycles of the matching graph are `Q`-even). Needs all generator letters, not only degrees.
- `KrylovBound G r` (def: `f ⊥ wv G j` for `j < r` implies it for all `j`), **`pm_principle`**,
  `pm_principle_all`, `colHagos_word_iff_global` (one word, tails `j < r`, pendants `m < D`).
- Counting, no reconstruction content: `rh F ρ X x` (rooted count), `pend`, `pendEquiv`,
  `tailPat`, `starPat`, **`tail_bridge`** `(Nat.card ((tailPat F ρ j).1 →g X) : ℤ) = ∑ x, rh F ρ X x
  * wv X j x`, **`star_bridge`** (pendants, `deg ^ m`), `rh2`, `closeEquiv`, `build`,
  **`degword_count`**: `rh (pattern of m :: ms) X x = cw A_X ((m :: ms).map (deg ^ ·)) x x`, the
  pattern (cycle with pendants, `2 + m + ∑ (m_i + 1)` vertices, `degword_size`) independent of `X`.
- **`pm_stage1`** `(hn : 3 ≤ n) G τ (h1 : H1 G τ) K (hcards : ∀ v, Nonempty (card G v ≃g card K v))
  r D (hK : KrylovBound G r) (hD : #degrees ≤ D) F ρ (k + r ≤ n) (k + D ≤ n) : ∀ x, rh F ρ K x =
  rh F ρ G x`; `deg_tie` (equal degrees).
- **`degword_tie`**, `deg_inner_instance` (power colours); `tie_span` (the index-wise tie for
  words of one length is closed under integer spans of the colours), `ind_mem_span` (Lagrange),
  `ind_tie_of_pow_tie`; **`deg_ind_tie`**, **`deg_inner_instance_ind`**.
- `GlobalTieTarget` (Prop, NOT a theorem), `word_tie_of_global_all`, **`colHagos_iff_globalTie`**.

Not compiled: `KrylovBound G r` for `r` = number of main eigenvalues. No graph in the regime of
`deg_inner_instance_ind` was exhibited (W2 is outside: 1 + 18 + 11 > 19; it needs `≥ 2·D + 2` τ-pairs).

## 3. Sketch beyond stage 1 (NOT compiled)

Setting: `G` H1, `K` identically card-aligned; then τ ∈ Aut K and `A_K f = A_G f` for τ-invariant
`f`. Let `M = max(r, D)` and let `s'` be least such that the count vectors of rooted patterns on at
most `s'` vertices span the τ-invariant vectors (G-only; `s' ≤ M` by paths and stars). Walk
vectors and degrees are τ-invariant, so `M ≤ n − p` (`p` = number of τ-pairs): stage 1 always
covers the rooted patterns on at most `p` vertices.
- Stage 2 (t roots). For a connected pattern `F` on `k` vertices with roots `ρ_1..ρ_t` and
  τ-invariant weights `u_i`: `∑_{φ : F → X} ∏ u_i(φ ρ_i)` is the same for `X = K, G` when
  `k + t(s' − 1) ≤ n − 1` and `s' + M ≤ n`. Induction on `t`: C(t) global tie ⟹ P(t) rooted tie
  (pair with the tied spanning vectors, glue the small pattern at the root, apply C(t)) ⟹ C(t+1).
  C(0) is `kelly_hom_count`; the case of paths and stars with `t = 0` is `pm_stage1`.
- With orbit indicators on a cycle (lift identity, `pm_lift.log`): `∏ (B'^{a_i})(x_i, x_{i+1}) =
  ∏ (B^{a_i})(x_i, x_{i+1})` for `∑ a_i + t(s' − 1) ≤ n − 1`. Hence `Q` is even on every cycle
  of the matching graph of length `ℓ ≤ (n − 1)/s'`.
- Candidate G-only class (sketch): H1 ∧ `s' + M ≤ n` ∧ the cycle space of the matching graph is
  generated by cycles of length at most `(n − 1)/s'` (e.g. `s'·(2·diam MG + 1) ≤ n − 1`). Then
  `Q` is a cut. Triangles need `3·s' ≤ n − 1` (paths and stars: `3·M + 1 ≤ n`, compatible with
  `M > n/4`); 4-cycles need `4·s' ≤ n − 1`, which paths and stars never give.
- The task instance by this route: `min(4·s', 3·D + s') ≤ n − 1`.

## 4. Kill tests and calibration (scripts)

- Pseudo-similar pairs (`pseudo*.log`): 12 pairs, n = 8 and 11; plain closed walks and coloured
  2-letter words agree, 3-walk profiles differ in 7, 4-walk profiles in 11. One pair has
  diam G = 2 = diam Gᶜ (n = 11). None is H1, none is a leaf witness; `G8` has diam 5.
- Tournaments (`stock.log`): Stockmeyer pairs of order 5 and 9: scores are not index-wise equal,
  plain closed walks differ from length `n` on, coloured 3- and 4-walks differ. A tournament has
  no involutive automorphism other than the identity, so PM has no instance there.
- W2 (n = 19, diam 2/2, H1 11 = 11; NOT hypomorphic to its twist; `pm_w2*.log`): `r = 11`,
  `D = 6`, `s' = 4`; the 4-point product on the matching 4-cycle `1-5-0-4` is `+1` in W2 and `−1`
  in the twist and is in stage-2 range (`16 ≤ 18`); 15 of the 16 rooted patterns on at most 4
  vertices agree index-wise, rooted `K_4` does not; first separating glued pattern has 7 vertices.
- Linear system (`homsys_run.log`): ranks 1/1, 2/2, 8/8 for 3, 4, 5 edges; 25/26 at 6 edges; 74/94 at 7.

## 5. Exact blocker and next obligations

Blocker (typed): `GlobalTieTarget` for the pairs (word, `j`) whose pattern has at least `n`
vertices. For the 4-cycles of the matching graph: generator words of length 3 when `4·s' ≥ n`,
i.e. graphs whose τ-orbits are not separated by rooted patterns on fewer than about `n/4`
vertices. I have no mechanism for patterns on `n` or more vertices. One lead, UNVERIFIED and not
worked out: Tutte's counts of spanning trees and of disconnected spanning subgraphs (the latter
follow from `kelly_hom_count`: a disconnected pattern is a product) give the Laplacian polynomial,
hence `det(x − D + B^Q) = det(x − D + B)` with `D` the G-degrees: degree colour at every position,
all lengths, but one trace per length. `lap_w2.log`: it separates W2 from its twist (the spanning
tree numbers differ) where the adjacency polynomial does not; the difference starts at 8-edge
forests, inside Kelly's range, so this shows no extra reach. `fields_menu.md` §4(d) lists
Kirchhoff-type data as dead (Hadamard K₄,₄ pair blind); whether that verdict covers `D` = G-degrees
was not checked.

Next fully quantified obligation (stage 2, base of the candidate class; a builder task):
```
theorem pm_stage2 (hn : 3 ≤ n) (G τ) (h1 : H1 G τ) (K) (hcards) (s' : ℕ)
  (hspan : ∀ f : Fin n → ℤ, (∀ k ≤ s', ∀ (P : SimpleGraph (Fin k)) σ, ∑ x, f x * rh P σ G x = 0) →
     ∀ u : Fin n → ℤ, (∀ x, u (τ x) = u x) → ∑ x, f x * u x = 0)
  (htied : ∀ k ≤ s', ∀ (P : SimpleGraph (Fin k)) σ x, rh P σ K x = rh P σ G x)   -- from pm_stage1
  {k} (F : SimpleGraph (Fin k)) (ρu : List (Fin k × (Fin n → ℤ))) (hu : ∀ p ∈ ρu, ∀ x, p.2 (τ x) = p.2 x)
  (hk : k + ρu.length * (s' - 1) + 1 ≤ n) :
  ∑ φ : F →g K, (ρu.map fun p => p.2 (φ p.1)).prod = ∑ φ : F →g G, (ρu.map fun p => p.2 (φ p.1)).prod
```
(statement shape only, not compiled; sums over homomorphisms need a local `Fintype`). It needs
one more bridge of the kind of `pendEquiv`: the one-point union of two patterns. Consumers:
`signed_of_vertex_tw`, `no_bad_of_gen_tie_len`, `cut_of_gen_tie`.

No gate candidate is offered. The compiled regime statements are transport lemmas, not a class;
the class of section 3 is a sketch until stage 2 compiles; whether it lies inside WF is not known.
