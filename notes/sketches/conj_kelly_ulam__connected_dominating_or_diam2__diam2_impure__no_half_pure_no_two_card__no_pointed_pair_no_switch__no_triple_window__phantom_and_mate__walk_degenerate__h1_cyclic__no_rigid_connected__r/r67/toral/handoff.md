# r67 TORAL handoff: walk-blindness of `B² = k·I` blocks made formal, 4-gon cut, weighted hubs

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no hole, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit signed matrix
per run, exact integers. "Sketch" = paper argument. No gate, desk write, git or borg message.
`<R>` = this step id; leaf = `<R>__x__rest__r__r__r__r` (D line). 2026-12-27.

## Verdict per obligation

1. **`walk_blind_of_four_even`: compiles** (G-only), with `blind_pow`, `blind_pow_entry`,
   `blind_pin1`, `blind_pin2`. On a block `W` closed under MG-adjacency with zero diagonal and
   `B² = k·I`, every `Q` even on the 4-cycles of `W` has `(B^Q)² = k·I` on `W`,
   `(B^Q)^α[a, b] = q(a, b)^α · B^α[a, b]`, and the conclusions of `pin1_tie` (all exponents, no
   range) and of `pin2_tie` (all exponents, if `Q` is also even on the triangles of `W`, e.g.
   no triangle). Two extra hypotheses were needed and are stated: zero diagonal (`a ≁ τ a` on the
   block; otherwise the loop terms carry the sign `q(a, b)`, not the 2-path sign) and, for two
   pins, triangle evenness (the all-odd cyclic product is a triangle sign).
2. **`four_gon_cut`: compiles.** `pin3_tie`; `four_even_of_pinTies`: `PinTies` with
   `4 * s₀ + 1 ≤ n` make `Q` even on EVERY 4-cycle of MG. "4-cycles generate" is the Prop
   `FourGen G τ W` in dual form (every 4-even edge set is balanced on `W`); it is a hypothesis,
   not proved in general. One G-only criterion compiles: `fourGen_of_domEdge` (bipartite block
   with a dominating edge: all `K_{m,m}`, so `T₈ = K₄,₄`). Script: the supports of `S₁₄` and
   `S₁₆` have 4-cycle span = cycle space (15/15, 17/17), so of the McKee–Smyth list only
   `T_{2k}`, `k ≥ 5`, is 4-gon blind; no Lean criterion covers `S₁₄`, `S₁₆` yet.
3. **Winding cycle: compiles, by a different mechanism than the one proposed.** Not a rigid
   induced datum but WEIGHTED walk words (`pat_word_tie` already charges each letter its own
   pattern size): `PinTiesW`, `pinTiesW_of_wordTies`, **`whub_cut`** (hubs with weighted signed
   walk counts; `hub_cut` is the case of weights `1`), and the G-only criterion
   **`layered_entry`** / `whub_of_layered`: on a layered twin block (the structure of `T_{2k}`)
   the weighted hub entry along a geodesic is nonzero as soon as the weight of each layer
   SEPARATES the two twin predecessors. `twinSep_of_spanBound`: such weights always exist at
   cost `≤ s₀`. Residual typed: `ToralResidual` (a Prop; nothing claimed).
   Why not the rigid datum (sketch, section 4): rigidity must exclude every embedding into all of
   `G`, and it also needs every twin pair of the cycle separated; the weighted walk only has to
   separate twins, because the walk already confines each position to MG-neighbours.
4. **`toral_cut`: compiles.** Integral H1, card-aligned `G^Q`, `SpanBound s₀`, `TreeSpan t`,
   `s₀ + t ≤ n`, and a block datum on `W` (`FourGen` with `4 * s₀ + 1 ≤ n`, or a weighted hub
   datum) give `Loc G τ Q W`. Global form `block_pinCond`, class `BlockClass ≤ PinClass`
   (`block_le_pin`), so the consumer is unchanged: `RoomTarget66`. `B² = k·I` is not a hypothesis
   of `toral_cut`; it is what `blind_pin1/2` show the round-66 mechanisms cannot see.

**What changes in the blocker.** Obstruction (2) of r66 (Hadamard-type blocks) is no longer a
separate obstruction for the hub mechanism: with weighted letters the entries do not vanish
(compiled criterion for layered twin blocks; script on `T₁₀ … T₂₂`). What remains on a toral block
is a COST inequality, i.e. obstruction (1) again:
`(Σ twin-separation costs along the two hub geodesics) + 3 * s₀ + 1 ≤ n`, about
`(k − 3) · c + 3 * s₀ + 1 ≤ n` for `T_{2k}` with uniform twin cost `c` (`c = 2` when the degrees
of `G` separate the twins; `c ≤ s₀` always; the block itself has `4k ≤ n` vertices).

**Exact blocker (unchanged in kind): `RoomTarget66 LeafD`**, now also reachable through
`RoomTarget67 LeafD` (`roomTarget66_of_67`). Missing: a bound, on leaf graphs, of `s₀` and of the
twin-separation cost of `B² = k·I` blocks against `n`; and for `k ≠ 4` (no classification) a
structural reason for `FourGen` or for a layered twin structure.

## 1. Files, commands

| What | Path |
|---|---|
| Lean (`r66_room.lean` lines 1–6480 verbatim, namespace `Recon.Scratch.R67T`, its `#print` block dropped; additions after `ROUND 67 ADDITIONS`, line 6482) | `lean/Recon/Scratch/<R>/r67_toral.lean`, archive `r67_toral.lean.txt` here |
| compiler output, sha256 | `compile.log` (`build.sh.txt` = assembly script; its parts lived in the session scratchpad) |
| scripts (matrix level, one signed matrix per `k`) | `toral_whub.py` / `.log`, `layered_check.py` / `.log` |

`cd lean && lake env lean Recon/Scratch/<R>/r67_toral.lean` (about 19 s, exit 0). Imports as r66:
`Mathlib`, checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag`. Whole proofs
compile. `qs`, `FourEven`, `FourGen`, `PinTiesW`, `WHub`, `BlockDatum`, `BlockClass`,
`ToralResidual`, `RoomTarget67` are definitions (candidate Props / interfaces), not theorems.

## 2. Compiled statements (round-67 part)

`qs Q a b` = the edge sign (`-1` on `Q`); `bsQ_eq : BsQ G τ Q a b = qs Q a b * Bs G τ a b`.
Block hypotheses used below: `hW : ∀ a ∈ W, ∀ c, (MG G τ).Adj a c → c ∈ W`,
`hdiag : ∀ a ∈ W, Bs G τ a a = 0`,
`hsq : ∀ a ∈ W, ∀ b ∈ W, (Bs G τ ^ 2) a b = if a = b then k else 0`.

Blindness (G-only, no range, no H1).
- `FourEven G τ Q W` := for all `a c b c' ∈ W`, `a ≠ b`, `c ≠ c'`, MG-adjacent in a 4-cycle:
  `qs Q a c * qs Q c b * qs Q b c' * qs Q c' a = 1`. `fourEven_of_cycles`: implied by the walk
  form (`p.IsCycle → p.length = 4 → support ⊆ W → dp … p = 1`, as in `cut_iff_cycles_even`).
- `sq_twist_diag`, `sq_twist_off` (abstract integer matrices).
- **`walk_blind_of_four_even`** `(hW hdiag hsq) (h4 : FourEven G τ Q W) :
  ∀ a ∈ W, ∀ b ∈ W, (BsQ G τ Q ^ 2) a b = if a = b then k else 0`.
- `row_pow_of_sq`, `sq_row_of_block`, **`blind_pow`** (rows of `B^(2m)`, `(B^Q)^(2m)`: `k^m·e_a`;
  rows of the odd powers: `k^m · B`, `k^m · q ∘ B`), `blind_pow_entry :
  (BsQ G τ Q ^ α) a b = qs Q a b ^ α * (Bs G τ ^ α) a b` for `a ∈ W`.
- **`blind_pin1`** `(hτ haut hW hdiag hsq h4) (i ∈ W) (α β) (j) : (BsQ ^ α) i j * (BsQ ^ β) j i =
  (Bs ^ α) i j * (Bs ^ β) j i`.
- **`blind_pin2`** the same for `(BsQ ^ α) i j * ((BsQ ^ β) j l * (BsQ ^ γ) l i)`, `i j l ∈ W`,
  under `htri : qs Q i j * qs Q j l * qs Q l i * (B i j * B j l * B l i) = B i j * B j l * B l i`.

4-gons.
- **`pin3_tie`** `(hp : PinTies G τ Q s₀) (a b c d) (hcost : a + b + c + d + 1 + 4 * s₀ ≤ n)
  (i j k l)`: the cyclic product of four entries of powers.
- **`four_even_of_pinTies`** `(hτ haut) (hp : PinTies G τ Q s₀) (h4s : 4 * s₀ + 1 ≤ n) (W) :
  FourEven G τ Q W`.
- `FourGen G τ W := ∀ Q ⊆ E(MG), FourEven G τ Q W → Loc G τ Q W`.
- **`four_gon_cut`** `(hτ haut hQM) (hp : PinTies G τ Q s₀) (h4s) (W) (hgen : FourGen G τ W) :
  Loc G τ Q W`.
- **`fourGen_of_domEdge`** `(side : Fin n → Prop) (x₀ y₀ ∈ W) (h₀ : (MG G τ).Adj x₀ y₀)
  (hbip : ∀ x ∈ W, ∀ y ∈ W, Adj x y → (side x ↔ ¬ side y)) (hdomx : ∀ x ∈ W, side x → Adj x y₀)
  (hdomy : ∀ y ∈ W, ¬ side y → Adj y x₀) : FourGen G τ W`.

Weighted hubs.
- `tie_extend_shapeW`, `adm_listW`; shapes are `List (Option ℕ)`: `none` = pinned (cost `s₀`),
  `some c` = letter in `PatCol G c` (cost `c`).
- `PinTiesW G τ Q s₀ := ∀ sh, 1 + (sh.map (·.getD s₀)).sum + s₀ ≤ n → ∀ xs, Forall₂ (fun o x =>
  ∀ c, o = some c → x ∈ PatCol G c) sh xs → ∀ i, cw (BsQ G τ Q) xs i i = cw (Bs G τ) xs i i`.
- **`pinTiesW_of_wordTies`** `(hτ) (hspan : SpanBound G τ s₀) (hw : WordTies G τ Q s₀) :
  PinTiesW G τ Q s₀`.
- `cw_transpose`, `cw_reverse_apply` (symmetric `M`: reversed word = transpose).
- **`whub_cut`** `(hτ haut) (hp : PinTiesW G τ Q s₀) (W) (h : Fin n → Fin n)
  (u : Fin n → List (Fin n → ℤ)) (cs : Fin n → List ℕ)
  (hu : ∀ j ∈ W, Forall₂ (fun c x => x ∈ PatCol G c) (cs j) (u j))
  (hhub : ∀ j ∈ W, ∀ k ∈ W, (MG G τ).Adj j k → h j = h k ∧ cw (Bs G τ) (u j) (h j) j ≠ 0 ∧
    2 * (cs j).sum + 1 + 2 * s₀ ≤ n ∧ (cs j).sum + (cs k).sum + 1 + 3 * s₀ ≤ n) : Loc G τ Q W`.
  The hypothesis on `G` does not mention `Q`.
- `twin_entry`, **`twin_step`** `(honly : ∀ c, cw B u h c * B c b ≠ 0 → c = c₁ ∨ c = c₂)
  (h0 : cw B (u ++ [fun _ => 1]) h b = 0) : cw B (u ++ [g]) h b =
  cw B u h c₁ * B c₁ b * (g c₁ - g c₂)`.
- `cw_support`, **`layered_entry`** `(B) (h) (d : Fin n → ℕ) (gs : ℕ → Fin n → ℤ) (A) (p₁ p₂)
  (hd0 : d h = 0) (hlip : ∀ x y, B x y ≠ 0 → d y ≤ d x + 1)
  (hsq : ∀ a b, d b = d a + 2 → (B ^ 2) a b = 0) (hA0 : ∀ b ∈ A, 1 ≤ d b)
  (hbase : ∀ b ∈ A, d b = 1 → B h b ≠ 0)
  (htw : ∀ b ∈ A, 2 ≤ d b → p₁ b ∈ A ∧ p₁ b ≠ p₂ b ∧ d (p₁ b) + 1 = d b ∧ B (p₁ b) b ≠ 0 ∧
    gs (d b - 2) (p₁ b) ≠ gs (d b - 2) (p₂ b) ∧
    ∀ c, B c b ≠ 0 → d c + 1 = d b → c = p₁ b ∨ c = p₂ b) :
  ∀ b ∈ A, cw B ((List.range (d b - 1)).map gs) h b ≠ 0`.
- **`whub_of_layered`**: the same hypotheses for `B = Bs G τ`, `gs s ∈ PatCol G (cost s)`,
  exceptional vertices `W \ A` with their own nonvanishing words, ranges ⇒ `WHub G τ s₀ W`.
- **`twinSep_of_spanBound`** `(hspan : SpanBound G τ s₀) (x y) (hxy : y ≠ x) (hτxy : y ≠ τ x) :
  ∃ g ∈ PatCol G s₀, g x ≠ g y`.

Blocks and classes.
- `support_of_closed`, **`cut_of_closed_loc`** (every vertex in a closed block with `Loc` ⇒ cut).
- `WHub G τ s₀ W` (the datum of `whub_cut`), `BlockDatum G τ s₀ W := (4 * s₀ + 1 ≤ n ∧
  FourGen G τ W) ∨ WHub G τ s₀ W`.
- **`block_cut`** `(hτ haut hQM) (hspan : SpanBound G τ s₀) (hw : WordTies G τ Q s₀) (W)
  (hW : BlockDatum G τ s₀ W) : Loc G τ Q W`.
- **`toral_cut`** `(hn : 3 ≤ n) (h1 : H1 G τ) (Q) (hQM) (hcards : ∀ v, Nonempty (Recon.card G v ≃g
  Recon.card (TW G τ Q) v)) (s₀ t) (hspan) (htree) (hst : s₀ + t ≤ n) (W)
  (hW : BlockDatum G τ s₀ W) : Loc G τ Q W`.
- `block_pinCond`, `BlockClass`, **`block_le_pin : BlockClass n G → PinClass n G`**,
  `block_reconstructible` (NOT proposed, side-class rule), `hub_le_block` (`HubClass ≤ BlockClass`).
- `ToralResidual G τ s₀ W k` (closed, zero diagonal, `B² = k·I`, no block datum), `RoomTarget67 C
  := ∀ n G, C n G → LocalClass n G ∨ BlockClass n G`, `roomTarget66_of_67`.

## 3. Scripts (matrix level; NOT graph witnesses, so no leaf-clause check applies)

`T_{2k}`: layers `{v_i, w_i}`, `i ∈ ℤ/k`, complete bipartite between consecutive layers, layer
block `u vᵀ`, `u = (1, 1)`, `v = (1, −1)` (derived from `M_i M_{i+1} = 0`; McKee–Smyth's figure
was not re-read: UNVERIFIED that this is their signing, but `B² = 4I` is checked).
- `toral_whub.log`, `k = 5 … 11`: `B² = 4I`; `Q` = the four edges between layers 0 and 1 is
  4-even, odd on the winding cycle, `(B^Q)² = 4I`; ≤ 2-pin products agree (exponents ≤ 4);
  4-cycles + ONE winding cycle span the cycle space; with unit weights all hub entries at
  distance ≥ 2 vanish; with weights separating the twins all hub entries are nonzero and equal
  `± ∏ (g(v_s) − g(w_s))`; the weighted two-pin tie at the antipodal edge fails for this `Q`
  (so it detects the winding class). Weighted letters on the antipodal triangle: `k − 3`.
- `layered_check.log`, `k = 5 … 11`: the hypotheses of `layered_entry` hold literally on `T_{2k}`
  (`d` = cyclic layer distance, `d(w₀) = 2`), with exceptional vertices `v₀`, `w₀` and, for even
  `k`, the antipodal layer. Supports of `S₁₄` (biplane incidence; identification UNVERIFIED) and
  `S₁₆` (4-cube): 4-cycle span = cycle dimension.
The weights in the scripts are arbitrary integers; in `whub_cut` they must be rooted pattern
counts of `G` (`PatCol G c`), e.g. the degree (`c = 2`).

## 4. Sketches (NOT compiled)

- Rigid data on a winding cycle: the lifts of the `2^k` cycles `x_0 … x_{k−1}`, `x_i ∈ {v_i, w_i}`,
  with the same holonomy are isomorphic induced subgraphs unless the rest of `G` separates
  `v_i` from `w_i`; so a datum rigid over the cycle needs each twin pair separated by its own
  vertices AND separation from every other vertex of `G` (`RigidOn` quantifies over all maps
  into `G`). One symmetry-breaking outside vertex is not enough for `RigidOn`; it is enough,
  layer by layer, for `layered_entry`.
- `WHub` always holds without the range conditions on a connected block (letters of cost `s₀`
  along a geodesic; multilinearity in the letters and `SpanBound`). So after `whub_cut` the only
  obstruction to `PinClass` is cost against `n`: obstruction (2) is absorbed into (1).
- Cost on `T_{2k}`, hub `v₀`, `k` odd: `(k − 3) · c + 3 * s₀ + 1 ≤ n` on the antipodal edge,
  `2 · ((k − 1)/2 − 1) · c + 2 * s₀ + 1 ≤ n` for one pin; the hub twin `w₀` needs the word `[g]`
  with `g(v₁) + g(w₁) ≠ g(v₋₁) + g(w₋₁)` or another word.

## 5. Not done

- `FourGen` for `S₁₄`, `S₁₆` (script only) and any criterion beyond a dominating edge.
- No graph `G` with a `T_{2k}` block, `k ≥ 5`, was constructed; whether leaf graphs can carry one
  is unknown. W7's block is `T₈` (r66), covered by `four_gon_cut` in the range `4 * s₀ + 1 ≤ n`
  (`s₀ = 4`, `n = 20`: 17 ≤ 20, script value of r66).
- The bridge from `RoomTarget66 LeafD` to the frozen leaf statement (r66 §6) was not attempted.

## 6. Next obligation

For the leaf's `G`, `τ`: bound the weighted-hub cost against `n`. Fully quantified missing
statement (G-only): for every closed block `W` of MG of a leaf graph there are `s₀, t` with
`SpanBound G τ s₀`, `TreeSpan G τ t`, `s₀ + t ≤ n` and `BlockDatum G τ s₀ W`; i.e.
`RoomTarget67 LeafD`. The first concrete sub-step that needs no new idea: a local-pin version
of `pin3_tie` (weights instead of the three pins) to lower `4 * s₀ + 1` on 4-gon blocks; the
step that needs an idea is unchanged: a bound on `s₀` (and on twin-separation cost) for D2
integral-H1 graphs.
