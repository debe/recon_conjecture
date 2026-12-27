# r67 SPAN handoff: the spanning cost leaves the range of the tree-letter ties; a test bound on s₀; what is left

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no hole, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
integers. "Sketch" = paper argument. No gate, desk write, git or borg message. `<R>` = this step
id; leaf = `<R>__x__rest__r__r__r__r` (D line). 2026-12-27.

## Verdict

- **No dichotomy of the requested form ("s₀ ≤ f(n), or a structure the leaf excludes") was
  obtained.** Large s₀ yields an indistinguishability statement (a "hard vertex",
  `hard_vertex_of_not_spanBound`), which has the polarity of the negated leaf clauses, not of a
  positive clause the leaf excludes (section 5). No bound on s₀ from the leaf clauses was found.
- **What compiles instead removes s₀ from one range.** `test_trace_tie`: under integral H1 and
  card alignment, a closed walk of the signed matrix whose EVERY position (base included) carries a
  product of tests `∏ (rh P − a)` with tied patterns `P` (rooted trees are always tied) has the
  trace tie as soon as `ℓ + Σ cost < n` (`ℓ` = length, cost of a test = non-root vertices of `P`).
  **No `SpanBound`, no `TreeSpan`, no side condition `s₀ + t ≤ n` occurs.** Earlier ranges:
  `ℓ·s₀ + 1 ≤ n` (r62), `|p| + 2s₀ ≤ n` (r64), `3s₀ + …` (r66), all with an admissible pair.
- **Honest G-only bound on s₀ (item 1):** `treeSpan_of_tests`, `spanBound_of_tests`: if the τ-orbit
  of every vertex is isolated by a list of tests of cost `≤ s − 1`, then `TreeSpan G τ s` /
  `SpanBound G τ s`. This is the Lagrange bound `s₀ ≤ 1 + max_x (isolation cost of x)`; it is
  linear on threshold-like graphs (as it must be) and gives no bound from colour-refinement depth.
- **Consumer (item 3):** `TraceCond`, `TraceClass` (contains `PinClass` and WD),
  `trace_reconstructible`, `RoomTarget67 C := C ⊆ LocalClass ∪ TraceClass`,
  `reconstructible_of_roomTarget67`, `roomTarget67_of_66`. Classes NOT proposed (side-class rule).
- **Reach on the known witnesses (script, section 4): nothing new.** T8: all 6 chordless cycles of
  MG have a certificate in range with trees on ≤ 5 vertices (T8 is also in the r62 cheap range for
  triangles and in WD). W7 (Hadamard `K₄,₄` block): NO test-product certificate in range, even
  with all connected patterns on ≤ 4 vertices; the r62 cheap range reaches its 4-cycles. So
  products of tests are weaker than linear combinations at a pinned position; the two must be
  mixed (section 6). r65 n = 14 witness: no certificate (it is in WD).

**Exact blocker.** `RoomTarget67 LeafD` (leaf ⊆ LocalClass ∪ TraceClass), open; consumer
compiles. The instantiation against the frozen statement file was again not compiled (it needs
the statement module imported into Scratch; I did not attempt it).

## 1. Files, commands

| What | Path |
|---|---|
| Lean (`r66_room.lean` lines 1–6481 verbatim, namespace `Recon.Scratch.R67S`, its `#print` block dropped; additions after `ROUND 67 ADDITIONS`, line 6483) | `lean/Recon/Scratch/<R>/r67_span.lean`; archives `r67_span.lean.txt`, additions alone `r67_additions.lean.txt` |
| compiler output, sha256 | `compile.log` (`build.sh.txt` = assembly script) |
| script (one graph per run) | `iso_cert.py <g6> <npairs> [maxtree] [maxall]`, log `iso_cert.log` |

`cd lean && lake env lean Recon/Scratch/<R>/r67_span.lean` (about 11 s wall, exit 0). Imports:
`Mathlib`, checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag` (as r62–r66).
Whole proofs compile. `Isolates`, `Usable`, `IsoCert`, `TraceTies`, `TraceCond`, `TraceClass`,
`RoomTarget67`, `OrbitKrylov` are definitions; `OrbitKrylov` and `RoomTarget67 C` are Props, NOT
theorems.

## 2. Compiled statements (round-67 part)

Tests. `tcost L = Σ t.1.1` (non-root vertices), `tpoly G L z = ∏ (rh P z − a)` over `(P, a) ∈ L`.
- `wedgeL_rh`, `tcost_cons`, `tpoly_cons`, `tpoly_zero`, `tpoly_ne`, `tpoly_inv`.
- `orth_tpoly`: a vector orthogonal to a wedge-closed family on `≤ s` vertices is orthogonal to
  `rh q · tpoly L` when `q.1 + tcost L + 1 ≤ s`.
- `Isolates G τ L x` (def): no excluded value is attained at `x`; every `y ∉ {x, τ x}` attains one.
- **`anti_of_isolates`** (local): `Isolates G τ L x`, `tcost L + 1 ≤ s` ⇒ every `f` orthogonal to
  the family on `≤ s` vertices has `f (τ x) = -f x`. This is the per-vertex form of `SpanBound`.
- **`treeSpan_of_tests`**, **`spanBound_of_tests`** `(haut) (s) (tests : Fin n → List (PatL × ℤ))
  (hcost : ∀ x, tcost (tests x) + 1 ≤ s) (hiso : ∀ x, Isolates G τ (tests x) x) : SpanBound G τ s`.
- **`hard_vertex_of_not_spanBound`** `(h : ¬ SpanBound G τ s) : ∃ x, ∀ L, tcost L + 1 ≤ s →
  ¬ Isolates G τ L x`.

Trace transport (`hcards : ∀ v, Nonempty (card G v ≃g card (TW G τ Q) v)`).
- `col_signed_pt` (pointwise: on a representative the signed difference is twice the vertex
  difference), `trace_signed` (weighted-trace form of the checked-file `col_signed_of_vertex`),
  `bs_eq_bm`, `bsQ_eq_bm`, `wedge_pair_tie` (Kelly for a one-point union, pairing form).
- **`tree_trace_tie`** `(hn h1 Q hQM hcards) (P₀ P : PatL) (Ps) (htied : ∀ R ∈ P₀ :: P :: Ps, ∀ z,
  rh R (TW G τ Q) z = rh R G z) (hcost : 1 + P₀.1 + ((P :: Ps).map (·.1 + 1)).sum < n) :
  ∑ i, rh P₀ G i * cw (BsQ G τ Q) (letters) i i = ∑ i, rh P₀ G i * cw (Bs G τ) (letters) i i`.
  Proof: Kelly for the cycle with all patterns glued (fewer than `n` vertices), the letters tied,
  `trace_signed`. `tree_trace_tie'` includes the empty word.
- `lt`, `lcost`, `cw_lin`, `lt_nil`, `lt_cons`, `mid_step`, `mid_trace_tie`, `base_trace_tie`
  (multilinear resolution of `rh q · tpoly L` letters into pattern letters, any wedge-closed tied
  family).
- **`test_trace_tie`** `(L₀) (Ls) (h₀ hLs : every test pattern tied) (hcost : 1 + tcost L₀ +
  (Ls.map fun L => tcost L + 1).sum < n) : ∑ i, tpoly G L₀ i * cw (BsQ G τ Q) (Ls.map (tpoly G)) i i
  = ∑ i, tpoly G L₀ i * cw (Bs G τ) (Ls.map (tpoly G)) i i`.
- `Usable G τ P := IsTree P ∨ ∃ s₀ t, SpanBound G τ s₀ ∧ TreeSpan G τ t ∧ s₀ + t ≤ n ∧
  P.1 + 1 + s₀ ≤ n`; **`usable_tied`** (`tree_tie`, `pm_cheap_two`). The size condition is per
  test pattern, not on the total.
- `trace_extend_one`, `trace_extend_base` (trace forms of `tie_extend_one`: one inner position,
  resp. the base, becomes arbitrary when the letter family there has a τ-antisymmetric annihilator).
- **`pin_base_tie`** `(s₀ t hspan htree hst) (Ls) (hLs : usable tests) (hcost : s₀ + (Ls.map fun L
  => tcost L + 1).sum < n) (i) : cw (BsQ G τ Q) (Ls.map (tpoly G)) i i = cw (Bs G τ) (…) i i`:
  pointwise tie, base pinned at the price `s₀` once, inner positions pay only their tests.

G-only forms and classes.
- `cB G τ` (entries of `Bs`), `qQ Q` (sign pattern), `bs_of`, `bsQ_of` (`rfl`), `qQ_sign`,
  `qQ_symm`, `qQ_iff`, `cB_ne`.
- `IsoCert G τ i l` (def): usable test lists `L₀`, `Ls` (`Ls.length = l.length`),
  `1 + tcost L₀ + Σ (tcost L_t + 1) < n`, the product of the polynomials is nonzero along `i, l`,
  and every other pair `(i', l')` of the same length with nonzero signed weight of `i', l', i'`
  has product zero.
- `TraceTies G τ q` (def: conclusion of `test_trace_tie` for all usable test lists in range, for a
  sign pattern `q`); **`hypo_traceTies`** (transport); **`iso_even`** `(hq : TraceTies G τ q)
  (hne : wt (cB G τ) i (l ++ [i]) ≠ 0) (hcert : IsoCert G τ i l) : wt q i (l ++ [i]) = 1`.
- `TraceCond G τ := ∀ Q ⊆ E(MG), (walk-diagonal tie, all lengths) → (WordTies at every admissible
  cost) → TraceTies G τ (qQ Q) → ∃ S, Q = CUTS G τ S`; `TraceClass n G := ∃ τ, H1 G τ ∧
  TraceCond G τ`; `pin_traceCond`, `pin_le_trace`; **`trace_reconstructible`**.
- **`cert_traceCond`**: if every symmetric sign pattern with `q a a = 1` that is even on all
  certified closed sequences has no odd closed sequence of nonzero weight (the certified
  sequences generate), then `TraceCond`. **`traceCond_of_cycles`**: enough that every closed
  sequence of length ≥ 3 without repeated vertex and of nonzero weight (every cycle of MG) has an
  `IsoCert`.
- `RoomTarget67`, **`reconstructible_of_roomTarget67`**, `roomTarget67_of_66`.

## 3. The coordinator's fodder items (F1–F3, local pins)

- **F1 (`admissible_of_free`): typed and reduced, not closed.** `OrbitKrylov` (Prop, NOT a
  theorem): `KrylovBound G (#{x | x ≤ τ x})` for every involutive automorphism. Compiled:
  **`admissible_of_free`** `(hK : OrbitKrylov) (h1 : H1 G τ) (hfree : ∀ x, τ x ≠ x) : ∃ s₀ t,
  SpanBound G τ s₀ ∧ TreeSpan G τ t ∧ s₀ + t ≤ n` (`deg_inv`, `D ≤ m`, `2m ≤ n`). Missing lemma:
  `OrbitKrylov` itself (sketch: `A` restricted to the τ-invariant vectors, Cayley–Hamilton there;
  Mathlib route `LinearMap.aeval_self_charpoly` on the restriction, then `%ₘ`; not attempted).
  Relevance after this round: an admissible pair is no longer needed for tree tests; it still
  decides which non-tree patterns are `Usable` and prices the pinned base in `pin_base_tie`.
- **F2 (s₀(G) = s₀(Gᶜ), no locality bound):** consistent with everything here; not formalised.
  The test bound of section 2 is the algebraic statement that replaces a locality bound.
- **F3 (doubling certificate):** not formalised; it is a certificate, not a bound (as the audit
  says). `spanBound_of_tests` is the other certificate.
- **Local pins:** done in the test-product form (`IsoCert`: a position only has to kill the
  closed sequences that survive the other positions). It does not lower the cost on W7 (section
  4); a pinned position by duality is cheaper there.

## 4. Script (`iso_cert.py`, exact integers; one graph per run; `iso_cert.log`)

Searches, for each chordless cycle `Z` of MG, test lists of least total cost with `Z` the only
surviving closed sequence; range `|Z| + cost < n`.

| graph | n, pairs | tests | result |
|---|---|---|---|
| T8 | 20, 8 | trees ≤ 5 vertices | all 6 chordless cycles (triangles): certificate, cost 3–10 ≤ 16 |
| W7 | 20, 8 | trees ≤ 5 vertices | none of the 36 four-cycles within cost 15 |
| W7 | 20, 8 | + all connected patterns ≤ 4 vertices | none (first cycles checked; run cut at 7 lines) |
| r65 n = 14 witness | 14, 6 | trees ≤ 5 vertices | the 6-cycle: none within cost 7 (every pair has `j ~ τ j`) |

Not shown: that the certified cycles generate in the sense of `cert_traceCond` (for T8 this is
"chordless cycles generate the cycle space", a sketch). `Usable` for the non-tree run on W7 rests
on the script values `s₀ = 4`, `t = 6` of r62. None of the three graphs is a leaf member.

## 5. Large s₀ and the leaf clauses (item 2; sketch)

- `hard_vertex_of_not_spanBound` is the only compiled structure statement: a vertex whose orbit
  no test list of cost `< s` isolates. With `D` degree values the `D − 1` degree tests cost 1 each,
  so a hard vertex at `s > D` has a same-degree companion surviving every further test list of
  cost `< s − D + 1`: many vertices with equal small rooted counts (threshold type, fodder F2).
- Polarity (r64 table): every negated leaf clause asserts the existence of an almost-symmetry or
  the failure of a determination. A hard vertex is again an indistinguishability statement. It is
  not the negation of anything the leaf negates, so no consumer exists; I found none after
  reading the leaf statement (`desk.py status`). The leaf's `¬ walk-degenerate` conjunct only
  gives `p ≥ 2`.
- What large s₀ still costs after this round: only the pinned base of `pin_base_tie` (once), and
  the set of `Usable` non-tree patterns. In the tree-test form it costs nothing; there the price
  is the isolation cost of the cycles. Sketch of the resulting range for a cycle `C` of MG of
  length `ℓ`: `ℓ + γ + Σ_t λ_t < n`, `γ` = cost of an anchor (global among the vertices that
  survive), `λ_t` = cost of separating `c_t` from the other MG-neighbours of `c_{t−1}`
  (`≤ (Δ_MG − 1)·c₂`, `c₂` = least size − 1 of a tree separating two orbits). A leaf graph outside
  `TraceClass` therefore needs, in every generating family, a cycle with `γ + Σ λ_t ≥ n − ℓ`:
  dense MG neighbourhoods of cheaply indistinguishable vertices (W7's `K₄,₄` block is the model).

## 6. Next obligation

1. **Mixed certificates (formal, no new idea).** A pointwise `IsoCert` for `pin_base_tie`: lists
   `Ls` of usable tests, `s₀ + Σ (tcost L_t + 1) < n`, uniqueness only among the `l'` with the SAME
   base `i`; then `iso_even` with `pin_base_tie` in place of `test_trace_tie`, and `TraceCond`
   with that hypothesis added. Inner positions pinned by duality (`trace_extend_one`, cost `s₀`
   each) should be allowed in the same shape; this contains `pin_tie` of r66 and the test form of
   this round, and is what W7 needs (three pins on a 4-cycle; tests alone fail there).
2. **`OrbitKrylov`** (builder task, standard linear algebra) closes F1.
3. **The step that needs an idea is unchanged:** `RoomTarget67 LeafD`. After this round its
   quantitative content is: a generating family of MG cycles whose positions are separable at
   total cost `< n − ℓ` (tests) or with few pins. Neither s₀ nor the separation costs are bounded
   by the leaf clauses, and W7-type blocks defeat tests and ≤ 2 pins simultaneously.
