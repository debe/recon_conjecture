# Round 84, line TWIN: handoff

**Nothing here is checked.** Four Scratch drafts compile locally; the rest is script output on
explicit graphs or paper derivation, labelled [local], [script], [derived]. No gate, desk-write,
git or borg action; no tracked file edited. Starts from `deep/arf_card_sums/notebook.md`
Sitting 4 (C4.4 to C4.10, O4.1), `deep/endpoint_theta/` (round 23), the `b2_ring_r27d1` draft
(rounds 25 to 27) and MARKING's frame substitution (`r84/marking.md`); none of that is redone.

Notation: pairs I, fixed F, N = |I| + |F| orbits, n = 2|I| + |F|; Ā the N×N quotient matrix;
𝒫_k the span of rooted tree hom counts with at most k edges; ring R(2,2;e,f) with twin pairs
A, C; ℓ = 4 + e + f; κ = first walk length separating a twin pair, k = first tree depth
(κ ≥ k); d = N − κ.

## Answers

| | Answer | Status |
|---|---|---|
| A | **No**, for every argument that sees only G. Diameter 2 does not contradict a thin filtration with H1: a module keeps its filtration and its twin depths, and both substitutions (C₅ host, MARKING's frame) put any core inside a D2H1 graph. | [local] `treeFilt_module`, `thin_bound_module`; [script] witnesses |
| A, frame | A framed core satisfies the C4.9 dimension bound iff the core does (|F| and the bound both move by 8). But a framed graph is never a non-trivial twist pair on the full deck: **one card at frame vertex 5 gives K ≅ G**. | [local] `frame_card_twist` |
| B | Not reached. E leaf: the same substitution with a 3-vertex host. Rank ≥ 4 (O4.3) untouched. | [script] one witness |
| C | Witnesses W1(m), W2(m) (prime), G16h, sub(·). Surviving inequality: `p + q + range + 3 ≤ n ≤ e + f + 4 + p + q`, at every walk rank. | [script], [local] |
| D | LA core of C4.10(e) compiled (`ring_core`), without the r = N / r = N − 1 split. The three hom identities re-checked by own code. No gap found. | [local], [script] |
| F ≠ ∅ | "Every G − f merges a twin pair" is compatible with H1 on the G side (explicit family), and costs: **G − f has at most N − 1 − κ stable classes**, so at most |F| + ℓ − 2 in a ring pair. | [local] `merged_count`; reading [derived]; [script] tight |

Where diameter 2 can still enter: not through the filtration of G and not through cards at
moved vertices (MARKING, `profileDead_moved_iff`), only through cards at fixed vertices and
only in graphs where the twins' module closure is everything.

## 1. Lean artifacts

Compile: `cd lean && lake env lean Recon/Scratch/r84_twin/<file>.lean`. All four: exit 0,
0 errors, no `sorry`, every theorem below on `[propext, Classical.choice, Quot.sound]`.
Log with hashes: `r84/twin/compile.log`. Scratch is gitignored; copies and rebuild scripts are
in `r84/twin/`.

### 1.1 `la.lean` (397 lines, `import Mathlib` only) [local, proofs compile]

```lean
theorem krylov_count [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] E)
    (hdef : ∀ v, B v v = 0 → v = 0) (hsymm : ∀ u v, B u v = B v u)
    (hL : ∀ u v, B (L u) v = B u (L v))
    (w x y : E) (κx κy : ℕ)
    (hx0 : ∀ k < κx, B x ((L ^ k) w) = 0) (hx1 : B x ((L ^ κx) w) ≠ 0)
    (hy0 : ∀ k < κy, B y ((L ^ k) w) = 0) (hy1 : B y ((L ^ κy) w) ≠ 0)
    (a b c : ℕ) (hac : a + c ≤ κx + 1) (hbc : b + c ≤ κy + 1)
    (hmom : ∀ m, m + 2 ≤ a + b → B x ((L ^ m) y) = 0) :
    a + b + c ≤ Module.finrank ℝ E
theorem depth_lt_finrank … : κx + 1 ≤ Module.finrank ℝ E
theorem moment_window … (hmom : ∀ m ≤ m₀, B x ((L ^ m) y) = 0)
    (hN : Module.finrank ℝ E ≤ κx + κy + 1) : κx + κy + m₀ + 3 ≤ 2 * Module.finrank ℝ E
theorem ring_core … (hmom : ∀ m ≤ 2, B x ((L ^ m) y) = 0) (h3 : 3 ≤ Module.finrank ℝ E)
    (hbud : 2 * Module.finrank ℝ E ≤ κx + κy + 4) : False
theorem merged_count [FiniteDimensional ℝ E] (B) (L)
    (hdef : ∀ v, B v v = 0 → v = 0) (hL : ∀ u v, B (L u) v = B u (L v))
    (W : Submodule ℝ E) (x b : E) (κ : ℕ)
    (hW : ∀ w ∈ W, ∀ j, B ((L ^ j) x) w = 0)
    (hb0 : ∀ j < κ, B x ((L ^ j) b) = 0) (hb1 : B x ((L ^ κ) b) ≠ 0) :
    Module.finrank ℝ W + (κ + 1) ≤ Module.finrank ℝ E
theorem moment_window_matrix / ring_core_matrix   -- for M : Matrix Ω Ω ℝ, weights μ > 0,
                                                  -- μ o * M o o' = μ o' * M o' o
```

Reading: w = all-ones, x = δ_A, y = δ_C, L = Ā, B = Σ|o| f g. `krylov_count`: the vectors
L^i x (i < a), L^j y (j < b), L^k w (k < c) are independent. `moment_window` is C4.10(d)
(d_A + d_C ≥ m₀ + 3) with no hypothesis on the walk rank; it replaces LA1 of `endpoint_theta`.
Tournament filter (rule 5): the step that fails for digraphs is `hL` (self-adjoint Ā).

### 1.2 `module.lean` (191 lines, `import Mathlib` only) [local, proofs compile]

`treeFilt A k` = least family containing 1 at level 0, monotone, closed under `A.mulVec`
(level + 1) and pointwise product (levels add). `modMat AU c C D` = block matrix on `U ⊕ X`
whose U–X block is constant in u (U is a module).

```lean
theorem treeFilt_module (k : ℕ) : (treeFilt (modMat AU c C D) k).map restr = treeFilt AU k
theorem twin_depth_module (k : ℕ) (u u' : U) :
    (∀ f ∈ treeFilt (modMat AU c C D) k, f (Sum.inl u) = f (Sum.inl u')) ↔
      ∀ g ∈ treeFilt AU k, g u = g u'
theorem twin_depth_outside_indep … (c' : X' → ℝ) (C' : Matrix X' U ℝ) (D' : Matrix X' X' ℝ) … :
    (∀ f ∈ treeFilt (modMat AU c C D) k, f (Sum.inl u) = f (Sum.inl u')) ↔
      ∀ f ∈ treeFilt (modMat AU c' C' D') k, f (Sum.inl u) = f (Sum.inl u')
theorem finrank_treeFilt_le (k : ℕ) : Module.finrank ℝ (treeFilt (modMat AU c C D) k)
    ≤ Module.finrank ℝ (treeFilt AU k) + Fintype.card X
theorem thin_bound_module (k F s : ℕ) (h : Module.finrank ℝ (treeFilt AU k) ≤ k + F + s) :
    Module.finrank ℝ (treeFilt (modMat AU c C D) k) ≤ k + (F + Fintype.card X) + s
```

Not compiled: that `treeFilt` is the span of tree hom counts (C4.9 uses the same four rules).

### 1.3 `b2_consumer.lean` (3398 lines) [local, proofs compile]

= round 27 `deep/b2_ring_r27d1/source.lean` verbatim (axiom reports dropped) + body of
`la.lean` + `r84/twin/b2_consumer_delta.lean.txt`. Rebuild from the repo root:
`python3 notes/sketches/conj_kelly_ulam/r84/twin/assemble_b2_consumer.py`.

```lean
theorem ring_moment_window (range : ℕ → ℕ → ℕ) :
    ProductPatternRing.RingJointMoments range →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA RC e f => 0 < e → 0 < f →
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          ∃ p q : ℕ, 0 < p ∧ 0 < q ∧
            walkRow G p xt ≠ walkRow G p xf ∧ (∀ k < p, walkRow G k xt = walkRow G k xf) ∧
            walkRow G q yt ≠ walkRow G q yf ∧ (∀ k < q, walkRow G k yt = walkRow G k yf) ∧
            p + q + range e f + 3 ≤ n ∧ n ≤ e + f + 4 + p + q)
theorem b2_closes_ring :
    ProductPatternRing.RingJointMoments (fun e f => e + f + 2) →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False)
```

Both are **conditional**: `RingJointMoments range` is a Prop, not a theorem. Range
min(e,f) + 2 is C4.10(a) (paper only); range e + f + 2 is B2 (OPEN). The round 27 note said B2
"would close the window in the case r = N"; `b2_closes_ring` is that implication, compiled,
with no rank hypothesis, and e + f + 2 is the least range that closes. Inputs: round 27
`ring_structure` and `moment_window_matrix`. Every instance of the setting is a
non-reconstructible graph (round 27), so this is a reductio frame.

### 1.4 `frame_card.lean` (1005 lines) [local, proofs compile]

= MARKING's `r84/marking/Frame.lean.txt` verbatim (axiom reports dropped) +
`r84/twin/frame_card_delta.lean.txt`. Rebuild: `python3 …/r84/twin/assemble_frame_card.py`.

```lean
theorem frame_card_reflect (G K : SimpleGraph (Fin n)) (hG : DegWindow G) (hK : DegWindow K)
    (h : Nonempty (Recon.card (sub K) (Fin.natAdd n 5) ≃g Recon.card (sub G) (Fin.natAdd n 5))) :
    Nonempty (K ≃g G)
theorem frame_card_twist (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (hG : DegWindow G)
    (hLT : LocalTwist G K τ)
    (h : Nonempty (Recon.card (sub K) (Fin.natAdd n 5) ≃g Recon.card (sub G) (Fin.natAdd n 5))) :
    Nonempty (K ≃g G)
```

Proof: in the card at frame vertex 5 the old vertices are exactly the vertices of degree in
[6, n + 1] (remaining frame vertices have degree 3, 3, 5, n+2, n+3, n+3, n+5), so every card
map restricts to the old vertex set. No H1, no alignment, no budget.

## 2. Task A

**G-only answer.** Typed candidate: *D2 + H1 + ring ⟹ dim 𝒫_k > k + |F| + ℓ − 2 for some
k ≤ |I| − ℓ.* It cannot follow from D2, H1 and the filtration rules:

- C₅ host (path h0–h1–h2–h3, every core vertex joined to h0, h3): both diameters ≤ 2 for every
  core [derived, 5 lines]; cost 4 vertices. MARKING's frame: both diameters ≤ 2 and H1 for cores
  with degrees in [2, n − 3] [local, MARKING `frame_transfer`]; cost 8 fixed vertices.
- In both the core is a module, so by `treeFilt_module` its filtration and twin depths are
  unchanged, and by `thin_bound_module` the bound dim 𝒫_k ≤ k + |F| + s holds for the
  substituted graph whenever it holds for the core (|F| grows by exactly |X|).
- [script] `frame_check.py`: sub(G16), sub(T22), sub(W2(14)) have both diameters 2, H1, twin
  depths unchanged, dim 𝒫_k larger by at most 8 (0 up to level 2, 8 at the end); sub(W2(14)) keeps slope
  one: dim 𝒫_k = k + 10 for 4 ≤ k ≤ 8.
- Prime witnesses, so the answer does not rest on modules: W2(m), §3.

**What the frame does not preserve** (the coordinator's question):

1. The depth requirement. C4.5(b) asks k_A + k_C ≥ n − ℓ; n grows by 8, the depths do not. In
   core quantities the window becomes min(e,f) + 5 ≤ d_A + d_C ≤ |F₀| + ℓ − 8 [derived; the
   core moments equal the framed ones for m < κ_A + κ_C + 2].
2. The frame cards, decisively: `frame_card_twist`. So no framed graph is a counterexample to
   ML, and "framed ring" is a witness type for the G-only question only. Tree-count form of the
   same fact: by `twin_depth_outside_indep` the card at an outside vertex separates the twins
   exactly when G does, which contradicts the last remark of C4.5 (paper) at every frame vertex.
3. Consequence for MARKING's equivalence `ProfileDead SelMoved D2 ↔ ProfileDead SelMoved DW`:
   it holds for selectors of moved vertices. The framing argument cannot give it for a selector
   that includes the fixed card at frame vertex 5: on framed graphs that card alone forces
   K ≅ G. Whether the equivalence itself fails for such selectors was not examined.

[derived] General form: in an aligned twist pair with ring twins under H1, **no fixed vertex
lies outside a module that contains both twin pairs** (`twin_depth_outside_indep` + C4.5 last
remark). Not typed as one statement.

## 3. Task C: witnesses and the surviving inequalities

Scripts: `witness.py`, `prime_variant.py`, `frame_check.py` [script, exact rationals].

| graph | n, N, I, F | diam G, Gᶜ | prime | H1 | dim 𝒫_k | twins (k = κ) |
|---|---|---|---|---|---|---|
| W1(14) = C₅[P₁₄] | 18, 9, 9, 0 | 2, 2 | no | yes | 1,2,4,6,7,8,9 | 6 |
| W2(m), m = 10..20 | 2N, N = m/2 + 3, F = ∅ | 2, 2 | **yes** | yes | k + 2 for 2 ≤ k ≤ N − 2 | N − 2, N − 3, N − 4 |
| G16 (arf C3.1) | 16, 9, 7, 2 | **3**, 2 | no | yes | 1,2,4,8,9 | A: 3; C: 1 (deg 4, 2) |
| G16h = C₅[G16] | 20, 11, 9, 2 | 2, 2 | no | yes | 1,2,4,8,11 | A: 3; C: 1 |
| G16e (dominating-edge host) | 19, 12, 7, 5 | 3, 3 | no | yes | 1,2,4,8,12 | A: 3; C: 1 |
| sub(G16) | 24, 17, 7, 10 | 2, 2 | no | yes | 1,2,4,8,17 | A: 3; C: 1 |
| sub(T22) (MARKING's T22) | 30, 20, 10, 10 | 2, 2 | no | yes | 1,2,4,8,17,20 | not computed |
| sub(W2(14)) | 28, 18, 10, 8 | 2, 2 | no | yes | 1,2,4,8,14,…,18 | 8, 7 |

W2(m): path P_m, host path h0..h3, every path vertex joined to h0 and h3, pair z, z′ with
z ~ p_0, h0, h1, z′ and z′ ~ p_{m−1}, h3, h2, z; τ = reflection. graph6 in the logs, e.g.
W2(10) = `OhCGGC@?N~_@?@~{o@_?f`, G16h = `S@hSbA_SC_K?{K{KX_@e@~~{??G??N~~c`.
Limits: G16 is not D2 (label it weaker). W2(m) has unicyclic M_τ, so no ring. T22 and T22*
carry a twisted 6-cycle, not a C4.4 ring, and are blind at four holes only.

**Calibration for MARKING.** G16h and sub(G16) are the ring-bearing D2 + H1 graphs here. Both
are killed at once: G16's C-twins have depth 1 and unequal degrees (C4.5), and the host/frame
cards reflect isomorphism. Ties (WD diagonal tie, card-fractional tie, (V)) were **not**
computed. A prime ring-bearing D2 + H1 graph with two deep twin pairs was not constructed; that
is O4.1.

**Surviving inequalities.**

(i) Ring R(2,2;e,f), F = ∅, e, f > 0, p, q first separating walk lengths:
`n − (e + f + 4) ≤ p + q ≤ n − (min(e,f) + 5)`. Upper bound: `ring_moment_window` with C4.10(a)
as hypothesis [local, conditional on paper (a)]; lower bound: round 27 `ring_twin_budget`
[local]. That leaves max(e,f) values of p + q (one when e = f = 1), at every walk rank.

(ii) F ≠ ∅ (O4.1 sub-question). Let A be merged in G − f (C4.5 last remark, paper). With
E = orbit functions of G − f, L = its quotient matrix, W = span of its stable classes,
x = δ_A, b = neighbourhood of f: W ⟂ L^j x for all j, and κ_A − 1 is the first j with
⟨δ_A, L^j b⟩ ≠ 0 [derived, 6 lines: w_{k+1}|_{V−f} = L w_k|_{V−f} + w_k(f) b]. `merged_count`
then gives

    (number of stable classes of G − f, on orbits) + κ_A ≤ N − 1.

With C4.5(b) (κ_A ≥ |I| − ℓ + 1, paper): **every fixed-vertex card of a ring pair has at most
|F| + ℓ − 2 stable classes on orbits**, while G has N. [script] `merged_check.py`: the bound is
tight on C_2m plus one fixed vertex on an axis edge (H1 holds, every pair is merged in G − f,
κ runs up to N − 2). That family has large diameter and no ring: it answers "compatible with
H1?" on the G side only, and is weaker than a D2H1 witness.

## 4. Task D: C4.10(e) re-derived

C4.10(e) (F = ∅, ℓ = 4, so e = f = 0) = three inputs:

1. Hom identities for K = G^Q on the K_{2,4} ring, σ(W_st) = ε x_s y_t:
   (i) hom(θ(2,2,1)): K − G = −4ε Δ(Ā); (ii) hom(K_{2,3}): −12ε Δ(Ā²);
   (iii) hom(C₄ with pendant paths i, j at opposite vertices): −4ε[δ_A(w_i)δ_C(w_j) + δ_A(w_j)δ_C(w_i)].
   [script] `c410_check.py`, own code, exact integers: 200 instances (0 to 4 further pairs with
   complete/empty or one pendant matching block, 0 to 2 fixed vertices, i, j ≤ 3), 0 failures;
   the difference is non-zero in 129 / 160 / 192 instances. Limit: instances whose only Q-odd
   cycles are the four W_st. General form: paper (`rt_ET3.md` §1, §5, §8).
2. Kelly (`kelly_hom_count`, checked): patterns on 4, 5 and 4 + i + j < n vertices agree, so
   Δ(Ā^m) = 0 for m ≤ 2 (m = 0: disjoint supports) and, with i = κ_A, j = κ_C in (iii),
   κ_A + κ_C ≥ n − 4. [derived]
3. `ring_core_matrix` with N = n/2: three moments and 2N ≤ κ_A + κ_C + 4 give False. [local]

No gap found. The notebook's split r = N / r = N − 1 is not needed. Not in Lean: inputs 1 and 2
for e = f = 0 (round 27 `ring_twin_budget` needs 0 < e, 0 < f).

## 5. Next missing lemma (fully quantified)

(a) **B2 at e = f = 1** (consumer `b2_closes_ring` / `ring_moment_window`, compiled):

```lean
ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
  (fun _ G τ _ RA RC e f => e = 1 → f = 1 →
    ProductPatternRing.twinDiff τ RA ⬝ᵥ ((G.adjMatrix ℝ) ^ 4).mulVec
      (ProductPatternRing.twinDiff τ RC) = 0)
```

C4.10(a) gives m ≤ 3 and then p + q = n − 6 exactly; this one moment decides e = f = 1.
Rule 2: order ≥ n information enters here (the m = 4 pattern meets the Q-odd 6-cycles).
Rule 3: by round 27 `agreement_iff_empty`, emptiness of the setting is as strong as
reconstruction for ring-type twists, so B2 is not weaker than that.

(b) **Fixed-vertex cards** (consumer `merged_count`): type "A merged in G − f" and
"stable classes of G − f" on `SimpleGraph (Fin n)` and derive the count of §3(ii) from H1 and
alignment at f. Then the open question is whether a graph with both diameters ≤ 2 can have a
fixed-vertex card with at most |F| + ℓ − 2 stable classes and a twin pair of walk depth
≥ |I| − ℓ + 1. This is where D2 and a fixed vertex meet; no argument was found either way.

Dead for this line: "D2 + H1 + filtration rules ⟹ fat filtration" (§2), and substituted or
framed graphs as counterexample candidates (`frame_card_twist`).

## 6. Files

- `lean/Recon/Scratch/r84_twin/{la,module,b2_consumer,frame_card}.lean`
- `notes/sketches/conj_kelly_ulam/r84/twin/`: `la.lean`, `module.lean`,
  `b2_consumer_delta.lean.txt`, `frame_card_delta.lean.txt`, `assemble_b2_consumer.py`,
  `assemble_frame_card.py`, `compile.log`, `twin_lib.py`, and with their `.log`:
  `witness.py`, `prime_variant.py`, `frame_check.py`, `merged_check.py`, `c410_check.py`

UNVERIFIED (not looked up): Kiefer–McKay long-refinement graphs as a source of quotients with
k_A + k_C near 2N − 3; modular-decomposition results in the reconstruction literature.

## Corrections after review (main session, `review.md`)

- §5(a): given C4.10(a), every instance has p + q = n − 6 and then the m = 4 moment is non-zero. So the
  target is equivalent to emptiness of the setting, not a smaller obligation.
- "A framed core is never a counterexample" needed one more step: `framed_reconstructible` [local].
- C4.10(a) and (e) re-derived by the reviewer, no gap; (a) tested by script at four values of (e, f).
