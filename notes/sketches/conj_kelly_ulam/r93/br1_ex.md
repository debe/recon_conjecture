# r93 BR1: rigidity with exceptional rows (sketch; nothing here is checked)

Labels: [lc] local compile, [stmt] statement only, [paper] paper argument, [search] numerical, [unverified].
Consumer: `T1ColResidual` (`lean/Recon/Scratch/r93_br1_zero/Part.lean`, note `br1_zero.md` 5.4 and 8).
Question: can the closure be skipped by applying rigidity to G itself with the rows of E = supp D exempt?

## 1. Verdict

- **`RigidityEx` (one exempt row, n ≥ 20, at most one pair) stays open.** No counterexample on n ≤ 9 (exhaustive),
  none on n = 10 with the exempt vertex of degree 1 or 2 [search]. No proof: blocker in §4.
- **Two exempt rows: false in general** [search + paper], family F_L of §3, every n ≥ 8, no repeated pair at all.
  So the idea does not extend to |E| ≥ 2 as a statement about G alone.
- Special cases compile (§2): exempt vertex joined to all or none; exempt vertex in the pair; exempt leaf of a pendant
  path with four path vertices; a set R of exempt vertices each joined to all or none of the rest.
- By-product for the sibling's Y_a ≠ Y_b case (`br1_zero.md` §6): at the rows of the pair one real combination of the
  two rows is enough, with or without a cone (`rigidity1_pairrows`, `rigidity1_fold`, `cone_pairrows`).

## 2. Lean (all [lc] unless marked)

File `lean/Recon/Scratch/r93_br1_ex/Ex.lean` (424 lines), namespace `Recon.BR1`, imports `BR1Lib.Base` and the
olean of `r93_br1_rig/Use.lean` (built into `r93_br1_ex/olib/ExLib/RigUse.olean`; `r93_br1_rig` was not touched).
Compile from `lean/`: `borg schedule run --label r93-ex -- sh Recon/Scratch/r93_br1_ex/lc.sh Ex [olean]`.
Last run: exit 0, no error line; `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all eight theorems.
rel i := `∑ j, aE Hyperreal G i j * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ`;
hx := `∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)`.

```lean
def RigidityEx : Prop := ∀ V [Fintype V] (G : SimpleGraph V) (a0 b0 v : V), 20 ≤ Fintype.card V → hx →
  ¬ ∃ α β γ : Hyperreal, ∀ i, i ≠ v → rel i                                            -- [stmt], open
def RigidityExSet (e : ℕ) : Prop  -- same with E : Finset V, E.card ≤ e, rows i ∉ E    -- [stmt]; e = 2 fails, §3
def RigidityExLeaf : Prop         -- RigidityEx with w and (∀ j, G.Adj v j ↔ j = w)    -- [stmt], open
def RigidityExDeg2 : Prop  -- with a0 ≠ b0, xs G a0 = xs G b0, (∀ j, G.Adj v j ↔ j = a0 ∨ j = b0)  -- [stmt], open
lemma cone_core (G) (R : Finset V) (hne : ∃ k0, k0 ∉ R)
    (hcone : ∀ u ∈ R, ∀ k l, k ∉ R → l ∉ R → (G.Adj k u ↔ G.Adj l u)) :
    ∃ lam c : Hyperreal, 0 < lam ∧ (∀ k : {k // k ∉ R}, xs (G.comap Subtype.val) k = xs G k / lam) ∧ …
theorem cone_false (G) (R : Finset V) (a0 b0 : V) (hK : 12 + R.card ≤ Fintype.card V) (hcone)
    (hx : ∀ i j, i ∉ R → j ∉ R → xs G i = xs G j → …) : ¬ ∃ α β γ : Hyperreal, ∀ i, i ∉ R → rel i
theorem rigidityEx_cone (G) (a0 b0 v : V) (hV : 13 ≤ Fintype.card V)
    (hv : ∀ k l, k ≠ v → l ≠ v → (G.Adj k v ↔ G.Adj l v)) (hx) : ¬ ∃ α β γ, ∀ i, i ≠ v → rel i
theorem pend_path (G) (v1 v2 v3 v4 v5 : V) (h13 : v1 ≠ v3) (h35 : v3 ≠ v5)
    (n1 : ∀ j, G.Adj v1 j ↔ j = v2) (n2 : ∀ j, G.Adj v2 j ↔ j = v1 ∨ j = v3) (n3 : …v2, v4) (n4 : …v3, v5)
    (x23 : xs G v2 ≠ xs G v3) (x24) (x34) (α β γ) (hrel : ∀ i, i = v2 ∨ i = v3 ∨ i = v4 → rel i) : rel v1
theorem rigidityEx_pend …  (hV : 12 ≤ Fintype.card V) … (hx) : ¬ ∃ α β γ, ∀ i, i ≠ v1 → rel i
theorem rigidity1_pairrows (G) (a0 b0 : V) (hV : 12 ≤ Fintype.card V) (hab : xs G a0 = xs G b0) (hx) (lam : ℝ) :
    ¬ ∃ α β γ : Hyperreal, (∀ i, i ≠ a0 → i ≠ b0 → rel i) ∧
      (lam : Hyperreal) * ∑ j, aE Hyperreal G a0 j * xs G j ^ 2 + (1 - (lam : Hyperreal)) *
        ∑ j, aE Hyperreal G b0 j * xs G j ^ 2 = α * xs G a0 ^ 2 + β * xs G a0 + γ
theorem rigidity1_fold …   -- `Rigidity1Fold` of r93_br1_rig/Use.lean with bound 12 (lam = 1/2)
theorem rigidityEx_pair (G) (a0 b0 : V) (hV : 12 ≤ …) (hne : a0 ≠ b0) (hab) (hx) : ¬ ∃ α β γ, ∀ i, i ≠ a0 → rel i
theorem cone_pairrows (G) (R) (a0 b0) (hK : 12 + R.card ≤ …) (haR : a0 ∉ R) (hbR : b0 ∉ R) (hab) (hcone) (hx)
    (mu : ℝ) : ¬ ∃ α β γ, (∀ i, i ∉ R → i ≠ a0 → i ≠ b0 → rel i) ∧ (mu-combination of the rows a0, b0 as above)
```
- Cone: off R the vector `xs G / lam`, lam = 1 + Σ_R η_u x_u, is the walk vector of the induced graph
  (`walk_unique`); the relation passes with (α, β/lam, (γ − Σ_R η_u x_u²)/lam²); then `rigidity1_use`. This is the last
  step of the sibling's `closure_false`, isolated for any R.
- Pair rows: `Rigidity1` quantifies over every real matrix B with the walk equation. Replace both rows of the pair
  by lam·A_a + (1 − lam)·A_b: the walk equation survives because x_a = x_b. lam = 1/2 is the fold, lam = 0 is "the
  exempt vertex is a0". For v outside the pair a real row needs c ⊥ span{Aᵏ1} with c·x² = −D_v, and the only vector
  at hand, e_a − e_b, gives 0 [paper]: no such trick for the unit v₁.
- Pendant path: along v₁ v₂ v₃ v₄ v₅ the rows 1..4 lie on F_path(x) = (ω² − 2)x² − (2ω + 2)x + 1 + 2(x₁² + x₁)
  (`path4`, by `ring` after eliminating x₂..x₅); F agrees with F_path at three values, so D(v₁) = 0.

## 3. Searches (can refute, never confirm): `lean/Recon/Scratch/r93_br1_ex/search/`

Exact test: rank of [1, x, x², A x²] on the kept rows over F_p, p = 2⁶¹ − 1, x = (t − A)⁻¹1 at random t, 2–3 seeds;
at least 4 (one exempt row) or 5 (two) distinct x on the kept rows; at most one repeated walk pair in G.
- `ex1.py N`: one exempt row, N = 5, 6, 7 (atlas) and N = 8 (all one-vertex extensions): 0 hits.
- `ex9np.py`: n = 9, all labelled two-step extensions of the 1044 graphs on 7 vertices; float prefilter
  (σ₄/σ₁ < 1e-10 at t = 9.5; known positives give 1e-17, generic graphs 1e-3), exact test on 386955 candidates: 0 hits.
- `ex10.py 8`, `ex10.py 7,8`: n = 10, exempt vertex of degree 1 or 2, same enumeration of the other nine: 0 hits.
- `ex2.py 7|8`: two exempt rows: hits FyVH?, FzNI? (n = 7), GhCKFw, GzNGE{ (n = 8), none with a repeated pair.
- `fan2.py`: **F_L** = path p₀ … p_{L−1}, apex u joined to every p_i, leaf m joined to p₀ only; n = L + 2.
  L = 6, 10, 18, 19, 22, 30: all walk values distinct, relation on every row outside {u, m}, on no n − 1 rows.
  Reason [paper]: every p_i is a path row with constant 1 + x_u; m has constant 1, and m fits iff x_u = 0.
- `chain.py 7 8`: single-node chain over a random base; the rows v₁..v_{L−1} lie on one quadratic exactly for
  η = 0…0 and η = 1…1 on those rows (4 of 128 patterns). Mixed η: no analogue of `pend_path` was found.
- `paths.py`: bases on ≤ 7 vertices plus a pendant or subdivided path of 8–9 vertices: none with ≤ 2 bad rows, ≤ 1 pair.

## 4. Blocker for `RigidityEx` (exact place)

"The proofs use the relation only row by row" fails at one step: `frel_subst1` in
`lean/Recon/Scratch/r93_br1_rig/Port.lean` (line 307, `lin_inj`). The vector z_i = s·P_i² + b·P_i − κ·P_i∘ψ is 0
there because (1 − ψB)z = 0 **at every row**. With an exempt row v, (1 − ψB)z = θ·e_v, so
z_i = θ·Σ_k ψᵏ (Bᵏ)_{iv}: the walk generating function from i to v, of order ψ^dist(i,v) [paper]. Consequences:
(a) every exact identity after `frel_subst1` (`case_neg1`, the cubic for three degrees, the slopes for two degrees)
becomes a congruence whose order depends on dist(i, v); near v the low-order coefficients change [orders unverified];
(b) `three_end`, `anti_end`, `twoEnd` (about 3300 lines in Three, Anti, Two0–Two6) count over all vertices
(handshake, equitable partitions, class sizes w and n − 1 − w) and need versions with an exempt set.
Next formal obligation if someone continues: the corrected identity `frel_subst_ex` (z = θ·(1 − ψB)⁻¹e_v under
`∀ i ≠ v`), then `RigidityExLeaf`, where the affected set is {v, w} at first order.

## 5. The real situation and the size of E

What it adds to G alone: every unit reached within budget has its column constant on T0, |T0| ≥ 2p + 5,
m = n − |T0| ≤ p. F_L is not a model: its closure m → p₀ → p₁ → … runs through the whole path. The added structure
is the closure itself; a statement that forgets it is false from |E| = 2 on.
- Pure chain v₁ – … – v_{g−1} – {a, b}: v₁ has degree 1 or n − 2 (g ≥ 3), or 2 or n − 3 (g = 2). So the worst case
  is `RigidityExLeaf` / `RigidityExDeg2` and their complements (row-wise complement invariance: [paper]).
- `rigidityEx_pend` [lc] removes chains with η₁ = … = η₄ = 0 and g ≥ 6; η ≡ 1 by complement [paper]. Open: g ≤ 5 and
  every chain with mixed η among the first four.
- Size of E, from the coordinator's inequalities 3(g + 2) > 2m + |T0| − 2p and m ≥ |E| + g [unverified as given]:
  with s = |T0| − 2p − 5 ≥ 0, 2m ≤ 3g − s, hence 2|E| ≤ g − s; with g ≤ m − |E| ≤ p − |E|, |E| ≤ (p − s)/3 ≤ (n − 5)/9.
  |E| is unbounded in n; |E| = 2 first at n = 23 (g = 4, m = p = 6, |T0| = 17). Generations 2..g−1 hold at most
  g/2 − |E| vertices beyond one each, so |E| = g/2 forces a pure chain.
- Extension to all such E: the cone part holds for any R; pendant leaves can be treated one by one; the pair rows
  need a real ratio. Nothing covers a general E, and §3 says that nothing stated on G alone can.

## 6. Use for the sibling (Y_a ≠ Y_b, `br1_zero.md` §6) [lc tools; the use is unverified]

If D vanishes off {a, b}: D_a = 0 or D_b = 0 is `rigidityEx_pair`; D_a = −D_b (the sub-blocker) is `rigidity1_fold`
on G, with no closure. If other units are present, close over them only and keep a, b outside R: `cone_pairrows`
needs their columns constant off R including at a and b, and a real mu with mu·D_a + (1 − mu)·D_b = 0; the columns of
a and b are not needed. Not available when D_a = D_b ≠ 0 (no real mu): the T1 case with the pair in E.

## 7. Odds (estimates, not results)

- `RigidityEx` true: about 60%. Porting Lemma 3.1 with an exempt row: under 5% in one or two sittings (§4 a, b).
- `T1ColResidual` closed by exceptional-row rigidity on G: about 3%; the compiled cases miss the open range.
- `cone_pairrows` / `rigidity1_fold` removing the §6 sub-blocker of the sibling: about 50%, untested there.
Tournaments: every statement uses a symmetric adjacency matrix through `xs` and `walk_unique`; nothing transfers.
