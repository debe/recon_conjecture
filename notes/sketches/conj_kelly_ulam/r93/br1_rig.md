# r93 BR1: `rigidity1` (Lemma 3.1 with one repeated walk pair)

Status: sketch plus local compiles. **Nothing here is checked**, nothing was gated, no step was proposed.
Tags: [local] compiles in Scratch, axioms `propext, Classical.choice, Quot.sound`, no placeholder;
[stmt] a Lean Prop that elaborates, not a theorem; [paper] argument of this session; [search] computer search, can only refute.

Sitting 2 result: `TwoEnd` compiles [local], so `rigidity1 : Rigidity1` compiles [local] with no hypothesis left.
**The bound was changed from 8 to 12** in `Rigidity1`, `TwoEnd`, `rigidity1_adj` (`AntiEnd`, `ThreeEnd` keep 8).

## 1. What B51e (`no_quadratic`) needs from rigidity

`rigidity` is called once, on `B0 = G.comap Subtype.val` (the graph induced on `K = Rᶜ`), with
`B = fun i j => aE ℝ B0 i j`: **the matrix is the adjacency matrix of the graph itself** (0/1, symmetric, zero diagonal).
Inputs it supplies: `3 ≤ card K` (in fact `card K ≥ (chg G H).card`), `xs B0` injective (from `pair_inj` and
`xs B0 = xs G / lam`), the walk equation (`xs_isWalkVec B0`), and the relation **for every row of K separately** (`hR3`).
With one repeated pair {a, b} (`xs G a = xs G b`):
- a, b ∈ K: `xs B0` has exactly this one coincidence; both rows are known. This is `rigidity1_use` below (needs `12 ≤ card K`).
- exactly one of a, b in K, or neither: `xs B0` is injective, the old `rigidity` applies. (If both are in R and only
  `e_a + e_b` is a profile, the walk split still works with `η = A_ka + A_kb`, because `x_a = x_b`.)
- The version "relation known only for the sum of rows a and b" is **not** what the use delivers: `D_a ≠ 0` puts a into
  R. What fails there is upstream of rigidity: separating `e_a` from `e_b` (needs `D²`, one more unit of cost than `Good`
  allows) and a three-valued `binary_const` for the column `A(e_a + e_b)`. `Rigidity1Fold` is recorded as [stmt] only.

## 2. Files and commands (`lean/Recon/Scratch/r93_br1_rig/`, gitignored)

Compile from `lean/`: `borg schedule run --label r93-rig -- sh Recon/Scratch/r93_br1_rig/lc.sh <File> [olean]`
(`lc.sh` adds `r93_br1/olib` (read only, `BR1Lib.Base`) and `r93_br1_rig/olib` (`RigLib.*`) to `LEAN_PATH`).
Generators (run in the directory): `gen_port.py` → `Port.lean`; `gen_two4.py` (`two4_{head,mid,tail}.txt` + set-up copied
from `Two3.lean`) → `Two4.lean`; `gen_two5.py` (`two5_body.txt`) → `Two5.lean`; `gen_two6.py` (`two6_body.txt`) → `Two6.lean`.
Order: `Port Main Three Anti Two0 Two1 Two2 Two3 Two4 Two5 Two6` (each with `olean`), then `Use`.
Last run (full ordered rebuild): all twelve exit 0, 0 errors, 3–23 s each; warnings are deprecations (`if_pos`, `push_neg`).
`#print axioms` for `twoEnd`, `rigidity1`, `rigidity1_adj`, `rigidity1_use`, `three_end`, `anti_end`: the three standard ones.

| File (lines) | Content | State |
|---|---|---|
| `Port.lean` (852) | Base's L31 theorems with `hW` replaced by the pairs used (`frel_ne_eps1`, `rigid_bridge1`, `frel_subst1`, `case_neg1`, `two_vary1`, `two_collide1`, `rigid_three1`) | [local] |
| `Main.lean` (123) | `WEq`, `OneRep`, `Rigidity1`, `AntiEnd`, `ThreeEnd`, `TwoEnd` [stmt]; `rigidity1_of` | [local] |
| `Three.lean` (393), `Anti.lean` (253) | `three_end : ThreeEnd`, `anti_end : AntiEnd`, `rigidity1_of_two : TwoEnd → Rigidity1` | [local] |
| `Two0.lean` (259) | complement: `wc_compl_mem`, `compl_agree`, `deg_compl`; `wc_step`, `equitable_weq`, `weq_card`, `adj_full` | [local] |
| `Two1.lean` (205) | `weq_compl`, `hc_compl`, `CaseHyp`, `casehyp_compl`, `CaseM`, `CaseT1` [stmt], **`twoEnd_of : CaseM → CaseT1 → TwoEnd`** | [local] |
| `Two2.lean` (216) | `pw` (walks into the exceptional class), `wc_pw`, `agree_pw`, `kill`, `FinC`, `dich`, `pw_front`, `equi0`, `hand` | [local] |
| `Two3.lean` (567) | `tri_count`, `t1_core`, **`caseT1 : CaseT1`** | [local] |
| `Two4.lean` (464) | `front`, `front2`, `cells2`, `tail2`, `tail1`, `mt_core` (class {a0, b0}, big cell U₀) | [local] |
| `Two5.lean` (480) | `ms1_core` (class {v}, one neighbour), `CaseMS2` [stmt], `ms_core`, `caseM_of`, `twoEnd_of_ms2` | [local] |
| `Two6.lean` (490) | `ms2_core`, `caseMS2`, **`twoEnd : TwoEnd`**, **`rigidity1 : Rigidity1`** | [local] |
| `Use.lean` (59) | `rigidity1_adj`, **`rigidity1_use`** (the B51e form, no hypothesis); `Rigidity1Fold` [stmt] | [local] |
| `search/*.py` | the searches of §5 | [search] |

## 3. Statements

```lean
def WEq (G : SimpleGraph V) (i j : V) : Prop := ∀ k, wc G k i = wc G k j
def OneRep (G : SimpleGraph V) (a0 b0 : V) : Prop :=
  ∀ i j, WEq G i j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)
def Rigidity1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 12 ≤ Fintype.card V →
  (∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) → ∀ B : V → V → ℝ,
  (∀ i, Hyperreal.omega * xs G i = 1 + ∑ j, (B i j : Hyperreal) * xs G j) →
  ¬ ∃ α β γ : Hyperreal, ∀ i, ∑ j, (B i j : Hyperreal) * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ
theorem rigidity1_use {V : Type} [Fintype V] (G : SimpleGraph V) (a0 b0 : V) (hV : 12 ≤ Fintype.card V)
    (hx : ∀ i j, xs G i = xs G j → i = j ∨ (i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) :
    ¬ ∃ α β γ : Hyperreal, ∀ i, ∑ j, aE Hyperreal G i j * xs G j ^ 2 = α * xs G i ^ 2 + β * xs G i + γ
def TwoEnd : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a0 b0 : V), 12 ≤ Fintype.card V →
  OneRep G a0 b0 → ∀ i j k : V, G.degree i = G.degree j → wc G 2 i ≠ wc G 2 j → G.degree k ≠ G.degree i →
  (∀ l, G.degree l = G.degree i ∨ G.degree l = G.degree k) →
  (∀ N, 1 ≤ N → ∀ a a' b b' : V, ¬ WEq G a a' → ¬ WEq G b b' →
    (∀ m < N, wc G (m + 1) a = wc G (m + 1) a') → (∀ m < N, wc G (m + 1) b = wc G (m + 1) b') →
    ∀ m < N, wc G (m + 1) a = wc G (m + 1) b) → False
```
`Rigidity1` is `rigidity` with "injective" weakened to "at most one coincidence" (it contains the old lemma for
`card ≥ 12`) and any real `B`. `TwoEnd` in words: two degrees; at every level N all pairs of *different* rows that agree
through level N lie in one cell. `HC G` (Two0) is the last hypothesis as a def; `CaseHyp G a0 b0 u w` (Two1) bundles
`12 ≤ card`, `OneRep`, `HC`, `u ≠ w`, two degrees, "the class of degree w is walk-equal", and the pair i, j.

## 4. The trouble spots

**Use of distinctness in L31.** Only: (i) a same-degree pair with different rows and a different-degree pair;
(ii) three vertices with different rows; (iii) `x ≠ y → X_x ≠ X_y`; (iv) the combinatorial ends. (i)–(iii) are ported
verbatim with the pairs as parameters (`Port.lean`).

**Antiregular graph and complement** [local, `anti_end`]. Degree set {1..n−1} or {0..n−2}; ℓ(1), ℓ(2), ℓ(3) =
M, 2M−1, 3M−3 force leading coefficient −1/2, against `wc 2 z1 = wc 2 z2` and ℓ(M) − ℓ(M−1) = 1.

**Three degrees, class {a, b}** [local, `three_end`]. `case_neg1` exports the order r of a same-degree pair:
`R3 · P'(d) = r · k`; same-degree i, j have N(i) − N(j) ∝ (D3−D2, −(D3−D1), D2−D1) and `wc 3` equal iff N₂ equal, so a
class has r = 2 for all its different-row pairs or for none; counting gives n − 1 ≤ 5. Covers middle and outer class {a, b}.

**Two degrees** [local, `twoEnd`]. Degrees u (big class U) and w (class W, walk-equal by level 1, so |W| ≤ 2).
1. *Reformulation* (`wc_pw`, `agree_pw`): `wc (m+1) z = u · wc m z + (w − u) · pw m z`, `pw m z` = number of walks of
   length m from z into W. So the level-N partition is the partition by `pw 0 .. pw (N−1)`, and `pw m z = 0` below the
   distance from z to W. `kill`: two cells with a different-row pair each, separated at level N, contradict `HC`.
2. *Complement symmetry* (`twoEnd_of`, compiled first as asked): walk columns of Gᶜ lie in the span of those of G
   (`wc_compl_mem`), so level partitions, `WEq`, `HC`, `CaseHyp` pass to Gᶜ. The cells of U at level 2 are: no
   neighbour in W, all of W, a neighbour and a non-neighbour. All three final would give n ≤ 8. "All of W" is "no
   neighbour" in Gᶜ. Left: **CaseM** (cell U₀ with no neighbour in W is not final) and **CaseT1** (mixed cell not final).
3. *CaseT1* (`t1_core`; W = {a, b}, big cell U₁; U₀, U₂ have ≤ 1 vertex x₀, x₂). On U₁:
   `pw 2 z = [a~b] + u − 1 + g z`, `g z = [z~x₂] − [z~x₀]`. Neither: equitable (`equitable_weq`, uses `WEq a b`).
   Both: Σ_{U₁} g = −2, so the cell g = −1 has two more vertices than g = +1; at most 5 vertices in U₁.
   Only x₂: the cell g = 0 has ≥ 2 vertices, so ≤ 1 neighbour of x₂ in U₁, u ∈ {2, 3}; **handshake**: |U₁| is even
   (count edges at a, b), so n is odd and u is even; u = 2 is equitable. Only x₀: u even, u ≥ 2, so ≤ 1 non-neighbour of
   x₀, u ∈ {n−4, n−3}, parity gives n − 3, equitable.
   **The peeling branch of sitting 1 (u = n − 4 with U₀ = {x₀}, depth about n) is this parity case: it has odd degree
   sum. No induction over levels is needed, and no invariant was written.**
4. *CaseM, W = {a, b}* (`mt_core`). U₁ = ∅ (even, ≤ 1), U₂ = ∅ (equitable) or {x}. `front`: on U₀,
   `pw 2 z = 2 [z~x]`; the non-neighbours are ≥ 2 (`deg_le3`), so x has ≤ 1 neighbour in U₀: u = 2 (equitable) or
   u = 3, neighbour y, and y has 2 neighbours among ≥ 8 vertices (`tail2`).
5. *CaseM, W = {v}* (`ms_core`). N(v) is final: w = 0 (equitable), w = 1 (`ms1_core`), w = 2 with N(v) = {a0, b0}
   (`ms2_core`). w = 1, N(v) = {x}: neighbours P and non-neighbours Q of x off v; `dich` (cells may contain a0, b0).
   Q final: u = n − 3, Q joined to all of P, equitable. P final: u = 1 equitable; u = 2 odd degree sum; u = 3 and
   P = {a0, b0}: `front2` and a count give a0 ~ b0 and one common neighbour y, then `tail1` (y has one neighbour y₂ in
   the cubic rest, y₂ has two, ≥ 2 vertices remain). w = 2: cells F₀, F₁, F₂ of the rest by neighbours in {a0, b0},
   |F₁| + 2|F₂| = 2(u − 1 − [a0~b0]). F₀ big: F₂ = ∅ equitable, or F₂ = {y}, u = 3 (u ≠ w), `tail1`. F₂ big: equitable or
   `deg_le4`. F₁ big: as CaseT1 one level later (`pw 3 = g + u − 1 + [a0~b0]`); here u is about n/2 and both cells have
   ≥ 2 vertices. **n ≥ 12 is used here** (one sub-case needs n/2 − 3 − [a0~b0] ≥ 2); elsewhere n ≥ 10 suffices.
Every leaf ends in one of: `kill`/`cells2` (two big cells), `equi0`/`equitable_weq` + `equi_kill` (more than two
walk-equal vertices), `hand` (odd degree sum), a degree bound. Deepest level used: 6 (`ms1_core`, u = 3).

## 5. Searches [search] (refute only; not evidence)

Exhaustive over all labelled extensions of the 1044 graphs on 7 vertices (`search/srch9.py`, `resid.py`):
- graphs with exactly one repeated pair, B = A: relation `A x² ∈ span(1, x, x²)` over ℚ(t), for all rows and for the
  folded rows: n = 5, 6, 7 (6, 26, 214 graphs), n = 8, n = 9 (8 696 022 labelled): **no hit**. n = 3, 4: hits (≤ 3 values).
- `TwoEnd` hypotheses with exactly one pair: no graph for 4 ≤ n ≤ 9. n = 10, 11 were not searched; the compiled
  argument says nothing below 12.
- Several pairs: P7 (three repeated pairs, four classes) satisfies the relation. Distinctness cannot be dropped.

## 6. Checks

- Tournaments, hypergraphs: the ends use symmetric 0/1 adjacency (`aE_symm`, handshake, neighbour counts); the
  complement step uses loopless symmetric complement.
- H1 twists: not touched; `OneRep` fails there (P7 shows the lemma is false with three pairs).
- Not gate-ready: everything depends on `BR1Lib.Base` (private olean of `r93_br1`, local compile only); the files use
  deprecated `if_pos`/`if_neg`/`push_neg` (warnings) and `set_option maxHeartbeats` (allowed by the gate).
- `twoEnd_of`, `caseM_of`, `twoEnd_of_ms2`, `rigidity1_of_two` are reductions; the closed statements are `twoEnd`,
  `rigidity1`, `rigidity1_use`.

## 7. Blocker and odds (estimates, not results)

No blocker left below `Rigidity1` (bound 12) in local compile. First blocker is now **in the consumer**: `no_quadratic`
(B51e) with one repeated pair is not written. Exact next obligation for a builder: in a copy of `Blocks/B51e.lean`,
replace the call of `rigidity` by a case split on `a, b ∈ K`: both in K → `rigidity1_use (G.comap Subtype.val) ⟨a,_⟩ ⟨b,_⟩`
with `12 ≤ Fintype.card K` and `∀ i j, xs B0 i = xs B0 j → i = j ∨ …` (from the one-pair version of `pair_inj`);
otherwise the old `rigidity`. Needed there and not supplied here: `12 ≤ card K` (the use has `card K ≥ (chg G H).card`)
and the one-pair `pair_inj`. Odds: `rigidity1` survives the gate once Base is checked, about 90% (only packaging);
the B51e adaptation with one pair goes through as described in §1, about 65% (the cases with a or b in R are paper only).
`Rigidity1Fold`: not attempted, unrefuted for n ≤ 9, not needed by the use as it stands.
