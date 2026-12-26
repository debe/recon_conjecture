# r64 LOCAL handoff: local form of `cut_of_ties`, counting form, and why no leaf clause consumes non-rigidity

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, the word for a hole
does not occur in the file, axioms `[propext, Classical.choice, Quot.sound]` (`compile.log`).
"Script" = one explicit graph, exact enumeration. "Sketch" = paper argument. No gate, desk write,
git or borg message. `<R>` = this step id; the leaf is `<R>__x__rest__r__r__r__r` (D line).
2026-12-26.

## Verdict

- **Goal A: compiles** (`loc_of_ties`, `cycle_even_of_ties`, `hypo_cycle_even`,
  `cut_iff_cycles_even`, `hypo_odd_cycle_nonrigid`). A closed walk `p` of MG with a datum
  `(ι, ρ, J)` meeting the pairs of `p`, rooted orbit-rigid ON THE PAIRS OF `p` only (`RigidOn`),
  `k + (|J| + 2)·s₀ ≤ n`, has an even number of `Q`-edges in every card-aligned twist. A set
  `Q ⊆ E(MG)` is a cut iff it is even on every cycle. So a non-reconstructible integral-H1 graph
  has a `Q`-odd CYCLE with no rigid datum in range.
- **Goal A, stronger than asked: counting form compiles** (`loc_of_ties_count`). Rigidity can be
  replaced by: (number of (realisation, vertex of `A` leaving its orbit) incidences) < (number
  of realisations), `A` = any set of pattern vertices covering the pairs of `p`. Union bound on
  the one-more-pin ties; same cost. Script: on T8 it holds for about 3 times as many data as
  rigidity (section 3).
- **Composition compiles:** `local_reconstructible : Recon.ClassReconstructible LocalClass`,
  G-only hypotheses, `s₀` existential, per-member data for a generating family of closed walks
  (`Gen`); `bigsep_le_local : BigSepClass n G → LocalClass n G`. NOT proposed (side-class rule).
- **Goal B: no leaf clause consumes the non-rigidity. The gap is real, and it is a polarity gap,
  not only a size gap** (section 4). Compiled anchors:
  - `almostAut_iff_not_rigidOn`: at `J = []`, failure of `RigidOn` IS an isomorphism
    `G[U] ≃g G[U']` fixing the root and moving a vertex over `p` out of its orbit (the vocabulary
    of the leaf's card clauses; `U = Sᶜ`, `|S| ≥ 2·s₀`);
  - `h1_full_rigid` / `rigidOn_full`: at `S = ∅` there is none (integral H1 alone);
  - `leaf_unique_copy_nonrigid`: at `|S| = 2` the LEAF ITSELF asserts one for every pair
    (hypothesis = the leaf's negated `unique_copy_gluing` conjunct, verbatim);
  - `not_rigidOn_of_map`: any partial symmetry `κ` (e.g. the odd-order `κ ∈ Aut(G − {u, τu})` of
    the leaf's pinned-pair clauses) refutes rigidity of every datum whose range it is defined on,
    if it fixes the root and keeps the pins.
  Script witness of an almost-automorphism at `|S| = 2·s₀` on D2 ∧ H1 ∧ cyclic graphs: section 3.

**Exact blocker** (G-only; the last conjunct of `LocalClass`, for the leaf's `G` and an
integral-H1 `τ`; consumer `reconstructible_of_le_local` compiles):
`∃ s₀ t, SpanBound G τ s₀ ∧ TreeSpan G τ t ∧ s₀ + t ≤ n ∧ ∃ 𝒞 : ∀ a, (MG G τ).Walk a a → Prop,
Gen G τ 𝒞 ∧ ∀ a p, 𝒞 a p → ∃ k (ι : Fin k → Fin n) ρ J (A : Finset (Fin k)),
k + (J.length + 2) * s₀ ≤ n ∧ (∀ b ∈ p.support, b < τ b → ∃ u ∈ A, ι u = b ∨ ι u = τ b) ∧
∑ u ∈ A, Nat.card {φ // RealIn G G τ ι ρ J φ ∧ ¬ Keep τ ι u φ} < Nat.card {φ // RealIn G G τ ι ρ J φ}`.
Keep `s₀` existential: with `s₀` universal the statement is false (take `s₀ = n − t`).

## 1. Files, commands

| What | Path |
|---|---|
| Lean (`r63_bigsep.lean` lines 1–4159 verbatim, namespace `Recon.Scratch.R64L`, its `#print` block dropped; additions after `ROUND 64 ADDITIONS`, line 4161) | `lean/Recon/Scratch/<R>/r64_local.lean`, archive `r64_local.lean.txt` here |
| compiler output, sha256 | `compile.log` (`build.sh.txt` = the assembly script used; its parts lived in the session scratchpad) |
| script (one graph per run) | `local_check.py` (+ `pmlib.py`, copy of `r62/sep/pmlib.py`) |
| logs | `w7_local.log` (`python3 local_check.py 'S?~uEAiTTIJOe[XkQvzR}KNor{M]W@e]C' 4 --seeds 20 --twocard`), `t8_local.log` (`python3 local_check.py ../../r62/redteam/t8.g6 5 --seeds 40 --twocard`), `t8_cycles.log` (the same with `--cycle a,b,c` for each basis cycle, lines (b), (c) only) |

`cd lean && lake env lean Recon/Scratch/<R>/r64_local.lean` (about 15 s, exit 0). Imports:
`Mathlib`, checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag` (as r62/r63). Whole
proofs compile. `Val`, `Loc`, `RigidOn`, `RealIn`, `Keep`, `AlmostAut`, `Gen`, `LocalClass` are
definitions, not theorems.

## 2. Compiled statements (round-64 part)

Definitions.
- `Val G τ Q T U`, `Loc G τ Q U` (copied from `r62_sep.lean`): `Q` is a coboundary on MG[U].
- `RigidOn G τ ι ρ J W := ∀ φ, φ ρ = ι ρ → (∀ u v, φ u = φ v ↔ ι u = ι v) → (∀ u v, G.Adj (φ u)
  (φ v) ↔ G.Adj (ι u) (ι v)) → (∀ w ∈ J, φ w = ι w ∨ φ w = τ (ι w)) → ∀ u, τ (ι u) ≠ ι u →
  min (ι u) (τ (ι u)) ∈ W → φ u = ι u ∨ φ u = τ (ι u)`. `rigidOn_univ_iff`: `W = univ` is the
  hypothesis `hrig` of r63's `cut_of_ties`. `rigidOn_mono`.
- `RealIn X G τ ι ρ J φ` (rooted realisation in `X` of the type of `ι` in `G`, keeping the orbits
  of `J`), `Keep τ ι u φ := φ u = ι u ∨ φ u = τ (ι u)`; `rigidOn_iff`.

Goal A.
- **`loc_of_ties`** `(G τ hτ haut Q hQM) (s₀ m) (hspan : SpanBound G τ s₀) (htie : ∀ k' F σ,
  k' ≤ m → ∀ y, rh F σ (TW G τ Q) y = rh F σ G y) (ι ρ J) (hk : k + (J.length + 1) * s₀ ≤ m)
  (W : Finset (Fin n)) (hcov : ∀ a ∈ W, a < τ a → ∃ u, ι u = a ∨ ι u = τ a)
  (hrig : RigidOn G τ ι ρ J W) : Loc G τ Q W`. G-only, no H1, no deck.
- `dp_of_val`, **`even_of_loc`** (`Loc W` and a closed walk supported in `W` ⇒ `dp = 1`),
  **`cycle_even_of_ties`** (same hypotheses with `W = p.support.toFinset` ⇒ `dp … p = 1`).
- **`cut_or_odd_cycle`** (`Q ⊆ E(MG)` is a cut or some walk with `IsCycle` has `dp = -1`),
  `loc_of_cut`, **`cut_iff_cycles_even`**.
- **`loc_of_copy`** (step C alone; no ties): a map `φ₀` into `G^Q` with the kernel and pulled-back
  adjacency of `ι` keeping the orbit of every `u ∈ A`, `A` covering `W`, gives `Loc G τ Q W`.
- `real_tie`, `real_keep_tie` (ties of the numbers of realisations, `|J|` and `|J| + 1` pins),
  **`loc_of_ties_count`**: as `loc_of_ties` with `(A : Finset (Fin k)) (hcov : ∀ a ∈ W, a < τ a →
  ∃ u ∈ A, …) (hcount : ∑ u ∈ A, Nat.card {φ // RealIn G G τ ι ρ J φ ∧ ¬ Keep τ ι u φ} <
  Nat.card {φ // RealIn G G τ ι ρ J φ})`. `no_moved_of_rigidOn`, `count_of_rigidOn`: rigidity is
  the case of no incidence.
- **`odd_cycle_nonrigid_of_noncut`**, **`odd_cycle_count_of_noncut`** (G-only contrapositives:
  ties up to `m` and `Q` not a cut give a `Q`-odd cycle all of whose data in range fail).
- `hypo_ties`, **`hypo_cycle_even`** `(hn h1 Q hQM hcards s₀ t hspan htree hst) (p) (ι ρ J)
  (hk : k + (J.length + 2) * s₀ ≤ n) (hcov) (hrig : RigidOn G τ ι ρ J p.support.toFinset) :
  dp … p = 1`.
- **`hypo_odd_cycle_nonrigid`** `(hn) (G τ) (h1 : H1 G τ) (s₀ t) (hspan) (htree)
  (hst : s₀ + t ≤ n) (H) (hhyp : Recon.Hypomorphic G H) (hni : ¬ Nonempty (G ≃g H)) :
  ∃ Q a (p : (MG G τ).Walk a a), ↑Q ⊆ (MG G τ).edgeSet ∧ Nonempty (TW G τ Q ≃g H) ∧ (∀ v,
  Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v)) ∧ p.IsCycle ∧ dp … p = -1 ∧
  (∀ k ι ρ J, k + (J.length + 2) * s₀ ≤ n → (∀ b ∈ p.support, ∃ u, ι u = b ∨ ι u = τ b) →
  ¬ RigidOn G τ ι ρ J p.support.toFinset) ∧ ∀ k ι ρ J A, k + (J.length + 2) * s₀ ≤ n → (cover by
  A) → Nat.card {realisations} ≤ ∑ u ∈ A, Nat.card {realisations ∧ ¬ Keep τ ι u φ}`.
  Here `s₀`, `t` are hypotheses of a theorem (fine); a smaller `s₀` gives a stronger conclusion.
- `Gen`, `gen_cycles`, `LocalClass`, **`local_reconstructible`**, **`bigsep_le_local`**,
  `reconstructible_of_le_local`. Degenerate branch as in r63: `τ = id` (MG edgeless) is allowed
  and harmless; it is irrelevant to the leaf.

Goal B (statement level).
- `rigidOn_of_pinned` (all vertices over `W` pinned: the `cheap_cut` regime, cost
  `|p|·(s₀ + 1) + 2·s₀ ≤ n`; r62's `cheap_no_bad` has the better `|p|·s₀ + 1 ≤ n`).
- **`not_rigidOn_of_map`** `(κ : Fin n → Fin n)` injective and adjacency-preserving on the range
  of `ι`, `κ (ι ρ) = ι ρ`, pins kept, some `ι u` over `W` moved out of its orbit ⇒
  `¬ RigidOn G τ ι ρ J W`.
- `AlmostAut G τ U x W := ∃ U' (e : G.induce U ≃g G.induce U'), (∀ z : U, z.1 = x → (e z).1 = x)
  ∧ ∃ z : U, τ z.1 ≠ z.1 ∧ min z.1 (τ z.1) ∈ W ∧ (e z).1 ≠ z.1 ∧ (e z).1 ≠ τ z.1`;
  **`almostAut_iff_not_rigidOn`** `(hinj : Function.Injective ι) : AlmostAut G τ (Set.range ι)
  (ι ρ) W ↔ ¬ RigidOn G τ ι ρ [] W`.
- **`leaf_unique_copy_nonrigid`** (hypothesis: the leaf's negated `unique_copy_gluing` conjunct,
  verbatim): `∀ u v, u ≠ v → (∃ T : Finset (Fin n), ↑T ≠ {u, v}ᶜ ∧ Nonempty (G.induce {u, v}ᶜ ≃g
  G.induce ↑T)) ∨ ∃ g : G.induce {u, v}ᶜ ≃g G.induce {u, v}ᶜ, ∃ x, ¬ (G.Adj u (g x).1 ↔
  G.Adj u x.1)`.
- **`h1_full_rigid`** `(h1 : H1 G τ) (φ : Fin n → Fin n) (hinj) (hadj : ∀ u v, G.Adj (φ u) (φ v) ↔
  G.Adj u v) (x) : φ x = x ∨ φ x = τ x`; `rigidOn_full` (the datum `ι = id`, `k = n`, is rigid on
  every `W`; out of range).

## 3. Scripts (`local_check.py <g6> <s0>`; `J = []`, `k = n − 2·s0`; every `U` meets EVERY pair)

Both graphs: D2 (diam G = diam Gᶜ = 2), integral H1 in rank form (12 = 12), MG cyclic.
`s0`, `t` are the r62 script values (W7: 4, 6; T8: 5, 6). Neither is a leaf member.

| graph | cycle `C` (representatives) | data (U, x) | `RigidOn` on `C` | counting form on `C` |
|---|---|---|---|---|
| W7 (n = 20; ¬WD, WF class by r61) | [0, 12, 6, 14] | 240 | 187 | 187 |
| T8 (n = 20; WD) | each of the 6 basis triangles | 400 each | 18 – 41 | 87 – 128 |

So T8 and W7 are in `LocalClass` at script level (membership of `SpanBound` / `TreeSpan` is a
script fact). All basis cycles of both are also inside the cheap range `|C|·s0 + 1 ≤ n`.
The calibration graph `cct_L25` (n = 50, a `Q`-odd Hamiltonian 25-cycle of MG, outside the cheap
range `|C| ≤ 8`) has a globally rigid datum by r63 (`rigid_cal.log`), hence a local one.

**Explicit almost-automorphisms at `|S| = 2·s0`** (re-verified in the script independently of the
enumeration: injective, induced, root fixed):
- W7: `S = {3, 6, 11, 14, 16, 17, 18, 19}`, root 8, `φ`: 0 ↔ 4, 1 ↔ 5, 2 → 6, 7 → 3, 10 → 11,
  15 → 14, identity elsewhere; image `V − {2, 7, 10, 15, 16, 17, 18, 19}`; vertex 0 over `C` goes
  to 4 (orbit {0, 1}).
- T8: `S = {0, 2, 5, 6, 10, 12, 14, 16, 17, 18}`, root 1, `φ`: 3 → 6, 9 ↔ 13; vertex 9 over
  `C = [6, 8, 14]` leaves its orbit {8, 9}.

**The leaf's `unique_copy_gluing` clause on these graphs:** the clause BODY holds for 10 (W7) and
12 (T8) of the 380 ordered pairs, so both graphs fail this leaf conjunct as well; 176 of the 190
pair-cards `G − {u, v}` have a second induced copy in `G`. Almost-automorphisms at two deleted
vertices are the rule on D2 ∧ H1 ∧ cyclic graphs, not the exception.

## 4. Goal B: which leaf clause does an almost-automorphism contradict? None

Size budget. At `J = []` the datum is `U = V − S` with `|S| ≥ 2·s₀`; each pin costs `s₀` more.
The rooted ties reach `n − s₀` vertices (`pm_cheap_two`), one pin for step B costs another `s₀`.
With the observed `s₀ = 4–5`, `|S| ≥ 8–10`. The leaf's card clauses speak about `|S| ≤ 2`
(three marked vertices in W3). Nothing in the leaf bounds `s₀` or `t`.

Polarity. The leaf is: metric clauses ∧ (∃ τ integral H1, every such τ has cyclic MG) ∧ a
conjunction of NEGATED class bodies. An almost-automorphism family is an existence-of-symmetry
statement. It can contradict a negated body only by PROVING that body. Body by body (order of the
leaf's Lean text; names of the checked sibling children):

| negated body | conjunct of the body that a family of almost-automorphisms cannot supply |
|---|---|
| `pure_degree_class` | ∀ pair-card isomorphisms between cards at a degree class: adjacency of the deleted pair is preserved (rigidity; an almost-automorphism can only falsify it) |
| `unique_copy_gluing` | the pair-card has a unique copy ∧ automorphisms factor (rigidity); compiled polarity: `leaf_unique_copy_nonrigid` |
| `level_half_pure` | ∀ pair-card isomorphisms ⇒ adjacency (rigidity) |
| `two_card_narrow` | third conjunct IS an almost-automorphism at `|S| = 1` (a card isomorphism that does not carry N(u) into N(u')), but the body also needs: all degrees in {d, d+1} ∧ same-degree cards isomorphic |
| `pointed_pair_asymmetric`, `pointed_pair_symmetric` | count inequalities ∧ every automorphism of the pair-card keeps G-degrees (rigidity) |
| `unique_switch` | third conjunct as in `two_card_narrow` (`|S| = 1`), but the body also needs the affine second-degree relation ∧ a nonsingular shift |
| `pointed_triple_window` | count inequality ∧ automorphisms of pair-cards fixing the mark keep N(x) or degrees (rigidity) |
| `slice_determined`, `aligned_switch_kelly4`, `wf` | ∀ K / ∀ D / ∀ Q … ⇒ isomorphic or cut (determination) |
| `walk_degree_corank_one`, `walk_rigid_apex` | linear algebra of walk vectors |
| `h1_rigid_connected`, `g`, `q`, `p`, `h`, `pin_x`, `y` | each contains a quotient rigidity (∀ permutations commuting with τ and preserving block types ⇒ orbit-preserving, or `rigidAt`) |
| `pr` | ∃ s z ∀ r v ∀ pair-card isomorphisms f: degree-keeping on isolated degrees ⇒ adjacency transfer (rigidity) |

Only `two_card_narrow` and `unique_switch` have a body conjunct of the same polarity as an
almost-automorphism, and both at `|S| = 1` and behind side conditions (near-regularity; affine
relation and nonsingularity) that the leaf does not provide. Under integral H1 an `|S| = 1`
almost-automorphism `G − u ≃ G − u'` moving an orbit cannot carry N(u) onto N(u') (it would
extend to an automorphism, against `h1_full_rigid`; the extension step is a sketch, not
compiled). So the task's example pattern "S a single vertex ⇒ excluded by clause X" would be
X = `unique_switch` or `two_card_narrow` under their side conditions; Goal A cannot reach
`|S| = 1` (cost `2·s₀`).

In the other direction the leaf supplies almost-automorphisms:
- `|S| = 2`, every pair: `leaf_unique_copy_nonrigid` (compiled); negated `pure_degree_class`
  gives, for every `u`, a pair-card isomorphism `G − {x, y} ≃ G − {x', y'}` at the degree of `u`
  with `x ~ y` and `x' ≁ y'` or conversely (unfolding; not compiled).
- Coordinator caution (1): for a moved `u`, the negated `p` body gives `¬ rigidAt` or a second
  partner in the card or an odd-order `κ ∈ Aut(G − {u, τu})` inverted by τ that breaks degree
  parity, hence is not orbit-preserving (`pin_x`, `y` are the variants with star obstructions;
  only one of the three disjuncts yields `κ`). By `not_rigidOn_of_map` such a `κ`
  refutes rigidity of every datum whose range avoids `{u, τu}`, whose root it fixes and whose
  pins it keeps. So a usable datum must have `U` meeting every pair with such a `κ` (the script
  makes `U` meet every pair; this fits the budget iff `p + 2·s₀ ≤ n`), or a root moved by `κ`.
  "Local" therefore means: rigidity is required only OVER the pairs of `p`; `U` stays large.

Consequence. The leaf's clauses assert non-rigidity at 2 deleted vertices; Goal A needs
non-rigidity at `(|J| + 2)·s₀` deleted vertices over one cycle; non-rigidity passes to smaller
`U` (restriction of `φ`) whenever root and moved vertex survive. The leaf's clauses make the
necessary condition of Goal A easier to meet, not harder. No clause applies; `LocalClass` is not
proposed (its negation is G-only and nothing consumes it).

## 5. Sketches (NOT compiled)

- Scale: `S = ∅` rigid (compiled, H1 only); `|S| = 2` non-rigid on the leaf (compiled polarity);
  the blocker sits at `|S| = (|J| + 2)·s₀`. What the compiled transport gives is equality of the
  rooted induced profiles of `G^Q` and `G` on `n − s₀` vertices at every vertex, with pins; the
  open question is rooted reconstruction of `G` from its `s₀`-vertex-deleted rooted profiles with
  orbit pins (ℓ-deck reconstruction is the unrooted analogue; Nýdl 1992, Spinoza–West 2019,
  UNVERIFIED).
- Counting form with two extra pins (Bonferroni of order 3) would sharpen `loc_of_ties_count` at
  cost `(|J| + 4)·s₀`; not needed on the graphs tried.
- Arcs do not help: data on arcs of a cycle give `Loc` on paths, which is empty; the labels of
  two rooted realisations agree only at a common root, and a datum has one root.

## 6. Next obligation

`∀ n G, <leaf class> n G → LocalClass n G`, or a D2 ∧ H1 graph with cyclic MG, admissible
`s₀ + t ≤ n`, a non-cut WD-tied `Q`, such that the closed walks having a counting datum in range
do not form a generating family (`Gen` fails for them). The polarity table says the first cannot
come from the leaf's negated clauses; it would have to come from integral H1 and the metric
clauses alone, i.e. be a theorem about all D2 ∧ H1 graphs with room `p + 2·s₀ ≤ n`.
