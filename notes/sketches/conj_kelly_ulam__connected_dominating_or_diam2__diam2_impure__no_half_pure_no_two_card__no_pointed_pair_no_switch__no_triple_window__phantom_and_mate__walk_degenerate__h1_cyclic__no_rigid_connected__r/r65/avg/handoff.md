# r65 AVG handoff: averaged counting form, global partial-isomorphism form, a deletion-robust certificate, and a D2 ∧ H1 graph outside `LocalClass`

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no hole, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). "Script" = one explicit graph, exact
exhaustive enumeration (C, re-checked in pure Python on the witness). "Sketch" = paper argument.
No gate, desk write, git or borg message. `<R>` = this step id; leaf = `<R>__x__rest__r__r__r__r`.
2026-12-26.

## Verdict

- **Goal 1: compiles**, and is logically empty as a weakening. `loc_of_avg`, `cycle_even_of_avg`,
  `hypo_cycle_even_avg` (weights `w : D → ℕ` over any finite family of data, each in range, each
  covering the pairs of `p`). `datum_of_avg`: an averaged strict inequality always contains ONE
  datum with the strict inequality (weighted pigeonhole), so the averaged class IS `LocalClass`.
  Averaging can only be a proof method for the last conjunct of `LocalClass`.
- **Goal 1, global form: compiles.** `loc_of_piso_count`, `hypo_cycle_even_piso`: with uniform
  weights over all injective `ι : Fin k → Fin n` meeting the pairs of `p` and all roots, the two
  sums are `Nat.card`s of rooted labelled partial self-isomorphisms of `G` (with / without a
  marked vertex over `p` moved out of its τ-orbit). `real_card_eq_emb`, `bad_card_eq_emb`: per
  datum these are counts of root-fixing `G.induce (Set.range ι) ↪g G`.
- **Goal 2: not obtained; the uniform averaged inequality is FALSE on an explicit D2 ∧ H1 ∧
  cyclic graph that has good data** (script, exhaustive: T8, triangle `[6, 8, 14]`, every `k`;
  section 3). Reason: heavy tails. Non-rigid data carry many realisations, each moving several
  vertices; rigid data carry one. On W7 (4-cycle `[0, 12, 6, 14]`) the uniform inequality holds
  for `k = 10, 11, 12` and fails for `k ≤ 9`.
- **Goal 2, what compiles instead (G-only, no H1, no rigidity hypothesis):** `cdg_le_of_same_type`
  (degrees and codegrees change by at most `n - k` between `G` and any induced copy on `k`
  vertices), `poss_of_cert` / `rigidOn_of_cert` / `count_of_cert` (a propagation certificate:
  root, pins, degree-isolated seeds at no pin cost, then resolution by adjacency or codegree gap
  `> n - k`), `CertClass`, `cert_le_local`, `cert_reconstructible`. Needs degree gaps larger than
  `2·s₀`, so it is an asymptotic-regime condition (Babai–Erdős–Selkow style, UNVERIFIED
  citation); it has no member among the n ≤ 20 graphs of earlier rounds. NOT proposed.
- **Goal 3: one explicit graph outside `LocalClass` with nonempty range** (script, exhaustive;
  section 4): n = 14, D2, integral H1, MG = a 6-cycle, `s₀ = t = 4`, range exactly `k = 6`.
  All 384 data fail. It satisfies WD (unicyclic MG), so it lies in a checked class and is not a
  leaf graph. No witness with a diagonal-tied non-cut `Q` was found (K₅ family: every hit is in
  the cheap range). In every sampled graph with room `k_max − |p| ≥ 1` a datum exists.

**Exact blocker** (unchanged from r64, now with three constraints on any proof): the last
conjunct of `LocalClass` for the leaf's `G`. (a) It cannot be reached by a uniform average
(T8). (b) It is false for D2 ∧ H1 ∧ cyclic alone when `|p| + 2·s₀ = n` (n = 14 witness), so a
proof must use room, or a leaf clause that the witness violates (it is WD). (c) The leaf bounds
neither `s₀` nor the room.

## 1. Files, commands

| What | Path |
|---|---|
| Lean (`r64_local.lean` lines 1–5172 verbatim, namespace `Recon.Scratch.R65A`, its `#print` block dropped; additions after `ROUND 65 ADDITIONS`, line 5174) | `lean/Recon/Scratch/<R>/r65_avg.lean`, archive `r65_avg.lean.txt` here |
| compiler output, sha256 | `compile.log` (`build.sh.txt` = assembly script; its parts lived in the session scratchpad) |
| exhaustive enumerator of data (C) | `datum_enum.c` (`gcc -O2 -o datum_enum datum_enum.c`, next to `avg_lib.py`) |
| one graph: profile, costs, all data for a cycle | `one_graph.py`; WD/WF status `status_wd_wf.py`; pure-Python re-check `indep_check.py` |
| seeded hunts for one witness | `search.py` (random decorations), `search_circ.py` (circulant decorations, optional non-minimal `s₀`), `search_cct5.py`, `search_cct5u.py` (K₅ matching graph, tied `Q`) |
| logs | `t8_avg.log`, `w7_avg.log`, `witness_n14.log`, `search.log` |

`cd lean && lake env lean Recon/Scratch/<R>/r65_avg.lean` (about 15 s, exit 0). Imports: `Mathlib`,
checked `L_kelly_hom_count`, checked `L_<R>__x__rest__r__walk_diag` (as r62–r64). Whole proofs
compile. `Cov`, `OverW`, `cdg`, `Poss`, `CertAt`, `CertClass`, `RoomTarget` are definitions.

## 2. Compiled statements (round-65 part)

Goal 1.
- `exists_lt_of_wsum_lt (s : Finset D) (w bad real : D → ℕ) (h : ∑ d ∈ s, w d * bad d <
  ∑ d ∈ s, w d * real d) : ∃ d ∈ s, bad d < real d`.
- **`loc_of_avg`** `(G τ hτ haut Q hQM s₀ m hspan htie) {D} (s : Finset D) (w k : D → ℕ)
  (ι : ∀ d, Fin (k d) → Fin n) (ρ : ∀ d, Fin (k d)) (J : ∀ d, List (Fin (k d)))
  (A : ∀ d, Finset (Fin (k d))) (W) (hk : ∀ d ∈ s, k d + ((J d).length + 1) * s₀ ≤ m)
  (hcov : ∀ d ∈ s, ∀ a ∈ W, a < τ a → ∃ u ∈ A d, ι d u = a ∨ ι d u = τ a)
  (havg : ∑ d ∈ s, w d * ∑ u ∈ A d, Nat.card {φ // RealIn G G τ (ι d) (ρ d) (J d) φ ∧
  ¬ Keep τ (ι d) u φ} < ∑ d ∈ s, w d * Nat.card {φ // RealIn G G τ (ι d) (ρ d) (J d) φ}) :
  Loc G τ Q W`.
- **`cycle_even_of_avg`** (same, `W = p.support.toFinset`, conclusion `dp … p = 1`);
  **`hypo_cycle_even_avg`** (integral H1, card-aligned `G^Q`, `SpanBound s₀`, `TreeSpan t`,
  `s₀ + t ≤ n`, range `k d + (|J d| + 2) * s₀ ≤ n`).
- **`datum_of_avg`**: the same averaged hypothesis gives `∃ k' ι' ρ' J' A'`, the per-walk datum
  of `LocalClass` verbatim.
- `sum_card_fibre`; `Cov τ W ι := ∀ a ∈ W, a < τ a → ∃ u, ι u = a ∨ ι u = τ a`;
  `OverW τ W ι u := τ (ι u) ≠ ι u ∧ min (ι u) (τ (ι u)) ∈ W`.
- **`loc_of_piso_count`** `(… ties up to m) (k) (hk : k + s₀ ≤ m) (W) (hcount :
  Nat.card {q : ((Fin k → Fin n) × Fin k) × (Fin k × (Fin k → Fin n)) // (Function.Injective
  q.1.1 ∧ Cov τ W q.1.1) ∧ OverW τ W q.1.1 q.2.1 ∧ RealIn G G τ q.1.1 q.1.2 [] q.2.2 ∧
  ¬ Keep τ q.1.1 q.2.1 q.2.2} < Nat.card {q : ((Fin k → Fin n) × Fin k) × (Fin k → Fin n) //
  (Function.Injective q.1.1 ∧ Cov τ W q.1.1) ∧ RealIn G G τ q.1.1 q.1.2 [] q.2}) : Loc G τ Q W`.
  `q = ((ι, ρ), (u, φ))` resp. `((ι, ρ), φ)`; every unlabelled `(U, x, φ)` is counted `k!` times
  on both sides. **`hypo_cycle_even_piso`**: the hypomorph form, `k + 2 * s₀ ≤ n`.
- `realEmbEquiv`, **`real_card_eq_emb`** `(hinj : Function.Injective ι) : Nat.card {φ // RealIn G
  G τ ι ρ [] φ} = Nat.card {f : G.induce (Set.range ι) ↪g G // f ⟨ι ρ, ρ, rfl⟩ = ι ρ}`,
  **`bad_card_eq_emb`** (the same with `¬ (f ⟨ι u, u, rfl⟩ = ι u ∨ f ⟨ι u, u, rfl⟩ = τ (ι u))`).

Goal 2 (partial).
- `cdg G x y := Nat.card {z // G.Adj x z ∧ G.Adj y z}` (`cdg G x x` = degree).
  **`cdg_le_of_same_type`** `(α β : Fin k → Fin n) (hα hβ : injective) (hadj : ∀ u v, G.Adj (α u)
  (α v) ↔ G.Adj (β u) (β v)) (u b) : cdg G (α u) (α b) ≤ cdg G (β u) (β b) + (n - k)`.
- `Poss τ ι ex b y := y = ι b ∨ (¬ ex b ∧ y = τ (ι b))`. `CertAt G τ ι ρ J L ex r u :=
  u = ρ ∨ ((ex u → τ (ι u) = ι u) ∧ (u ∈ J ∨ ∀ z, cdg G z z ≤ cdg G (ι u) (ι u) + (n - k) →
  cdg G (ι u) (ι u) ≤ cdg G z z + (n - k) → z = ι u ∨ z = τ (ι u))) ∨ ∀ z, ¬ Poss τ ι ex u z →
  ∃ b ∈ L, r b < r u ∧ ∀ y, Poss τ ι ex b y → (¬ (G.Adj y z ↔ G.Adj (ι b) (ι u)) ∨
  cdg G y z + (n - k) < cdg G (ι b) (ι u) ∨ cdg G (ι b) (ι u) + (n - k) < cdg G y z)`.
- **`poss_of_cert`** `(hinj) (hcert : ∀ u ∈ L, CertAt G τ ι ρ J L ex r u) (φ) (hφ : RealIn G G τ ι
  ρ J φ) : ∀ u ∈ L, Poss τ ι ex u (φ u)` (strong induction on the rank `r`);
  **`rigidOn_of_cert`**, **`count_of_cert`** (`A = L`, no incidence), `CertClass`,
  **`cert_le_local`**, `cert_reconstructible`.
- Statement probe: `RoomTarget c` (every cycle `p` of MG of an integral-H1 graph with
  `p.length + 2 * s₀ + c ≤ n` has a counting datum; a CANDIDATE Prop) and its consumer
  **`local_of_roomTarget`**. Script status: `RoomTarget 0` fails (section 4); `c ≥ 1` unknown.
  It quantifies over all admissible `s₀`, more than `LocalClass` needs; do not adopt it as a
  target without that caveat.

## 3. The uniform average (scripts; exact, exhaustive over ALL data covering the cycle)

`one_graph.py <g6> <npairs> --s0 S --t T --cycle …`: every `U` meeting every pair of the cycle
with `|U| ≤ n − 2·s₀`, every root, `J = []`; every single pin when `|U| ≤ n − 3·s₀`. Columns:
data, rooted orbit-rigid, counting form (best `A` = one vertex per pair), and the uniform sums
of `loc_of_piso_count` (Σ realisations vs Σ incidences with `A` = all vertices over the cycle).

| graph, cycle | k | data | rigid | count | Σ realisations | Σ incidences | uniform inequality |
|---|---|---|---|---|---|---|---|
| T8 (n = 20, s₀ = 5), `[6, 8, 14]` | 10 | 765050 | 89214 | 252934 | 10317646 | 20756076 | fails |
| | 9 | 489762 | 6153 | 42731 | 20150542 | 46818434 | fails |
| | ≤ 8 | | ≤ 128 | ≤ 3632 | | | fails at every k (`t8_avg.log`) |
| W7 (n = 20, s₀ = 4), `[0, 12, 6, 14]` | 12 | 747252 | 660474 | 667020 | 988530 | 282416 | holds |
| | 10 | 538340 | 395170 | 423081 | 833408 | 475476 | holds |
| | 9 | 308988 | 162302 | 193864 | 644102 | 700880 | fails |

So on T8 one third of the maximal data satisfy the counting form, yet the uniform sum fails at
every `k`: the average is dominated by non-rigid data with many realisations. A proof of the
last conjunct of `LocalClass` by uniform double counting is impossible in general; any counting
proof must bound the NUMBER of bad data (which is the existence statement again), not the
number of bad partial isomorphisms. On W7 `hypo_cycle_even_piso` applies at `k = 12`.

## 4. Goal 3: an explicit D2 ∧ H1 ∧ cyclic graph outside `LocalClass` (script)

Graph6 `MrG]UKqK[XHbK~~{?`, n = 14, τ = (0 1)(2 3)…(10 11), fixed 12, 13 (`witness_n14.log`):
- diam G = diam Gᶜ = 2; integral H1 in rank form (8 = 8 orbits); D = 4 degrees;
- MG = the 6-cycle 0–2–4–6–8–10 (all blocks straight), so every generating family contains a
  closed walk whose support is all six pairs (a closed walk that is odd on a single cycle edge);
- ranks of rooted counts by pattern size `[1, 2, 5, 8]`: `s₀ = 4` is the least spanning cost;
  trees `[1, 2, 4, 8]`: `t = 4`; `s₀ + t ≤ n`;
- range: `J = []` forces `k ≤ 14 − 8 = 6 = |p|`, so `U` is a transversal of the six pairs (64
  choices, 6 roots); pins: `k ≤ 2`, empty; larger `s₀`: empty;
- **all 384 data fail**: 0 rigid, 0 counting; Σ realisations 4120, Σ incidences 13464; the
  closest datum has 4 realisations and 11 incidences. `indep_check.py` (plain backtracking,
  Lean definitions `RealIn`, `Keep` literally) reproduces the same totals.
- Reductions used by the enumeration (sketch): a non-injective `ι` is dominated by its injective
  quotient; a covering `A` contains a transversal and the incidence sum is monotone in `A`;
  another involution with integral H1 would be orbit-preserving for τ (`h1_full_rigid`) and
  then equal to τ.
- Mechanism: the pair part is a circulant, so the reflection through the root's pair is a
  rooted induced embedding of every transversal that moves four of the six pairs; the
  two fixed vertices that break the symmetry (and give H1) do not fit into `U`.
- Leaf status: `status_wd_wf.py`: cycle space of MG has dimension 1, the non-cut class is not
  diagonal-tied, so **WDCond holds**: the graph is in the checked WD class, hence reconstructible,
  hence not a leaf graph. WF is not applicable (no tied `Q`).

Hunts (`search.log`; seeded, one hit wanted, not tables for the conjecture):
- Hamiltonian-cycle MG, random decorations: room 0 (m = 6, f = 2): 34 of 253 graphs have no
  datum; room 1 and 2 (three size classes, 1104 graphs): a datum always exists.
- Hamiltonian-cycle MG, circulant decorations: room 0: no datum in all 23; room 1–3 (including
  non-minimal `s₀` chosen to leave room exactly 1): a datum always exists (542 graphs).
- K₅ matching graph with the tied non-cut `Q = E(MG)` (r62 `cct` at L = 5): no D2 ∧ H1 graph
  with `3 + 2·s₀ ≤ n < 3·s₀ + 1`; all tied hits are in the cheap range. **A leaf-compatible
  (not WD) non-member of `LocalClass` was not found.** WD/WF failure can be checked on a
  candidate by `status_wd_wf.py`; on this witness the answer is "WD holds".

## 5. Sketches (NOT compiled)

- Why room 1–2 suffices in the hunted families: failure of a symmetry is always witnessed by
  one pair of vertices, and the rooted stabiliser of a Hamiltonian-cycle MG has order ≤ 2. A
  non-member with large room needs partial symmetries that extend to every small set of extra
  vertices without extending globally (back-and-forth of bounded depth inside `G`; CFI-like).
  Near-twins over a long MG cycle force 4-cycles of MG through them, which are in the cheap range.
- `RoomTarget c` for a fixed `c` is doubtful for matching graphs with large rooted stabilisers
  (base size of the stabiliser is a lower bound for the room). It is recorded only as a typed
  probe.
- Ideas (i), (ii) of the task: (i) the integer separating vector only says that the rooted
  counts through the deleted set differ; no contradiction. (ii) is the uniform average: false
  on T8.

## 6. Next obligation

`∀ n G, <leaf class> n G → LocalClass n G` (r64), with the refinement: the proof must fail on
the n = 14 witness, so it must use ¬WD (a diagonal-tied non-cut `Q`), another negated leaf
clause, or room `|p| + 2·s₀ < n` for a generating family. Two concrete formal next steps:
1. a leaf-compatible non-member: a D2 ∧ H1 graph with a diagonal-tied non-cut `Q` whose `Q`-odd
   cycles `p` all have `|p|·s₀ + 1 > n` and `|p| + 2·s₀ ≤ n`, checked by `one_graph.py --all`
   (exhaustive needs `n − 2·s₀ − |p|` small or n ≤ about 22); or
2. a bound on the spanning cost from leaf clauses: a statement
   `<leaf class> n G → ∃ τ s₀ t, H1 G τ ∧ SpanBound G τ s₀ ∧ TreeSpan G τ t ∧ s₀ + t ≤ n ∧
   ∀ cycles p of MG, p.length + 2 * s₀ + c ≤ n` for an explicit `c ≥ 1`, which together with
   `RoomTarget c` (open, typed, consumer `local_of_roomTarget` compiles) would close the leaf.
   Neither half is known; the leaf's polarity table (r64 §4) gives no bound on `s₀`.
