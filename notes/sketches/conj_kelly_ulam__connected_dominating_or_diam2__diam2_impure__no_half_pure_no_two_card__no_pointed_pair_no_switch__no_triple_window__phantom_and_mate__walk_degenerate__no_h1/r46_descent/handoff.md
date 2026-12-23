# Round 46 handoff: pair descent fed into D-noH1; the `D' = ∅` case; Lauri's dichotomy

Status: **compiler artifact only. Nothing here is checked, nothing was submitted** (no desk,
gate, git or borg write). Every theorem listed compiles locally; that is not a recorded result.

- Draft: `lean/Recon/Scratch/<D-noH1 id>/r46_descent.lean` (819 lines; Scratch is gitignored).
  Archive here: `r46_descent.lean.txt` (byte-identical, `cmp` clean), `r46_descent_body.lean.txt`
  (hand-written part), `gen46.py` (pastes the leaf predicate verbatim from the trusted statement
  file in front of the body), `compile.out`.
- Compile: `cd lean && lake env lean Recon/Scratch/<D-noH1 id>/r46_descent.lean`
  → exit 0, no error, no warning, **no placeholder** (no `sorry`/`admit`); 19 `#print axioms`
  lines, each `[propext, Classical.choice, Quot.sound]` or `[propext, Quot.sound]`.
- Imports: `Mathlib`, the leaf statement module, and the checked
  `Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class`
  (used: `bit_law`, `ncard_iso`, `restrictIso`, `iterIso`).
- Fidelity pin: `S_<leaf> = Recon.ClassReconstructible LeafPred` by `rfl`. Clause projections,
  each type-checked against a local reading: `leaf_not_pure` `= h.1.1.1.1.1.2.2.2.1`,
  `leaf_not_twoCard` `= h.1.1.1.1.1.2.2.2.2.1`, `leaf_not_halfPure` `= h.1.1.1.1.1.2.2.2.2.2.1`,
  `leaf_not_nearRegHom` `= h.1.1.1.1.1.2.2.2.2.2.2`, `leaf_not_walkLin` `= h.1.1.1.1.2.2.2`.

## 1. Outcome

**(1) does not close.** The terminal configuration with empty deleted set,

```lean
def Cfg0 (G : SimpleGraph (Fin n)) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ ¬ G.Adj a c ∧
    Nonempty (G.induce ({a, b}ᶜ : Set (Fin n)) ≃g G.induce ({a, c}ᶜ : Set (Fin n)))
```

contradicts no leaf clause. It goes the *same way* as three of them (it refutes their
witnesses), it is conditionally excluded by two (similar case only, extra hypotheses needed),
and it is neutral for the rest. So **(2) is not available**: "the leaf forces `D' ≠ ∅`" is
equivalent to the unproved Prop `NoCfg0OnLeaf` (statement only in the file; no clause supports
it). **(3) is done locally**: `lauriDichotomy : LauriDichotomy` compiles (the librarian's
statement, verbatim), via `lauri` for any finite vertex type.

## 2. What compiles (complete proofs)

| Theorem | Statement |
|---|---|
| `pairDescent G p …` | descent in **both orientations**: `(G.Adj x y ↔ p)`, `¬ (G.Adj u v ↔ p)`, `G − {x,y} ≃ G − {u,v}` give `D a b c`, distinct, outside `D`, `(G.Adj a b ↔ p)`, `¬ (G.Adj a c ↔ p)`, `{a,c} = {u,v}`, `G − (D ∪ {a,b}) ≃ G − (D ∪ {a,c})`, and **`x, y ∈ D` when the pairs are disjoint** |
| `pairDescent_true : PairDescent` | the librarian's Prop, verbatim (`p := True`) |
| `cfg0_iff_descent_empty` | `Cfg0` is literally the output at `D = ∅` |
| `cfg0_of_overlap` | an impure coincidence between **overlapping** pairs is a `Cfg0` |
| `disjoint_of_no_cfg0` | no `Cfg0` in `G` ⇒ every impure coincidence has disjoint pairs (conditional form of (2)) |
| `cfg0_deg` | `deg b = deg c + 1` |
| `cfg0_of_card_aut` | **genericity**: `ψ ∈ Aut(G − a)`, `a ~ b`, `a ≁ ψ b` ⇒ `Cfg0 G a b (ψ b)` |
| `cfg0_anchor` | explicit witness on `Fin 3` (edge `0–1` plus isolated `2`): non-vacuity |
| `cfg0_not_pureAt` | `Cfg0 a b c`, `deg a = deg u` ⇒ `¬ PureAt G u` |
| `cfg0_not_halfPureAt` | `Cfg0 a b c` ⇒ `¬ HalfPureAt G a` (level `j = deg c`, both disjuncts fail) |
| `cfg0_not_twoCardAt` | `Cfg0 a b c` ⇒ `¬ TwoCardAt G a b ∧ ¬ TwoCardAt G a c` (2-card not unique) |
| `not_halfPure_of_cfg0`, `not_pure_of_cfg0` | `Cfg0` at every apex (resp. an apex in every degree class) **implies** the leaf's negated half-pure (resp. P) clause |
| `cfg0_trichotomy` | `Cfg0 a b c` ⇒ `b, c` similar in `G − a`, or `LauriAlt (G − a) b c` |
| `cfg0_pointed_iff` | `(a, c) ∈ S2(a, b)` (T+/T explained set, literal text) ⇔ `b, c` similar in `G − a` |
| `leaf_cfg0_similar` | leaf ∧ `Cfg0` ∧ similar ⇒ `¬ NearRegHom G` ∧ `∀ A B, WalkLin G A B → ¬ NonEig G (A − deg a)` |
| `leaf_descent_class` | leaf ⇒ in every degree class a terminal `(D, a, b, c)` with `deg a = deg u ∨ deg c = deg u` |
| `leaf_descent_vertex` | leaf ⇒ every vertex `u` is an end of an adjacent terminal pair `{u, y}` (`deg y = j + 1`) and of a non-adjacent terminal pair `{u, y}` (`deg y = j`), same `j` |
| `swapExt`, `lauri`, `lauriDichotomy` | swap extension; Lauri's dichotomy for `[Finite V]`; the `Fin n` Prop |

## 3. Clause by clause against `Cfg0 a b c` (item 1)

| Leaf clause (negated class) | Relation to `Cfg0` | Extra condition the class would need |
|---|---|---|
| `¬ P` (`pure_degree_class`) | `Cfg0` refutes the witness of `a`'s degree class | none: same direction as the leaf |
| `¬ two_card` | refutes witnesses `(a,b)`, `(a,c)` | same direction |
| `¬ half_pure` | refutes the witness `u = a` | same direction; the clause's own two coincidences at `u` specialise to `Cfg0` when `x' = u` |
| `¬ (NearRegHom ∧ ∃ CardIsoMoves)` | similar case gives `CardIsoMoves a a` | `NearRegHom G` (degrees in `{d, d+1}`, equal degrees ⇒ isomorphic cards). The pseudo-similar case gives no card isomorphism at all |
| `¬ (WalkLin ∧ NonEig ∧ CardIsoMoves)` | similar case gives `CardIsoMoves a a` | `WalkLin G A B` and `A − deg a` not an integer eigenvalue |
| `¬ T+`, `¬ T` | one element `(a,c)` of the coincidence set at `(a,b)`; explained iff similar | `OutWin`, the strict count `|S1| < |S2|`, (K); for T a pointed swap of two **different** cards. One coincidence gives no count |
| `¬ W3` | marked triples `(a,b,z) ↦ (a,c,e z)`, no count control | `|T1| < |T2|`, (K3) |
| slice / kelly4 / corank / rigid apex / H1 involution | neutral | universal statements over `K`, `D`, walk vectors; `Cfg0` yields no automorphism of `G` |

The last three rows are a reading of the clause text, not Lean theorems (only
`cfg0_pointed_iff` is compiled for T+/T).

Why no contradiction can come from this alone: every class predicate is "∃ witness, ∀
coincidences (or ∀ K) …", and `Cfg0` is one existential coincidence. `cfg0_of_card_aut` shows it
is produced by any card automorphism that does not extend, with no control over the rest of `G`.
A formal independence proof would need a leaf member with `Cfg0`; no leaf member is known, so
independence is **not established** here.

## 4. Next obligation

Consumer: the D-noH1 leaf. The descent is a normal form at every vertex
(`leaf_descent_vertex`), not a reduction. Exact missing lemma for item (2), statement only:

```lean
def NoCfg0OnLeaf : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), LeafPred n G → ∀ a b c : Fin n, ¬ Cfg0 G a b c
```

Blocker: mathematical, not API. The only checked consumers of the shallow case are the two
`CardIsoMoves` clauses, and only in the similar branch. The pseudo-similar branch
(`LauriAlt (G − a) b c`, branch 2) descends to a 3-card coincidence
`G − {a,c,w} ≃ G − {a,c,b}` that no deck-level clause sees. Universality check: the descent and
Lauri's dichotomy hold for any relational structure (tournaments, 3-graphs); only `cfg0_deg`
uses the graph edge count, so nothing here can by itself separate graphs from Kocay's or
Stockmeyer's settings.
