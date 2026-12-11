# T1b `BalancedCoverParityCut` — formal handoff (r25 deep sitting d_1)

Status: **sketch / Scratch artifact**. Nothing here is checked. T1b is NOT closed: one
statement-only Prop (`SectionCount`) remains. Local compilation is not checked status.

## Draft

`lean/Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate/deep_balanced_cover_parity_cut_r25d_1.lean`
(namespace `Recon.Scratch.T1bR25d1`, imports `Mathlib`, `Recon.Basic` only; no checked
dependency is used; 490 lines; no forbidden gate tokens).

Compile: `cd lean && lake env lean Recon/Scratch/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate/deep_balanced_cover_parity_cut_r25d_1.lean`
Output (2026-12-11): exit 0, empty output (no errors, no warnings). Axioms of `t1b_of_sectionCount`, `kleinCover`, `twistBlind`:
`[propext, Classical.choice, Quot.sound]` (checked with a scratchpad copy).

## What compiles

| Declaration | Kind | Content |
|---|---|---|
| `BalancedCoverParityCut` | def Prop, statement only | T1b verbatim from `triage_r25_probe.lean` |
| `eIn n H U`, `coverSet n H k a` | defs | unfold definitionally to T1b's set-builders (used by `exact` in `t1b_of_parts`) |
| `KleinCover` + `kleinCover : KleinCover` | **complete proof** | Part K, arf C3.2(b),(c): for any `H`, involutive automorphism `τ`, `k < n`: `|coverSet| ≡ |τ-fixed pairs| + |pairs (A, τA)| [MOD 4]` |
| `TwistBlind` + `twistBlind : TwistBlind` | **complete proof** | Part B (lemma 1): `Q ⊆ E(M)`, `U.map τ = U` ⇒ `eIn n (twist Q) U = eIn n G U` |
| `SectionCount` | def Prop, **statement only** | Part S (lemmas 2+3), see below |
| `t1b_of_parts : KleinCover → TwistBlind → SectionCount → BalancedCoverParityCut` | complete proof | assembly |
| `t1b_of_sectionCount : SectionCount → BalancedCoverParityCut` | complete proof | the reduction actually left |

Reusable helpers (complete proofs, Mathlib only): `mprop` (non-uniformity of an orbit pair is
independent of the orbit members), `two_mul_eIn` (`2 * eIn n H U` = number of ordered adjacent
pairs inside `U`), `eIn_map` (`eIn` invariant under an involutive automorphism),
`card_free_involution` (free involution: orbit map is 2-to-1), `klein_mod_four` (abstract:
commuting involutions `s`, `t` on a finset, `s` free ⇒ `|X| ≡ |Fix t| + |Fix (s∘t)| [MOD 4]`;
replaces the group-action route of i5 `index_two_congr`, which is not needed).

## The one next obligation (exact Lean type, compiles as a Prop)

```lean
def SectionCount : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n),
  (∀ x, τ (τ x) = x) → (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) →
  let rep := fun x : Fin n => min x (τ x)
  let M := SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))
  let twist := fun Q : Finset (Sym2 (Fin n)) =>
    let D := (SimpleGraph.fromEdgeSet (Q : Set (Sym2 (Fin n)))).comap rep
    (G \ D) ⊔ (D \ G)
  let cut := fun S : Finset (Fin n) =>
    (M ⊓ SimpleGraph.fromRel (fun i j : Fin n => i ∈ S ∧ j ∉ S)).edgeSet.toFinite.toFinset
  (∀ i j, i < τ i → j < τ j → M.Reachable i j) →
  (∃ S₀ : Finset (Fin n), cut S₀ = (M ⊓ Gᶜ).edgeSet.toFinite.toFinset) →
  ∀ Q : Finset (Sym2 (Fin n)), (Q : Set (Sym2 (Fin n))) ⊆ M.edgeSet →
  (∃ S : Finset (Fin n), Q = cut S) ∨
  ∃ k a : ℕ, k < n ∧
    {p ∈ coverSet n G k a | p.2 = p.1.map τ.toEmbedding}.ncard = 2 ∧
    {p ∈ coverSet n (twist Q) k a | p.2 = p.1.map τ.toEmbedding}.ncard = 0
```

It is deck-free, has exactly T1b's hypotheses minus the cover-count hypothesis, and is weaker
than the seed's lemma 3: the count for `twist Q` is only needed to be 0 when `Q` is not a cut
(never "= 2 when it is"). Consumer: `t1b_of_sectionCount`, then `TriageR25.t1_of_parts`
(needs T1a `CoverPairEdgeDeck`, still statement only) and `TriageR25.t1_closes_case`.

## Suggested route for `SectionCount` (sketch, NOT compiled)

1. No `i` with `i < τ i`: `M` has no edge, so `Q = ∅ = cut ∅` (left disjunct).
2. Otherwise witness `U₀ := {x | τ x = x ∨ (x < τ x ∧ x ∉ S₀) ∨ (τ x < x ∧ τ x ∈ S₀)}`,
   `k := U₀.card`, `a := eIn n G U₀`. `k < n` because some orbit has two elements.
3. A set `U` with `U ∪ U.map τ = univ` and `U.card = k` is a full section (`U ∩ U.map τ` =
   fixed points); write it as the image of `U₀` under the partial swap `π_U`.
4. Termwise bound through `two_mul_eIn`: for `H ∈ {G, twist Q}` and `x, y ∈ U₀`,
   `H.Adj (π_U x) (π_U y) → G.Adj x y` (uniform orbit pairs and pairs meeting a fixed point are
   unchanged, by `mprop`-style case analysis; on `M`-pairs `G.Adj x y` already holds because
   `U₀` is all-positive, from `hbal`). So `eIn n H U ≤ a`, with equality iff every `M`-pair
   is `H`-positive for `U`.
5. `H = G`: all-positive sections are exactly `U₀` and `U₀.map τ` (propagate along
   `M.Reachable` from `hconn`), giving count 2. `H = twist Q`: an all-positive section `U`
   yields `Q = cut S` with `S` the representatives where `U` and `U₀` differ, so if `Q` is
   not a cut the count is 0.

Step 4 is the bookkeeping cost (arf C4.3(a)); steps 3 and 5 are short given `mprop`.
The arf notebook references (C3.2, C4.3) are sketches, not imports.
