# Round 46 red-team review of `r46_descent.lean`

Reviewer: red team, independent. Status words follow CLAUDE.md §1. **Nothing here is checked.**
This review is a development handoff. It is not acceptance.

## Reproduction

- `cmp` shows the draft and the archived `r46_descent.lean.txt` are byte-identical.
- I recompiled with `cd lean && lake env lean Recon/Scratch/<D>/r46_descent.lean`. Exit 0, no
  error, no warning, no placeholder. All 19 `#print axioms` lines show only `propext`,
  `Classical.choice` and `Quot.sound`.
- I wrote a red-team probe at `lean/Recon/Scratch/<D>/r46_descent_redteam.lean`. It imports only
  `Mathlib`, compiles with exit 0 and uses only the standard axioms. It contains
  `trivial_terminal`, `descent_class_cheap` and `descent_vertex_cheap`, which are discussed below.

## 1. Fidelity: **sound**

- `example : S_D = ClassReconstructible LeafPred := rfl` compiles. The copy of the predicate is
  therefore pinned to the frozen statement by definitional equality, not by reading.
- I parsed the conjunction structure of the predicate by hand:

  `((((( Conn ∧ Connᶜ ∧ diam2 ∧ ¬P ∧ ¬TwoCard ∧ ¬HalfPure ∧ ¬NearReg ) ∧ ¬T+ ∧ ¬T ∧ ¬WalkLin ) ∧ ¬W3 ) ∧ ¬slice ) ∧ ¬kelly4 ) ∧ ¬corank ∧ ¬rigidApex ∧ ¬H1inv`

  The projections match this structure:
  - `h.1.1.1.1.1.2.2.2.1` is `¬P`;
  - `.2.2.2.2.1` is `¬TwoCard`;
  - `.2.2.2.2.2.1` is `¬HalfPure`;
  - `.2.2.2.2.2.2` is `¬NearReg`;
  - `h.1.1.1.1.2.2.2` is `¬WalkLin`.

  Each projection is also ascribed to a local reading (`PureAt`, `TwoCardAt`, `HalfPureAt`,
  `NearRegHom`, `CardIsoMoves`, `WalkLin`, `NonEig`), and those readings have different shapes.
  A wrong projection would not typecheck.
- `cfg0_not_pureAt`, `cfg0_not_twoCardAt` and `cfg0_not_halfPureAt` are stated against the local
  readings. `leaf_cfg0_similar`, `leaf_descent_class` and `leaf_descent_vertex` consume
  `leaf_not_nearRegHom`, `leaf_not_walkLin`, `leaf_not_pure` and `leaf_not_halfPure` respectively.
  Each of them uses the clause it claims to use.

## 2. Content

### `pairDescent` (both orientations) and `PairDescent`: **flaw (near-vacuous isomorphism conjunct)**

The Lean statement matches the handoff's English. The weakness is in the English itself.

The deleted set `D` is existentially quantified with no constraint. It has no size bound, it is
not required to lie on the descent chain, and the terminal isomorphism is not required to be a
restriction of the input isomorphism `e`. Take `D := univ \ {a, b, c}`. Then
`(D ∪ {a,b})ᶜ = {c}` and `(D ∪ {a,c})ᶜ = {b}`, so the isomorphism conjunct holds trivially for
**any** distinct `a, b, c`. This is `trivial_terminal` in the red-team probe, and it compiles.

What `pairDescent` really says is therefore only this: some `a ∈ {u, v}` has a vertex `b ∉ {u, v}`
with `G.Adj a b ↔ p`, and `b ∉ {x, y}` when the two pairs are disjoint (this is the `x, y ∈ D`
clause). The chain built in `descent_gen` is genuine, but the exported `∃ D` erases it. The same
weakness is present in the librarian's verbatim `PairDescent`.

### `leaf_descent_class`: **flaw (vacuous on the leaf, proved without the cited clause)**

`descent_class_cheap` proves the exact conclusion of `leaf_descent_class` from
`G.Connected ∧ Gᶜ.Connected ∧ 2 ≤ n` alone. It does not use `¬P` and does not use the descent:
- take `a := u`;
- take `b` a neighbour of `u` (because `G` is connected);
- take `c` a non-neighbour of `u` (because `Gᶜ` is connected);
- take `D := univ \ {u, b, c}`.

The theorem is true, but it adds no information. The handoff's description ("in every degree
class a terminal `(D, a, b, c)`") overstates its content.

### `leaf_descent_vertex`: **flaw (all of its content comes from `¬HalfPure`'s first-level witnesses)**

`descent_vertex_cheap` derives the exact conclusion from the bare level fact
`∃ j, (∃ y ~ u, deg y = j+1) ∧ (∃ y' ≠ u, y' ≁ u, deg y' = j)`. The proof uses `b := y'` and
`b := y` together with the trivial `D`. That level fact is read straight off `¬ HalfPureAt G u`.
The descent and the 2-card coincidences contribute nothing to the exported statement.

The handoff's reading "every vertex is an end of two terminal pairs" is accurate only in this
trivial sense. Nothing downstream should treat these theorems as structural information.

### `cfg0_iff_descent_empty`, `cfg0_of_overlap`, `disjoint_of_no_cfg0`, `cfg0_deg`, `cfg0_of_card_aut`, `cfg0_anchor`: **sound**

- `Cfg0` is a genuine configuration because its `D = ∅` is fixed, so the trivialisation above
  does not apply.
- `disjoint_of_no_cfg0` is stated correctly in the "no `Cfg0` anywhere" form.
- One caveat on the handoff's phrase "the leaf forces `D' ≠ ∅`". Because `D` is existential, a
  non-empty `D` can always be chosen (take `univ \ {a,b,c}` when `n ≥ 4`). The phrase is
  meaningful only as `NoCfg0OnLeaf`, which is how it is formalised, so there is no Lean defect.
- `cfg0_deg` follows correctly from the 2-card edge count.
- `cfg0_anchor` is non-vacuity at the cheapest possible level: two one-vertex cards. It is
  correct but uninformative. `cfg0_of_card_aut` is the better non-vacuity statement.

### `swapExt`, `lauri`, `LauriDichotomy`: **sound**

- I checked both branches against the code.
- Case "∃ β : G−v ≃ G−u with β u = v": this gives γ by restriction, and the "not interchange
  similar" half comes from `swapExt` plus `hns`.
- Otherwise: take `w := α⁻¹ v`. Then `w ≠ u` (this would be the first case), `w ≠ v`, and
  `G−{v,w} ≃ G−{v,u}`. No ψ in `Aut(G−v)` maps `u` to `w`, because ψ composed with α would then
  be a β of the first case.
- The statement is the standard pseudosimilarity dichotomy in this form. I did not check it
  against Lauri's paper (UNVERIFIED), but that is irrelevant because it is proved in Lean.

### `cfg0_trichotomy`, `cfg0_pointed_iff`, `leaf_cfg0_similar`: **sound**

- The `iterIso` transport is correct.
- `cfg0_pointed_iff` matches the S2 set of T+/T at `p = (a,c)`, `(u,v) = (a,b)` literally.
- `leaf_cfg0_similar` builds `CardIsoMoves a a` from ψ with `ψ b = c`, which is correct.

### "No leaf clause excludes `Cfg0`": **sound on the rows I checked, with one row misclassified**

I checked the clause text for each row. A clause would exclude `Cfg0` only if `Cfg0`, perhaps
with the other clauses, implied that clause's *positive* form.
- **slice, kelly4, corank:** the positive forms are universal statements over `K`, `D` or
  pairs `f, g`. One existential coincidence cannot give them. These rows are neutral.
- **T+, T, W3:** the positive forms need strict counts and the conditions (K)/(K3). One
  coincidence gives one element of a set and no count. These rows are neutral.
- **H1 involution:** the positive form needs an automorphism of `G`, and `Cfg0` gives at most an
  automorphism of `G − a`. This row is neutral.
- **Rigid apex: misclassified.** It should read "same direction" in the similar case, not
  "neutral". The leaf asserts that every apex `x` has a non-zero δ. A similar `Cfg0` (ψ in
  `Aut(G−a)` with ψ b = c) supplies such a δ at `x = a`:
  - define δ := 1_{ψ N(a)} − 1_{N(a)};
  - δ a = 0, δ ∈ {0, −1} on N(a), and δ ∈ {0, 1} off N(a);
  - the degree-class sums in `G − a` are 0, and δ is orthogonal to the walk vectors of `G − a`,
    because ψ preserves both;
  - δ c = 1, so δ ≠ 0.

  This is a paper check, not compiled. It supports the handoff's conclusion that `Cfg0` points
  the same way as the leaf; it does not contradict it.

I found no clause that excludes `Cfg0`. As the handoff says, independence is not established.

## 3. Universality claim: **partly refuted (wrong witness settings), conclusion survives**

- **Descent:** the claim holds. `restrict_sub` and `pair_step_gen` use only the fact that an
  isomorphism of induced substructures restricts, so they hold for any finite binary structure.
  For digraphs or tournaments, the bookkeeping in `descent_gen` for overlapping pairs uses
  `G.adj_comm`, so orientation has to be tracked. That is routine.
- **3-uniform hypergraphs:** the hypotheses `G.Adj x y ↔ p` and `Cfg0` cannot be stated for
  3-graphs at all. "It holds for 3-graphs" is not meaningful.
- **Lauri for tournaments/digraphs: refuted as a claim about this proof.** In `swapExt`, the case
  `(p, q) = (u, v)` closes with `G.adj_comm`. In a tournament with `u → v`, the swap reverses the
  arc, so an interchange δ of `T − {u,v}` never extends. The `hnot` step therefore fails, and
  the proof does not transfer. I found no counterexample to a tournament analogue and did not
  search for one. The point is only that the handoff's "only `cfg0_deg` uses graph structure" is
  false: `swapExt` uses symmetry and looplessness.
- **Conclusion "cannot by itself prove RC": confirmed, by a better separator.**
  - `swapExt`, `lauri` and the single-step restriction all hold for **infinite** simple graphs.
    `Finite` is used only for surjectivity, and that holds directly because every `y ∉ {u, v}`
    equals `f (δ⁻¹ y)`.
  - Reconstruction fails for infinite graphs (Fisher 1969).
  - Everything here is a fact about one graph `G`. Nothing mentions a hypomorphic `H`.

## 4. Hidden reduction or sharper obligation

- **No genuine reduction is hidden.** The only kernel-clean split available is
  `leaf ∧ NoCfg0` against `leaf ∧ ∃ Cfg0`. That is a tautological case split, and neither child
  is closer to closed.
- **The sharper consequence of NoCfg0 is not stated in the handoff.** It follows in one line from
  the compiled `cfg0_of_card_aut`: NoCfg0 means every automorphism of every card `G − a` maps
  N(a) into N(a), so onto by injectivity. Every card automorphism therefore extends to an
  automorphism of `G` fixing `a`, so `Aut(G − a) = Aut(G)_a` for all `a`. Inside the leaf, every
  impure coincidence then has disjoint pairs (`disjoint_of_no_cfg0`).
- **Formal fix for the descent.** Before any consumer uses the descent, re-export `pairDescent`
  with its chain information. Either require the terminal isomorphism to be the restriction of
  the input `e` (`∀ t, (e' t).1 = (e ⟨t.1, _⟩).1`), or require `D` to be the explicit chain
  `{x, y, e⁻¹x, e⁻¹y, …}`. Otherwise the `D` conjunct is satisfied by `univ \ {a,b,c}`, and
  every downstream "terminal" statement will be vacuous in the way `leaf_descent_class` is.
- **Next obligation.** State NoCfg0 as `∀ a, ∀ ψ ∈ Aut(G−a), ∀ b, G.Adj a b → G.Adj a (ψ b)`
  together with the extension corollary. Then ask whether `¬HalfPure` together with "all card
  automorphisms extend" and disjoint coincidences contradicts `¬TwoCard` or the T+ count. That is
  an exact formal question; it is not yet a lemma.
