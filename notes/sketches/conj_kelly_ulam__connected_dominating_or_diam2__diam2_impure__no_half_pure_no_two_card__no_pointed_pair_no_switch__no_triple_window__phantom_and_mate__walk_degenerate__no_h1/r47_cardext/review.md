# Round 47 red-team review of `r47_cardext.lean`

Reviewer: red team, independent. Status words follow CLAUDE.md §1. **Nothing here is checked.**
This review is a development handoff. It is not acceptance.

## Reproduction

- `cmp` shows the draft and the archived `r47_cardext.lean.txt` are byte-identical.
- I recompiled with `cd lean && lake env lean Recon/Scratch/<D>/r47_cardext.lean`. Exit 0, no
  error, no warning. The 21 `#print axioms` lines match `compile.out` exactly (I ran `diff`). A
  grep finds no `sorry`, `admit`, `axiom` or `native_decide` outside the `#print` lines.
- I wrote a red-team probe at `lean/Recon/Scratch/<D>/r47_cardext_redteam.lean` (archived here
  as `r47_cardext_redteam.lean.txt`). It is lines 1-931 of the draft, copied verbatim, plus
  about 130 new lines. Exit 0, no warning. All 7 new `#print axioms` lines list only the standard
  axioms; `swap_kappa` uses only `propext, Quot.sound`. The new declarations are `S1T`, `KT`,
  `leaf_not_T`, `two_level_KT`, `leaf_two_level_T`, `swap_kappa`, `kappa_cases`,
  `mem_S2set_self`, `two_level_tplus_unexplained`, `two_level_T_unexplained` and
  `noCfg1_disjoint_link`.

## 1. Fidelity: **sound**

- **`rfl` pin.** `example : S_D = ClassReconstructible LeafPred := rfl` compiles. The copied
  predicate is therefore definitionally the frozen statement.
- **Projection map.** I re-derived the structure:
  `((((( A ) ∧ ¬T+ ∧ ¬T ∧ ¬WalkLin ) ∧ ¬W3 ) ∧ ¬slice ) ∧ ¬kelly4 ) ∧ …`, where `A` is
  `Conn ∧ Connᶜ ∧ diam2 ∧ ¬P ∧ ¬TwoCard ∧ ¬HalfPure ∧ ¬NearReg`.
  - `h.1.1.1.1.2.1` is `¬T+`, and `h.1.1.1.2` is `¬W3`. Both are correct.
  - The r46 pins for `¬P`, `¬TwoCard`, `¬HalfPure`, `¬NearReg` and `¬WalkLin` are byte-identical
    to the copies reviewed in round 46.
- **Per-theorem usage.** I checked which pin each theorem uses:
  - `leaf_noCfg0_twoCard` uses `leaf_not_twoCard`;
  - `leaf_noCfg0_levels` uses `leaf_not_halfPure`;
  - `leaf_nearReg_ext` uses `leaf_not_nearRegHom`;
  - `leaf_walkLin_ext` uses `leaf_not_walkLin`;
  - `leaf_two_level_counts` uses `leaf_not_tplus` and `leaf_not_w3`.
- **Defeq check.** `leaf_not_tplus` is rebuilt by an anonymous constructor against `OutWin`,
  `S1set`, `S2set` and `K2`, and `leaf_not_w3` is a bare projection typed against `T1set`,
  `T2set` and `K3`. A reading that disagreed with the leaf text would not typecheck, so these
  pins are by definitional equality.
- **Extra pin from me.** `leaf_not_T := h.1.1.1.1.2.2.1` typechecks against my `S1T`, `KT` and
  the author's `S2set`. So the T pointed class is literally `S2set`.
- **Local definitions.** `Cfg1`, `NoCfg1`, `CardAutPres`, `NoPseudoCross` and `TwoCardExt` are
  not tied to any frozen text. Their Lean matches the handoff's English; I checked each one.
  `Cfg1 G v a b c` is `Cfg0` of `G − v`, written with `G.induce {v,a,b}ᶜ`.

## 2. Content and non-vacuity

### `noCfg0_iff`: **sound** (honest, but nearly definitional)

- The theorem is true as stated.
- `NoPseudoCross` says "every `Cfg0` has a card automorphism with `b ↦ c`". Under `CardAutPres`
  any such ψ moves `N(a)`, so under `CardAutPres` the condition `NoPseudoCross` is *equivalent*
  to `NoCfg0`.
- So the split is "no similar `Cfg0`" ∧ "no pseudo-similar `Cfg0`". This is correct, and it is
  the content of `cfg0_of_card_aut` plus its converse.
- The handoff's correction (`CardAutPres` is strictly the similar half) is right.
- Whether `CardAutPres ∧ ¬NoCfg0` has a witness stays UNVERIFIED, as the handoff says.

### `cardIso_ext_or_moves`, `ext1`, `extPoint`: **sound**

- The conclusions are genuine: φ is an automorphism of `G` that restricts to α. There is no free
  existential.
- `Fintype` is used only for `deg u = deg u'`, via the checked `card_add_deg`, and for
  injective ⇒ onto.

### `cardIsoMoves_iff_pseudo`: **sound**

- Forward direction: it uses `CardAutPres` on `α ∘ (φ|)⁻¹`.
- Backward direction: it needs no hypothesis.
- It is not cheap. Without `CardAutPres`, the forward direction fails whenever some card
  automorphism moves `N(u)`.

### `twoCardAt_iff_ext`, `stab_pair`, `stab_transfer`, `twoCardAut_extends`: **sound**

- I checked the double-coset collapse step by step. `h` preserves `N(v)`, so by `stab_pair` it
  preserves `N(u)`, so `g = (g h) h⁻¹` preserves `N(u)`. The converse takes `h = refl`.
- The `into_iff` finiteness step is used correctly.

### `leaf_noCfg0_twoCard`: **sound, non-trivial**

- The first disjunct is constrained by `T ≠ {u,v}ᶜ`.
- In the second disjunct, one `g` moves both `N(u)` and `N(v)`. This is real content: it is
  `stab_pair` plus `into_iff`.
- No r46-style free existential appears.

### `leaf_two_level`: **sound, uses every cited hypothesis**

- I see no cheap route. Neither `NoCfg0` nor `NoCfg1` alone forces a repeated 2-card. The
  uniqueness half of `¬TwoCard` is what is being negated.

### `leaf_two_level_counts`: **sound, but under-reported** (see 3)

- Its real content is sharper than the counts suggest. `(u,v) ∈ S2set G u v` always holds,
  via `Iso.refl` (my `mem_S2set_self`). So the T+ half says that every out-of-window pair has
  an *unexplained* coincidence, `(S1set G u v).Nonempty`. This is
  `two_level_tplus_unexplained`, compiled.
- The W3 half similarly says `T1set G u v w ≠ ∅` for **every** triple of distinct vertices.
- These are not cheap. They need `¬T+`/`¬W3` together with the two-level discharge of (iii)/(K).

### `leaf_nearReg_ext`, `leaf_walkLin_ext`, `leaf_noCfg0_levels`: **sound**

- They are honest clause readings. `NoCfg0` enters `leaf_noCfg0_levels` only through
  `disjoint_of_no_cfg0`.
- I re-derived the degree arithmetic (`deg y' = j` resp. `j+1`) from `bit_law`.

### Blocker definitions `LeafNoCfg0Empty`, `LeafTwoLevelEmpty`: **sound (honest, non-trivial)**

- Both are open Props, not theorems, and the handoff labels them that way.
- **No cheap proof that I can see.** `NoCfg1` is trivial only at `n = 4`: there `Cfg1` holds
  whenever some vertex has both a neighbour and a non-neighbour, because the two remaining cards
  are single vertices. So `NoCfg1` forces `K₄` or its complement, which the leaf excludes.
  From `n = 5` on, `Cfg1` also needs the remaining 2-vertex graphs to match.
- **No cheap disproof.** No leaf member is known.
- **Caveat on scope.** `LeafNoCfg0Empty` is not a reduction of `S_D`. The `leaf ∧ ∃ Cfg0`
  branch would still remain. The handoff does not claim otherwise.

## 3. The stall reading: **flaw in one row (¬T misclassified); otherwise sound**

**¬T, misdescribed.** The handoff lists `¬T` with near-regular and walk-linear as "only say
certain card isomorphisms are induced by `Aut G`". That is wrong.

- The Lean text of `¬T` is `¬ ∃ u v, u ≠ v ∧ (∃ κ : G−u ≃ G−v, κ v = u) ∧ |S1T| < |S2set| ∧ KT`.
  `KT` says every automorphism of `G − {u,v}` preserves degrees.
- Under `NoCfg0 ∧ NoCfg1`, `two_level_aut_extends` discharges `KT` exactly as it discharges `K2`.
  So `¬T` gives a **third count** the thinker did not state: `leaf_two_level_T`, compiled,
  `|S2set| ≤ |S1T|` at every symmetric pointed pair. Hence `S1T ≠ ∅` there
  (`two_level_T_unexplained`).
- Under `CardAutPres` alone, the hypothesis `κ` is exactly "an automorphism swaps `u, v`" or
  "`u, v` are pseudo-similar with a pointed card isomorphism". This is `kappa_cases`, compiled.
  `swap_kappa` supplies `κ` from any swap.
- In both cases `deg u = deg v`. The T count therefore covers the equal-degree pairs that
  `OutWin`/T+ excludes. T+, T and W3 together impose an "unexplained coincidence" at every
  out-of-window pair, every symmetric pair and every triple.

This adds constraints. It does not close anything: I found no contradiction from the three
counts.

**Link from a disjoint impure coincidence to `Cfg0`/`Cfg1`.** Take
`e : G−{x,y} ≃ G−{u,v}` with `x ~ y`, `u ≁ v` and disjoint pairs. Restricting `e` shows two
things.

- **Cards.** Deleting `u` gives `(G−u)−{x,y} ≅ (G−u)−{v, e u}`. This coincidence is impure only
  when `v ≁ e u`, and it overlaps only when `e u ∈ {x,y}`. So `NoCfg1` constrains only that
  degenerate sub-case. `noCfg1_disjoint_link`, compiled: `NoCfg1 ∧ e u = x ⟹ x ~ v`. There are
  three symmetric variants.
- **2-cards.** Deleting both `u` and `v` gives `(G−{u,v})−{x,y} ≅ (G−{u,v})−{e u, e v}` with
  `e u ≁ e v`. This is the r46 `pair_step`, and it is *always* impure. The forced descent
  therefore lands on 2-cards, as a `Cfg0` of `G − {u,v}` ("Cfg2"), not on cards. `NoCfg1` is
  the wrong level for it.

So the handoff's "one descent step lands two levels down" is right. The obligation
`LeafTwoLevelEmpty`, however, is set at the misaligned level. A descent-aligned target would
assume no `Cfg0` in the 2-cards `G − {u,v}` along the chain.

One warning: "no `Cfg0` in any `G − D`" with `D` unconstrained is trivially false whenever some
vertex has both a neighbour and a non-neighbour (r46 `trivial_terminal`). Any such hierarchy has
to keep `D` equal to the chain.

I found no missed link that forces `Cfg0`/`Cfg1` in general. The thinker's stall conclusion
stands, apart from the ¬T row.

## Universality

The handoff is right that `extPoint` … `twoCardAut_extends` are stated for an arbitrary `V`
without `Fintype`, so they hold for infinite graphs (Fisher 1969). The same holds for my
`swap_kappa`. None of this can prove reconstruction alone.

## Summary

| Item | Verdict |
|---|---|
| 1 Fidelity (pin, all projections) | sound |
| 2 `noCfg0_iff`, `cardIso_ext_or_moves`, `cardIsoMoves_iff_pseudo`, `twoCardAt_iff_ext`, `leaf_two_level` | sound, non-vacuous given their hypotheses; no r46-style free existential |
| 2 `leaf_two_level_counts` | sound; under-reported (it means non-empty `S1set` / `T1set`) |
| 2 blocker definitions | sound, honest open Props; `LeafTwoLevelEmpty` trivial at `n ≤ 4`, `LeafNoCfg0Empty` at `n = 3` (both 1-vertex 2-cards), otherwise not cheap |
| 3 ¬T row of the stall table | **flaw**: ¬T gives a count (`leaf_two_level_T`), not an extension statement |
| 3 disjoint-pair link | no general link; partial `noCfg1_disjoint_link`; the descent lands on 2-cards, so `NoCfg1` is misaligned |
