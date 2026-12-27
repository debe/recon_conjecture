# Round 70 red-team review, line MOVED

Reviewer: red team (independent). 2026-12-27. Scope: `r70/moved/handoff.md` and the
`ROUND 70 ADDITIONS` part of `lean/Recon/Scratch/<R>/r70_moved.lean` (sha256 `887e6571…`, the
same as the archive). **Nothing here is checked.** These are compiler artifacts and paper remarks.
The search results are evidence only.

## Verdict

**I found no concrete flaw.** No inference fails, no Lean statement says something other than
its prose, and no hypothesis is vacuous or circular. I found three wording overstatements and
one calibration fact that the handoff missed (see §5).

Reproduction: I compiled a copy of the draft with extra `#print axioms` lines and then deleted
it. `lake env lean` gave exit 0. `moved_residual`, `widow_ties`, `iso_or_pairInv_of_targets`,
`reattach_pair_cards` and `movedPin_reconstructible` each depend only on
`[propext, Classical.choice, Quot.sound]`. The draft has no `sorry`, `admit` or `axiom`.

## 1. moved_square / moved_residual / moved_residual_all: PASS

- `moved_square_free` is correct. With `f' := τ f τ`, a card map at `τu` always exists, so that
  relation carries no information.
- `Intertwined` (pinned, commuting with `τ` off `P`) is the right relation. Because `f` fixes
  `u` and `τu`, it is equivalent to `f = τ f τ` everywhere: one `τ`-equivariant card map. By
  `moved_intertwine_iso` it is sufficient for `G ≅ K`. It is not necessary (an isomorphism need
  not fix `u`), so the trichotomy is a one-way residual, as stated. It is not an iff.
- The branches match the Lean:
  - (U) holds only when no card map at `u` is pinned, and it then carries a `WidowTwin` `v ≠ τu`.
  - (PO) carries `δ` with `IsoOff2`, odd order and `τδτ = δ⁻¹` off `P`, plus a witness that
    `δ⁻¹` moves `N(τu)`.
  - (PE) excludes `ζ = τ` off `P` by `eq_of_trivial_off`.
  - In `moved_residual` every alternative uses only `G`, `τ` and existential permutations.
- **The trichotomy is non-degenerate (witnesses).** A member of `MovedPinClass` makes (U), (PO)
  and (PE) all false, because (U) ⇒ ¬WidowNamed, (PO) ⇒ ¬NoOddTwist and (PE) ⇒ ¬NoPairInv.
  `redteam_movedpin.py` (claim `G ∉ MovedPinClass`) fails at n = 4 on `C@` (K₂ ∪ 2K₁,
  τ = (01)(23), u = 0).
  - Ambient witness (connected, complement connected, both diameters ≤ 2): `GUmQRK`, with edges
    02 03 04 05 13 16 17 24 27 34 35 46 57 67, τ = (16)(25)(34), u = 1.
  - Each of ¬WidowNamed, ¬NoOddTwist and ¬NoPairInv also occurs on H1 graphs, so no branch is
    empty.
- `moved_residual_all` is `∀ u` applied to `moved_named_iso`. "One K" adds nothing, because the
  conclusion does not mention `K`. It is just `MovedPinClass` reconstructibility in
  contrapositive form.

## 2. widow_ties / widow_twin / widow_pin: PASS, new compiled content, limited in kind

- There is no hidden cost bound. The hypotheses are `hn`, `H1`, an identical alignment `g` and
  `τu ≠ u`, and `K` is otherwise arbitrary. Identical alignment is WLOG (`H.comap σ`), as
  `movedPin_reconstructible` does.
- The H1 content enters only through the checked `sym_part`/`pm_rows`, which give
  `(A_K^k)(τu,u) = (A_G^k)(τu,u)` and equal row sums. Combined with the Hagos `closed_tie`, the
  first-hit decomposition then gives the tie. This is new as a compiled fact, but it is shallow:
  a corollary of checked results.
- Strength relative to the leaf (derived on paper, not compiled):
  1. A card twin is a walk twin. Closed walks: `c_b = det(I−tB)/det(I−tA)`. Walks: by the
     Schur complement, `N_b² = c_b·(W_H − W_{H−b})` with `N_b(0) = 1`. So `(G−u)−b ≅ (G−u)−τu`
     implies `WidowTwin G τ u b`.
  2. Hence **WidowNamed ⇒ the leaf's p2**. `widow_pin` therefore pins under a hypothesis
     stronger than p2, but without p1. It does not give "p2 ⇒ pinned".

## 3. moved_intertwine_iso, po_normal_form, reattach_pair_cards: PASS

- `moved_intertwine_iso` is Lemma E. `hN` comes from `τ ∈ Aut K` plus commutation, and `hN'`
  from the pin.
- `po_normal_form`: `N_{K'}(u) = (δ²)⁻¹N(u)`. At `τu` it uses `types_tie`. Off `P` it uses
  `hatt'` at `δ z` with `e(δz) = Φz`. Correct.
- `reattach_pair_cards` holds for any `w` and any `ρ` with `IsoOff2 G G u w ρ`, with no H1.
  The card at `u` is literal. The card at `w` goes through `ρ⁻¹`, and
  `G'.Adj u (ρ⁻¹b) ↔ G.Adj u b`. The "tightness" reading is correct: the hypomorphy hypothesis
  of the targets constrains `ρ` only at cards off the pair.

## 4. OddTwistTarget / MirrorTarget: PASS (G-only, instances of RC, neither trivial nor easily false)

- Both are G-only. Their binders are `n, hn, G, τ, H1, u, hu, ρ/(v, τ')` plus side conditions
  and `Hypomorphic G (reattach …)`. `*_of_rc` compiles with the right binder count, so neither
  can be refuted below a counterexample to RC (none exists for n ≤ 13).
- `ρ = 1` is allowed. Then `reattach G u (G.Adj u ·) = G` (checked by hand through `fromRel`),
  and that instance is trivial. Nontrivial instances exist.
- I also checked for an easy proof: a re-attachment isomorphic to `G` unconditionally.
  `targets.py` sampled `τ`-symmetric H1 graphs with n = 7..11.
  - Odd-order `ρ` (all side conditions met): `G' ≇ G` in 3096 of 4256 instances.
  - Mirror `(v, τ')` (WidowTwin, involution, automorphism of `G−{u,v}`): `G' ≇ G` in 4270 of
    9356 instances.
  - In every non-isomorphic instance the WL-hash decks already differ, so `G'` is not
    hypomorphic. The hypomorphy hypothesis does all the work. There is no shortcut and no small
    counterexample.
- Scope note (not a flaw): the targets range over **all** H1 graphs and drop every leaf
  conjunct. Their strength is RC-on-H1-graphs restricted to two re-attachment shapes. Nothing in
  the leaf is available to them, which matches §5 of the handoff.

## 5. Polarity claim: CONFIRMED from the leaf text (desk.py status)

- The leaf has the conjunct
  `¬(∃τ, H1 ∧ ∃u hu, rigidAt(orb u) ∧ p2 ∧ ∀κ:X≃gX, Odd(orderOf κ) → (∀x y, τ(κx)=y → κy=τx) → ∀x, deg(κx)%2 = deg x%2)`.
  - The leaf's inversion clause, `κτκ = τ` on `U`, is the Lean `τδτ = δ⁻¹`.
  - Derived: if `κ` preserves `B = N(τu)∩X`, then `κ(τB) = τκ⁻¹B = τB`. So `κ` preserves
    `N(u)∩X`, and `deg_G = deg_X + 1_{N(u)} + 1_{N(τu)}` is preserved exactly.
  - Hence a parity-breaking `κ` moves `N(τu)`, and so does `κ⁻¹`. Extending `κ` by the identity
    on `P` gives a witness of `¬NoOddTwist`.
- `pin_x` asserts `κ⁻¹N(τu) = N(τu) Δ J` with `J ≠ ∅`, which is also `¬NoOddTwist`.
- Wording: the leaf asserts the δ-part of (PO) only, not the `τ`-commuting, type-preserving `e`.
  "The leaf already asserts the (PO) phenomenon" is slightly too strong.

**Calibration fact the handoff missed (derived, plus evidence).**
- At a `MovedPinClass` member `u`, p2 and p3 hold automatically: WidowNamed ⇒ p2 (§2), and
  NoOddTwist ⇒ p3 (the parity argument above).
- So on the leaf, the `__p` conjunct forces **¬rigidAt(orb u) at every member u**:
  `MovedPinClass ∩ leaf ⊆ {members only at quotient-non-rigid u}`.
- `calib2.py` took 3000 random `τ`-symmetric graphs per n for n = 8..12 and kept those in the
  ambient class with a member `u`. That left 260 graphs, and **all 260 are excluded from the
  leaf by `__p` alone**. Evidence only.
- So `movedPin_reconstructible` covers nothing of the leaf beyond the p1-free case. It should
  not be proposed as leaf progress unless it is restricted to ¬p1 at `u`.

## Minor wording

1. §0 says `e` "extends iff δ preserves N(u′)". Only the "if" direction is compiled
   (`moved_extend`). "Only if" is a one-line consequence of `hatt` and is not compiled.
2. Same point as §5: "asserts (PO)" should say "asserts ¬NoOddTwist".

## Files

- `redteam_movedpin.py` (this directory), `claim(G) := G ∉ MovedPinClass`.
  - Fidelity: H1 ⇔ `rank_Q{A^k1, 1_{deg=j}} = #τ-orbits`. This is exact, because these vectors
    are `τ`-invariant and integer `f` can be scaled.
  - `WidowTwin` is checked for k ≤ 2n. That is exact by Cayley–Hamilton, since agreement for
    k < n already suffices.
  - `IsoOff2` maps are automorphisms of `G − P` extended by the identity.
- Driver and calibration scripts were scratch only (`drive.py`, `calib.py`, `calib2.py`,
  `targets.py`). They were not kept in the repository.
