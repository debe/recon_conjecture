# Red-team review r25d_1: `deep_balanced_cover_parity_cut_r25d_1.lean` and its formal handoff

Status: review of a **Scratch artifact**. Nothing here is checked. No concrete flaw was found.
This is a development handoff, not mathematical acceptance.

## Reproduction

- Draft: `lean/Recon/Scratch/<step>/deep_balanced_cover_parity_cut_r25d_1.lean`. I did not edit it;
  `cmp` against a copy taken before compiling shows no change.
- Compile: I compiled a copy with three `#print axioms` lines appended
  (a temporary copy, since removed). Exit 0, no errors and no warnings, about 10 s.
  - `t1b_of_sectionCount`, `kleinCover`, `twistBlind`: `[propext, Classical.choice, Quot.sound]`.
- Imports: `Mathlib` and `Recon.Basic` only. Nothing from `Recon.Basic` is actually used.
  - No `Checked` or `Scratch` import, so there is no circular dependency.
- Token scan: no `sorry`/`admit`/`axiom`/`native_decide`/`#`/double quote/`set_option`/`attribute`/`instance`.

## Fidelity of the target

- `BalancedCoverParityCut` in the draft matches `TriageR25.BalancedCoverParityCut` in
  `triage_r25_probe.lean` character for character (scripted comparison).
- It also matches the target I was assigned (same binders, same `let`s, same cover-count
  hypothesis quantified as `∀ k a, k < n → …`, same conclusion `∃ S, Q = cut S`).
- `eIn` and `coverSet` unfold definitionally to the target's set-builders. The `exact`/`:=`
  coercions in `t1b_of_parts` (`hT0'`, `hc`) are accepted by the elaborator, so no drift is hidden.

## What is actually proved (compiled)

1. `kleinCover`: the Klein group ⟨swap, τ⟩ acts on cover pairs. Swap is free because `k < n`
   (the `hfree` proof derives `p.2 = p.1 ⇒ p.1 = univ ⇒ k = n`). Consequently
   `|X| ≡ |Fix τ| + |Fix(swap∘τ)| (mod 4)`. The abstract lemma `klein_mod_four` counts orbits of
   sizes 2 and 4 correctly.
2. `twistBlind`: for `Q ⊆ E(M)` and a τ-invariant `U`, `twist Q` and `G` span equally many edges
   in `U`. The proof uses the involution ψ, which swaps `y ↦ τ y` exactly on `D`-adjacent pairs.
   `hDM` correctly uses both orientations of the symmetrised `fromRel`.
3. `t1b_of_parts`: `count_G = count_T` (hypothesis) and `Fix τ` equal (by twistBlind). The `(U, τU)`
   counts are 2 for G and 0 for the twist, so 2 ≡ 0 (mod 4), which is a contradiction.
   This is a genuine kernel-checked implication `SectionCount → T1b`. `SectionCount` is a
   hypothesis of the theorem, not an assumption smuggled in as `P → P`, because its
   conclusion differs from T1b's conclusion (it has no cover-count premise).

## Attack on `SectionCount` (the remaining statement-only Prop)

I tried to make it false and could not. My paper argument is below. It is a **sketch**, not checked.

- **Sections.** A pair `(U, τU)` with `U ∪ τU = univ` and `|U| = k := #orbits` is a section:
  `U` contains every fixed point and exactly one vertex of each 2-orbit.
- **Edge count of a section.** By `haut`, the following pairs contribute a constant:
  - fixed–fixed pairs;
  - fixed–orbit pairs (`G.Adj f i ↔ G.Adj f (τ i)`);
  - M-uniform orbit pairs (all four adjacencies are equal).

  On an M-edge `ij`, `G.Adj i j = G.Adj τi τj ≠ G.Adj i τj = G.Adj τi j`, so exactly one of the
  two section choices is positive. Hence `eIn U = c + #(M-edges positive in U)` and
  `a := c + |E(M)|` is the maximum.
- **Same constant for the twist.** `twist Q` has the same `c`. Its `D` only touches orbit pairs
  whose reps form a Q-edge ⊆ E(M). Fixed points are never reps of M, and same-orbit pairs have
  `rep x = rep y`, so `comap` gives no `D` edge on them.
- **G count.** By `hbal`, `U₀` (flip `S₀`) is all-positive for G. A flip set `T` keeps every
  M-edge positive iff no M-edge crosses `T`. By `hconn`, `T ∈ {∅, reps}`, so the count is exactly 2
  (the pairs `(U₀, τU₀)` and `(τU₀, U₀)`). These are distinct as soon as one 2-orbit exists.
- **Twist count.** An M-edge `ij` is positive for `twist Q` in `U_T` iff `(ij ∉ Q) xor (ij crosses T)`.
  So an all-positive section exists iff `Q = cut T`. If `Q` is not a cut, the count is 0.
- **Edge cases.**
  - τ = id, which includes n = 0 and n = 1: M has no edges, `Q = ∅ = cut ∅`, and the left disjunct holds.
    Step 1 of the handoff is correct here, and it is needed: in this case `k = n` and the right
    disjunct is unavailable.
  - One 2-orbit with M edgeless: `Q = ∅` again, and the left disjunct holds.
  - `k < n` holds whenever some 2-orbit exists.
- **Hand control (one example, not a search).** I checked the right-disjunct count by hand on one
  example. Take n = 4, τ = (0 2)(1 3), G = {01, 23}, so M = {01} and S₀ = ∅. The sections
  {0,1}, {0,3}, {2,1}, {2,3} have 1, 0, 0, 1 edges. With `a = 1` the count is 2, as predicted.
  Non-cut `Q` needs a cycle in M, so this example only exercises the G side.

The handoff's suggested route (steps 1–5) matches this argument. Step 4 (the termwise bound via
`two_mul_eIn` and a partial swap) and the section characterisation in step 3 are the real Lean
cost. No mathematical gap is visible.

## Caveats (not flaws)

- **Downstream chain.** T1b → T1 still needs T1a `CoverPairEdgeDeck`, which is statement only.
  T1a follows from Kelly-lemma inclusion–exclusion over proper unions `A ∪ B`, which is a sketch.
  `t1_closes_case` uses `L_found_matching_twist_normal_form`, which is checked on main.
  None of this is a ledger step yet: T1/T1b are Scratch Props, not frozen children.
- **Scope of T1.** T1 is restricted to the balanced (`hbal`), M-connected (`hconn`) case.
  `t1b_of_sectionCount` does not touch the unbalanced or disconnected cases of the pure core.

## Verdict

- has_flaw: no.
- compilation_reproduced: yes.
- Recommendation: **build**. Prove `SectionCount` along handoff steps 1–5, reusing `two_mul_eIn`
  and `mprop`. That closes T1b in Scratch. Turning it into a result still needs T1a and a reduction
  bundle through the gate.
