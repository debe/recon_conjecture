# Round 51 red-team review: `r51_pin` (R = `…__h1_cyclic__no_rigid_connected__r`, X = `R__x`)

Reviewer: Opus red team. **Nothing here is checked and nothing was submitted.** This is a
development handoff, not acceptance. I made no desk, gate, git or borg write, and I did not
edit any author file or trusted path.

Files I added in this directory:
- `review_probe.lean.txt` is a copy of the generated draft, renamed to namespace `Recon.Scratch.R51Rev`
  with the `#print` lines dropped, plus probes in `Recon.Scratch.R51RevProbe`. The source is
  `lean/Recon/Scratch/r51rev/probe.lean` (gitignored), sha256 `b4fd2aef…fcff`.
- `review_rshape.lean.txt` is a standalone mock of the R-file. It imports only `Mathlib`,
  `Recon.Basic` and the trusted `S_X`, and does not import the draft. The source is
  `lean/Recon/Scratch/r51rev/rshape.lean`, sha256 `f558adb7…e90`.
- `review_probe.log` holds the compiler output of both.
- `review_witness.py` evaluates the class texts on two explicit graphs, using plain brute force
  over all permutations.

## 1. Compilation: sound

- `lean/Recon/Scratch/r51/r51_pin.lean` has sha256 `53c1c92c…ee5a`. It is byte-identical to
  `r51_pin.lean.txt`.
- I re-ran `gen.py.txt` on `body.lean.txt`, redirected to memory. Its output equals the file
  on disk.
- I recompiled the file myself with `borg schedule run --label r51rev -- lake env lean
  Recon/Scratch/r51/r51_pin.lean`. It exits 0 with no errors and no warnings. All 17
  `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`. The file has 0
  `sorry`.
- `git diff origin/main` (`b0bd405`) on `Checked/`, `Statements/` and `Basic.lean` is empty.
- On `origin/main`, `found_pinned_{parity_reconstruction, normal_form, degree_parity_cut}`,
  `found_pair_deletion_descent` and `…__p` are `checked`. `…__r__x` is `frozen` and has no
  reduction yet.
- The draft defines no local `card`, `Reconstructible`, `ClassReconstructible` or instance.
  It does not import `S_R` or any leaf proof. The only statement module it imports is `S_X`,
  for the consumers. It is not circular.

## 2. The five named claims: all sound, and the statements say what the handoff says

| Claim | Verdict | What I checked |
|---|---|---|
| `pinned_no_obstruction_cut` | **sound** | Its text is the trusted `S_found_pinned_degree_parity_cut` verbatim except the p3 hypothesis, which is replaced by p3x (whitespace-normalised comparison of the generator template against the trusted file). The proof takes `(S, κ, J)` from the checked normal form, shows that `J` is `t`-invariant and lies inside `L`, applies `dx` to get `J = ∅`, and then applies the checked `fullCut`. This uses p3x on exactly the `J` of the normal form, so nothing is assumed beyond the hypothesis. |
| `pinX_reconstructible` | **sound** | It goes through `pinned_no_obstruction_reconstruction`, whose text is the trusted `S_found_pinned_parity_reconstruction` verbatim except p3, and through the checked `real_of_integral` of `…__p`. |
| `pinW_of_pin` | **sound** | p3 ⇒ p3w comes from the checked `degreeSplit`: the orbit count is 0 or the odd order. |
| `pinX_of_pinW` | **sound** | p3w ⇒ p3x is an F2 telescoping argument along one period of κ⁻¹ (`orbit_even`, `agree_invariant`). |
| `x_of_rest_pinX` | **sound** | It is stated against `Recon.Statements.S_…__r__x` from the trusted module. Its body is `split_pinX`. |

**Fidelity of `PinX` to `…__p`.** I checked this programmatically.
- The generator's `cls(p3("τ"))`, which is the text of `Pin`, is a byte-identical substring
  of the trusted `S_…__p`.
- `PinX` is `cls(p3x("τ"))`, so the H1, `let` block, p1 and p2 text is literally shared. Only
  the p3 conjunct differs.
- `Pin ⊆ PinX` compiles (my probe `pin_sub`).
- The kernel confirms that the inlined p3x text in `PinX` is definitionally the
  `NoObstruction` used by the theorems, because `pinX_reconstructible` passes the conjunct
  straight through.

**The X class text is verbatim.** The generator pulls `XBODY` from the trusted file with an
anchored regex, and it occurs twice in the generated file. My probe
`x_of_c2 : C2 → S_X := x_of_rest_pinX` compiles, so the inlined hypothesis is
definitionally the `S_X` class body ∧ ¬PinX. The probe `x_excludes_pin` compiles, which
confirms that `¬Pin` is a literal conjunct of X (at `h.1.2.2.2`).

## 3. Vacuity and strength: PinX is strictly bigger than Pin and PinW; X ∩ PinX is unknown

**p3x is not secretly p3.** `review_witness.py` checks this on G9. G9 has 9 vertices:
- X₀ = the net, a triangle 0,1,2 with pendants 0–3, 1–4, 2–5;
- an apex 8 joined to 0..5;
- u = 6 ~ {1, 4, 5} and τu = 7 ~ {0, 3, 5};
- τ = (0 1)(3 4)(6 7).

The check finds:
- At (τ, 6), H1 (integral, in its rational-span form), p1 and p2 hold, and p3 fails, because
  κ = (0 1 2)(3 4 5) moves L = {0, 1, 3, 4}.
- p3x holds. With A = N(7) ∩ X = {0, 3, 5}, κ gives J = A Δ κA = {0, 1, 4, 5}, and
  5 ∉ L. κ⁻¹ gives J = {0, 2, 3, 4}, and 2 ∉ L. These are the only nontrivial odd-order
  automorphisms inverted by T.
- τ is the only involution of G that satisfies H1, and every other moved vertex fails p1.

So **G9 ∈ PinX ∖ Pin**. Its orbit count on {0, 1, 2} is 2, so **G9 ∉ PinW** either.

Structural reason (no search is needed to see it): on a ⟨κ, T⟩-orbit of size 3, where T
swaps two points and fixes the third, a split attachment yields an obstruction for exactly
one of κ and κ⁻¹, according to whether the T-fixed point is in A. Two such orbits with
opposite orientation block both κ and κ⁻¹ while κ still moves L. The apex and the pendant
structure only make the quotient rigid and kill the other pins.

Faithfulness of the Python check:
- every conjunct is quantified exactly as in the Lean text, over all permutations τ and all
  moved u;
- the inverted-by-T condition is `κ(τ(κ x)) = τ x`;
- J is read off the Lean `hAttach` (J x ↔ A x xor A(κ⁻¹x)), which determines J uniquely
  given κ;
- integral H1 is evaluated as "Sym ⊆ span_Q(walk vectors ∪ degree-class indicators)". This
  is equivalent, because the kernel condition is linear with an integer basis.

**p3x is not implied by p1 ∧ p2 ∧ H1.** Take the same X₀ and apex with A = {0}, N(u) ∩ X =
{1}. At (τ, 6), H1, p1 and p2 hold and p3x fails (κ, J = {0, 1}). So `NoObstruction` is a
genuine restriction, not vacuous, and not free.

**X ∩ PinX: no short exclusion and no member.**
- G9 is not in X: G and its complement both have diameter 3, and X demands ≤ 2.
- I found no argument that the other conjuncts of X exclude PinX. ¬Pin is beaten by G9, and
  h1_cyclic holds on G9 (the matching graph is the triangle 0–3–6). ¬RigidHub plausibly
  holds on G9 too: the only rigid moved orbits are {6, 7}, and no second rigid orbit links
  the matching neighbours {0, 1} and {3, 4}. The no_rigid_connected conjuncts concern
  whole-graph quotient automorphisms, not the pair deletion.
- No member of X is known at all.
- So whether the first child removes anything from X is **unknown**. It is not known to be
  empty.

## 4. `StarNormalPinnedObs`: a disguised (relativised) class statement; the blocker is stated honestly but is not smaller

- `starNormalPinned_iff_obs` is a two-line `by_cases` on `NoObstruction` that uses the
  compiled `starNormalPinnedX`. This is the generic pattern: for any closed sub-case P,
  Stmt ↔ Stmt|¬P. It carries no information beyond A. It is the same phenomenon as round
  50's `cutAll_iff`.
- `StarNormalPinned` keeps the round-50 shape: all cards aligned, a twist K, and a
  cut-valued conclusion. The round-50 review showed that such statements are equivalent to
  class reconstructibility. So `StarNormalPinnedObs` is the reconstructibility of the
  obstructed pinned sub-class in disguise. The handoff says this itself, and correctly.
- Calling it the "exact blocker" is accurate only for the StarNormal route, and only at
  triples with p1 ∧ p2 (via `pinned_of_p2`).
  - It is not the blocker for X.
  - X ∧ ¬PinX also contains every graph of X with no (τ, u) satisfying p1 ∧ p2, and
    `StarNormalPinnedObs` says nothing about those.
  - The consumer chain `StarNormalPinned → ClassReconstructible (real H1 ∧ p1 ∧ p2)` is not
    compiled. It needs the star-support normalisation relativised to p2.
- The next obligation (use a second card, at y ∈ J) has no Lean statement yet. The handoff
  says so.

## 5. Recommendation: yes, submit the reduction (sound and cheap; its gain on X is unknown)

It is always sound, and child 1 closes at once from compiled code. Use **PinX**, not PinW:
PinX is strictly bigger, by G9. Children:

- `X__pin_x` (child 1). `statement_lean`:
  `Recon.ClassReconstructible (fun n G => <cls(p3x("τ"))>)`.
  - It is 1514 characters, the exact text of `PinX`'s body.
  - It is closed by `pinX_reconstructible` (probe `c1_closed : C1 := pinX_reconstructible`
    compiles).
  - Inlining `ClassReconstructible PinX` is acceptable: the gate forbids only a restatement of
    the parent and a reference to `S_<parent>`, and this is neither.
- `X__rest` (child 2). `statement_lean`:
  `Recon.ClassReconstructible (fun n G => (<XBODY>) ∧ ¬ <cls(p3x("τ"))>)`.
  - It is 16778 characters, under the 32000 limit (`desk.MAX_STATEMENT_CHARS`).
  - It is not textually the parent.

The exact texts are the bodies of `def C1` and `def C2` in `review_rshape.lean.txt`, after
`def C1 : Prop :=` and `def C2 : Prop :=`.

**Reduction theorem.** `review_rshape.lean.txt` proves `C1 → C2 → S_X` and compiles with
standard axioms. It imports only Mathlib, `Recon.Basic` and `S_X`, and does not import the
draft. The body is:

```lean
  intro h1 h2 n hn G hG
  by_cases hw : <cls(p3x("τ"))>
  · exact h1 n hn G hw
  · exact h2 n hn G ⟨hG, hw⟩
```

In the real R-file, `C1`/`C2` become `Recon.Statements.S_X__pin_x` / `S_X__rest` from the
desk-generated modules. Those are elaborated in `namespace Recon.Statements` with
`open SimpleGraph`, the same context as my mock.

**Gate hygiene for the child-1 L-file.** The draft is not gate-ready as it stands:
- drop the 17 `#print` lines;
- remove the word `class` from comments (it is a forbidden word; it appears at lines 8 and
  371–425);
- move every helper into `namespace Recon.Checked.L_<child1>`;
- keep the imports to `Recon.Checked.L_found_pinned_parity_reconstruction` and
  `Recon.Checked.L_…__p`, which are allowed as checked;
- drop the `S_X` import and the `x_of_rest_*` consumers, which belong in the R-file.

There are no double quotes and no other forbidden words.

**Honest scope.** The reduction banks a checked, strictly larger pinned class. G9 shows it
is not the round-46 vacuity pattern at the class level. Whether X ∩ PinX ≠ ∅ is unknown, so
child 2 may be no smaller than X in content. Do not report it as progress on X itself.
