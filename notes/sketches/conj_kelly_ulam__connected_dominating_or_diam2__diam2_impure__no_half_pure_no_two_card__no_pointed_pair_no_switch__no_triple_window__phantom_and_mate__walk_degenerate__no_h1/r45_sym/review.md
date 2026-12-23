# Red-team review of r45_sym (round 45)

Scope: `lean/Recon/Scratch/<D-noH1>/r45_sym.lean` (780 lines). I read the Lean first and the
handoff second. Nothing here is checked. This review is a development handoff, not acceptance.

Reproduced: `cd lean && lake env lean Recon/Scratch/<D-noH1>/r45_sym.lean` gives exit 0, no
errors or warnings, and the 14 `#print axioms` lines match `compile.out`. The Scratch file is
byte-identical to the archived `r45_sym.lean.txt`.

Red-team additions (compiled, standard axioms only): `lean/Recon/Scratch/<D-noH1>/r45_sym_redteam.lean`.
It is the author's file plus `induced2_symm`, `outWin_rev`, `cand_refine`,
`leaf_induced2_pair` and `leaf_induced2_moved`. The archive copy is
`redteam_r45_sym.lean.txt` and the output is in `redteam_compile.out`.

## 1. Fidelity of LeafPred / W3Pred / TPlusPred: **sound**

- Each `example : Recon.Statements.S_<id> = Recon.ClassReconstructible <Pred> := rfl` names the
  fully qualified constant from the imported trusted statement module. The file declares
  nothing in `Recon.Statements` (I grepped the declaration list), so nothing local shadows it.
  The kernel accepts the `rfl`, so each local predicate is definitionally the frozen one.
  `gen45.py` also extracts the text verbatim.
- The ledger records the T+ (`…__pointed_pair_asymmetric`), W3
  (`…__no_pointed_pair_no_switch__pointed_triple_window`) and `pure_degree_class` steps as
  checked. The leaf is frozen.
- The projections are type-checked against the expected clause, and no two leaf clauses are
  the same expression. So `h.1.1.1.1.2.1 : ¬ TPlusPred`, `h.1.1.1.2 : ¬ W3Pred` and
  `h.1.1.1.1.1.2.2.2.1 : ¬ pure_degree_class` pick the clauses claimed. I also used
  `h.1.1.1.1.1.2.2.2.2.1` as the negated `two_card` clause, and it type-checks.

## 2. Content: Lean **sound**; prose has two **flaws**

- `Induced2` is defined correctly. It requires `φ t = e t` on all of `{x,y}ᶜ` and does not
  say where `x, y` go. That is correct, because `induced_pair` (compiled) forces `φ` to map
  `{x,y}` onto `{u,v}` in one of the two orders. The pair `(x,y) = (u,v)` is included, so
  every automorphism of `G − {u,v}` must extend. `Matched2/3` and `DegStable2/3` match their
  docstrings.
- None of the main theorems has a vacuous hypothesis.
  - The local `tplus_of_matched` holds for K_{1,3} at (centre, leaf); I checked this on paper.
  - The global hypothesis of `SYM` (`∀ u ≠ v, Induced2 G u v`) is satisfiable. It is not
    near-empty; it is generic.
    - For an asymmetric G, it is equivalent to "every 2-card is asymmetric and the C(n,2)
      2-cards are pairwise non-isomorphic". Any coincidence would need the identity to carry
      `{x,y}ᶜ` onto `{u,v}ᶜ`.
    - The standard first-moment asymmetry count for G(n,1/2) shows this holds asymptotically
      almost surely. The count runs over partial bijections between (n−2)-sets: a map moving
      m ≥ 1 points has probability 2^{-Ω(mn)}, against at most n^{O(m)} choices. Such graphs
      are also non-regular a.a.s. The literature attribution (Müller 1976 / Bollobás 1990
      style) is UNVERIFIED.
    - So SYM applies to almost every graph, which is consistent with Bollobás. It fails for
      many small graphs (P3, K_{1,3}), and it is not anchored in Lean.
- **Flaw (prose overclaim).** Handoff §1 says that SYM's first form is "**false as stated**".
  The supporting theorem `sym_fails_regular_noswap` is conditional, and no instance with n ≥ 3
  is exhibited; §5 admits this. The only Lean instances are n ≤ 2 (for example K2), where the
  hypotheses hold trivially.
  - Even an instance would not matter here. The obstruction class is regular graphs, and
    regular graphs (n ≥ 3) satisfy the checked `pure_degree_class` predicate. That is exactly
    the argument inside `leaf_nonregular`.
  - Restricted to non-regular graphs, which include every leaf member, the first form is true
    (`SYM`). "False as stated" should be downgraded to "unexhibited, and irrelevant to the
    leaf".
- **`leaf_unexplained` versus `leaf_unmatched_coincidence`.**
  - On the leaf, the global SYM contrapositive gives nothing beyond ¬P.
    `leaf_unmatched_coincidence` yields `x' ≠ y'` with an unmatched coincidence onto
    `G − {x',y'}`, hence `¬ Matched2 G x' y'`, hence `¬ Induced2 G x' y'`. The author's
    honesty note is correct.
  - The only extra content is the localisation at every out-of-window pair and every triple.
    That localisation is a direct weakening of the leaf's own ¬T+ and ¬W3 clauses
    ("exceptional set nonempty or K fails" is weaker than "|T1| ≥ |T2| or K fails"). So
    `leaf_unexplained` and `leaf_unexplained_card` restate the leaf definition in automorphism
    or card language and give no new structural information.
  - Two parts are genuine: the non-regularity in `leaf_unexplained`'s first conjunct, and the
    twin argument behind `w3_iff_of_induced` (`ext_pointed`, `noSwapCard_of_induced`).

## 3. Usefulness of `CandInWindowInduced`: **flaw (mis-scoped)**, genuine but not a reduction

**Exact failing inference.** §7 says that the only place where a fully induced 2-card escapes
T+ and W3 is "the in-window, no-swap case". That is false for in-window pairs with unequal
degrees, and the def does not even include "no-swap". Here is the reason.

- `OutWin` is ordered. If `¬ OutWin G u v` and `deg u ≠ deg v`, then the degrees differ by
  exactly 1 and the reversed pair is out of window (`outWin_rev`, compiled).
- `Induced2` is symmetric (`induced2_symm`).
- So `tplus_of_matched G v u` puts G in checked T+.
- With `Swap3` at some w, `w3_of_matched` puts G in checked W3.

Compiled:

```lean
theorem cand_refine (G) (u v) (huv : u ≠ v) (hw : ¬ OutWin G u v) (hI : Induced2 G u v) :
    TPlusPred n G ∨ W3Pred n G ∨
      (deg u = deg v ∧ ∀ w, u ≠ w → v ≠ w → ¬ Swap3 G u v w)
theorem leaf_induced2_pair (G) (h : LeafPred n G) (u v) (huv) (hI : Induced2 G u v) :
    deg u = deg v ∧ ∀ w, u ≠ w → v ≠ w → ¬ Swap3 G u v w
theorem leaf_induced2_moved (G) (h : LeafPred n G) (u v) (huv) (hI : Induced2 G u v) :
    ∃ φ : G ≃g G, φ u ≠ u ∨ φ v ≠ v      -- else the leaf's ¬two_card clause is contradicted
```

So the honest residual on the leaf is a pair with **equal degrees**, all of its 2-card
isomorphisms induced, no automorphism swapping it while fixing a third vertex, and some
automorphism moving u or v. In particular, an asymmetric leaf member has no `Induced2` pair at
all.

**Is it a genuine target?** As a `ClassReconstructible` statement, `CandInWindowInduced` is a
genuine all-n target. It is neither near-trivial nor plausibly false.

- `Induced2` is not known to be recognizable from the deck, and a hypomorph H need not
  inherit it.
- A proof must show that H's copy of D = G − {u,v} is attached jointly like G's.
- The pointed census gives N_D(u) and N_D(v) only separately, each up to Aut(D).
- When every element of Aut(D) extends to an automorphism fixing u and v, the joint
  orientation appears to come for free. This is a sketch and UNVERIFIED.
- The hard sub-case is when some extension swaps u and v without fixing any third vertex.
  That is consistent with `leaf_induced2_moved`.

**It is not a step toward D in any kernel-checked sense.** Closing it leaves the complementary
leaf part, "no pair of G has `Induced2`", which is essentially the hard core and is unchanged.
A reduction of D would need a second child covering that part. If it is pursued, restate it
with `deg u = deg v ∧ ∀ w, ¬ Swap3 G u v w`, and preferably intersect it with the leaf
hypotheses, so it does not re-prove checked T+ and W3 cases.

No desk, gate, git or borg writes were made. The author's files are unedited. No small-n
enumeration was run.
