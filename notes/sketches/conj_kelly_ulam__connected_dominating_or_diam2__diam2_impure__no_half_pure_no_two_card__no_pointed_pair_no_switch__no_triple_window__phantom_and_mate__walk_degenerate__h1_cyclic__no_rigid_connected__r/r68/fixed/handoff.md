# Round 68 handoff, line FIXED (the fixed-card arena)

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message.** Local
compiler artifacts in Scratch, three scripts, and paper remarks marked **derived**. `<R>` = this
step directory; leaf = `<R>__x__rest__r__r__r__r` (frozen, D line). 2026-12-27.

## 0. Verdict

- The four obligations of `r68_stepback.md` §3 compile as whole proofs with standard axioms; no
  goal needed more than two compile cycles. They are stronger than typed there: **no matching-twist
  form of K is used**, only identical card alignment and integral H1.
- The class `FixedCRClass` (integral H1 for τ, and a τ-fixed x whose neighbourhood is a union of
  classes of the colour refinement of G − x seeded by closed-walk counts) is reconstructible
  (`fixedCRRecog_reconstructible`, local compile).
- **It is a side class.** It does not close the leaf and gives nothing when τ has no fixed vertex.
- **New negative result (compiled):** without the closed-walk seed the line is empty. Plain-CR
  recognition at x implies the hypothesis of the checked `__q` at x (`plainClass_sub_q`). Only
  the signed closed-walk information in the seed can go beyond `__q`.
- **Calibration (scripts):** W7, T8, W8 satisfy FixedWalkRecog at every fixed vertex, and they
  also satisfy the `__q` hypothesis at every fixed vertex, so they do not test the residual. Two
  purpose-built graphs do: F9 (n = 17) is in the class with `__q` failing; F12 (n = 25) is in
  the class with both `__q` and WDCond failing.

## 1. Novelty check (what was tried before, and the difference)

| Earlier item | What it does | Difference here |
|---|---|---|
| QD(a), `quotient_descent` C1.2 (r17); checked `__q` | x ∈ Fix τ and a rigid unsigned quotient of G − x force the card map to be orbit-preserving, so Q is a cut | No orbit preservation and no cut: the card map only has to carry N(x) to N(x), and it is extended. The conclusion is K ≅ G directly. |
| r24 `exotic_moves_neighbourhood` (`extPerm`, `extIso`, local) | Extends a card **automorphism** of G − x preserving N(x) to Aut G; used with CO(G) for the carrier dichotomy | Here the extended map is the card **isomorphism** G − x → K − x, and N(x) is preserved because of tied invariants, not by hypothesis. |
| `t4.md` remark after Lemma E (line 90) | "At a fixed hole ... extension still requires f(N_K(x)) = N_G(x)"; stated, not pursued | This line supplies a sufficient condition for exactly that. |
| `card_maps_beyond_counts.md` §5 L1 (Kocay 1984, Lemma 1.5) | Recognise, then extend; at a moved hole it needs τ-equivariance, the ML wall of r41 | At a fixed hole N_K(x) = N_G(x) is τ-invariant (`fixed_nbr`), so tied functions suffice. |
| Rounds 17, 28, 41; `audit_qd_early.md`, `audit_qd_late.md` | None of the ten QD headings uses a card-extension theorem; r41 locates the wall at orbit preservation | Not a way through that wall; a different sufficient condition next to it. |

Not found anywhere in `notes/`: the pointwise closed-walk tie inside the card at a fixed vertex,
or colour refinement of a card used as a recogniser of N(x).

## 2. Lean artifact

- Draft: `lean/Recon/Scratch/<R>/r68_fixed.lean` (886 lines, sha256 `eb7a0833…8a0f11`);
  archive `r68_fixed.lean.txt` here. Namespace `Recon.Scratch.R68F`.
- Imports: `Mathlib` and the checked walk_diag module `L_<R>__x__rest__r__walk_diag`
  (transitively: `found_matching_twist_normal_form`, walk_degree_corank_one,
  pointed_pair_symmetric).
- Checked declarations used: `pm_rows`, `closed_tie`, `sym_part`, `pow_inv`, `Bm`, `Bm_apply`,
  `Bm_pow`, `Bm_pow_nonrep`, `H1`, `TW`, `cardTransport`, `comapIso`, `del`, `del_apply`,
  `submatrix_pow_equiv`, `extE`, `extE_a`, `extE_adj`. The normal form and `signed_tie` are
  **not** needed: the Bm tie is re-derived from `closed_tie` and `sym_part` (`aligned_facts`).
- Command: `cd lean && lake env lean Recon/Scratch/<R>/r68_fixed.lean` → no output, exit 0.
- Axioms: `r68_fixed_axioms.lean.txt` = the draft + an import of the frozen `__q` statement +
  the probe `example : S_…__q = Recon.ClassReconstructible QClass := rfl` + 25 axiom reports.
  Exit 0; every report lists `propext, Classical.choice, Quot.sound` (`fixed_extend`: no
  choice). Log: `compile.log`. Whole proofs; no placeholder; the forbidden-token scan is clean.

### Compiled names

Matrix level (any ℤ-matrices on `Fin n`):
- `CRS S A m z z'`: colour refinement of A from the seed relation S, as a relation, by recursion
  on rounds; `walkSeed A`; `CR A := CRS (walkSeed A) A`; `CRp A` (trivial seed).
- `crs_psi` (**arena principle**): AG τ-invariant, AK − AG with τ-antisymmetric rows, S an
  equivalence preserved pointwise by τ and by an isomorphism φ : AG → AK. Then
  `∀ m z, CRS S AG m (φ z) z`.
- `crs_twist_eq`: under the same hypotheses the refined partitions of AK and AG are equal.
- `crs_quot` (**blindness**): a permutation e commuting with τ and preserving
  `A a b + A a (τ b)` (an automorphism of the unsigned quotient) preserves every refined colour,
  provided it preserves the seed.
- `fixed_core`: τ x = x, equal Bm power diagonals ⇒ equal power diagonals of `del · x`.

Graph level (G, K on `Fin n`, 3 ≤ n, `H1 G τ`, `g : ∀ v, card G v ≃g card K v`, `τ x = x`):
1. `fixed_nbr`: `K.Adj x z ↔ G.Adj x z`. `fixed_card_twist`: additionally the deleted matrices
   are τ-invariant, their difference has τ-antisymmetric rows, and
   `Bm (del A x) τ = Bm A τ` for both graphs (the card is the twist of the card on the same
   matching edges).
2. `fixed_walk_tie`: `((del A_K x)^k) z z = ((del A_G x)^k) z z` for all k, z.
   `fixed_card_transport`: naturality of these counts along `extE e`.
3. `fixed_refine_eq`: `CR (del A_K x) m z z' ↔ CR (del A_G x) m z z'`.
   `psi_preserves`: `CR (del A_G x) m (extE ψ z) z` for every ψ : card G x ≃g card K x.
4. `fixed_extend` (no H1): ψ with `K.Adj x (extE ψ z) ↔ G.Adj x z` for z ≠ x gives G ≃g K.
   `FixedCRRecog`, `FixedWalkRecog` (round 0, the step-back's definition),
   `fixedCRRecog_of_walk`, `fixedCRRecog_iso`, `fixedCRRecog_twist_iso` (K = `TW G τ Q`),
   `fixedCRRecog_reconstructible`, `fixedWalkRecog_reconstructible`.
5. `FixedResidual`, `fixedResidual_iff` (= ¬FixedCRRecog at a fixed x), and
   `residual_of_noniso`: if K ≇ G, then at **every** fixed x the card map realises the residual:
   some z ≠ x has `∀ m, CR (del A_G x) m (extE (g x) z) z` and
   `¬ (G.Adj x (extE (g x) z) ↔ G.Adj x z)`.
6. `fixed_seed_iso`: the same conclusion G ≃g K for **any** seed S that is an equivalence,
   preserved pointwise by τ and by `extE (g x)`. This is the typed consumer for line 2.

Polarity (Part E):
- `quot_orbitwise_of_h1`: under integral H1, a permutation commuting with τ that preserves both
  unsigned type bits of every pair is orbitwise. (Test vector
  f = 1_v + 1_τv − 1_ev − 1_τev in the H1 clause.)
- `not_q_moves_nbr`: under H1, a witness e of the negated `__q` clause at x moves N(x).
- `q_of_plainRecog`, `plainClass_sub_q`: plain-CR recognition at x ⇒ the `__q` clause at x;
  the plain class is inside `QClass` (verbatim the frozen `__q` class, rfl-probed).
- `fixedResidual_of_not_q`: a `¬__q` witness at x that preserves the closed-walk counts of G − x
  gives `FixedResidual G τ x`.
- `residual_or_walk_visible`: for G ∉ QClass, H1 τ, τ x = x, there is a `¬__q` witness e at x
  with `FixedResidual G τ x ∨ ∃ k z, ((del A x)^k) (e z) (e z) ≠ ((del A x)^k) z z`.

## 3. Calibration (scripts; one witness each, no enumeration)

`calib_fixed.py` → `calib_fixed.log`; `build_f9.py` → `build_f9.log`; `build_f12.py` →
`build_f12.log`. Exact integer arithmetic; H1 in the exact nullspace form of the Lean clause.

| Graph | n, Fix | FixedWalkRecog | plain CR | `__q` hypothesis | WDCond | metric, MG |
|---|---|---|---|---|---|---|
| W7 | 20, 4 | all 4 fixed x | recognises | holds at all 4 | fails (r61 log) | D2; cyclic (r61 log) |
| T8 | 20, 4 | all 4 | recognises | holds at all 4 | not recomputed | D2 |
| W8 | 21, 5 | all 5 | recognises | holds at all 5 | not recomputed | D2 |
| F9 `PlzTrnjtxYbsxCuGycNOd?ro` | 17, 1 | holds | **fails** (merges the pairs {12,13}, {14,15}) | **fails** | holds (0 of 511) | D2; cyclic, connected |
| F12 (graph6 in the log) | 25, 1 | holds | **fails** (merges the pairs {16,17}, {18,19}) | **fails** | **fails** (Q0 tied, not a cut) | D2; cyclic, 2 components |

- On W7, T8, W8 nothing merges: the round-0 classes are already the τ-orbits. They are in the
  checked `__q` class, so they are not leaf members and do not exercise the residual.
- F9 and F12 are built so that the transposition of two pair-orbits is an automorphism of the
  unsigned quotient of G − x while x is adjacent to one of the two pairs. Plain CR merges the two
  orbits, as `q_of_plainRecog` predicts. The closed-walk seed separates them because the two
  orbits lie on matching triangles of opposite sign.
- F12: τ swaps 2i ↔ 2i+1 (i < 12) and fixes 24. WF status of Q0: 16 of 25 same-index cards are
  not fractionally isomorphic, so Q0 is not a card-aligned twist. |Aut G| = 4 (MG has two
  components). **Derived:** τ is still the only H1 involution, since an H1 involution has the
  classes of the walk and degree generators as its orbits. So F12 ∉ QClass and ∉ WDClass, on
  script plus this remark. Neither graph was tested against the other clauses of the leaf.

## 4. Relation to the leaf, with polarity

- The leaf body contains `¬ QClass n G` verbatim (read in the statement record; `QClass` is
  rfl-equal to the `__q` class). So for every H1 τ and every τ-fixed x the leaf supplies an e:
  fixing x, commuting with τ, preserving the unsigned types off x, not orbitwise.
- Compiled consequences on the leaf: e moves N(x) (`not_q_moves_nbr`); plain-CR recognition
  fails at every fixed x (`q_of_plainRecog`); and at each fixed x, `FixedResidual` holds or e
  changes a closed-walk count of G − x (`residual_or_walk_visible`).
- Polarity. `FixedCRRecog` is a positive determination hypothesis, like `__q`, WD and PM+. No
  negated leaf clause supplies it. Its negation `FixedResidual` is an existence statement
  (a neighbour and a non-neighbour of x with the same refined colour), weaker in kind than the
  `¬__q` witness (a colour coincidence, not a quotient symmetry). `¬__q` implies it exactly when
  some witness e is walk-invisible in the card.
- Neither hypothesis implies the other: `__q` holds without recognition in principle (a rigid
  quotient need not be CR-discrete; no witness built), and recognition holds without `__q`
  (F9, F12).
- A split of the leaf by `FixedCRClass` would therefore be one more side class whose negation
  (`∀ τ x, FixedResidual`) nothing consumes yet. **No reduction is proposed.**

## 5. Exact blocker and next obligation

- **Blocker.** For a hypothetical counterexample the compiled `residual_of_noniso` is all the
  arena gives: at every fixed x the card map moves N(x) inside the closed-walk-seeded CR classes
  of G − x. Nothing compiled or derived contradicts that. For Fix τ = ∅ there is no arena.
- **Next obligation (line 2 of the step-back), now with a typed consumer.** Produce a finer seed
  and feed `fixed_seed_iso`. The missing lemma, fully quantified, copied from the step-back §4
  and **not elaborated** (a candidate, truth unknown; constants for the compiler to fix).
  `SpanBound` and `PatL` exist in `r67_span.lean`; `rhAvoid R G x z` (rooted homomorphisms of R
  into G − x at z) is **not yet defined**:
  ```lean
  theorem fixed_pin_tie (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
      (Q : Finset (Sym2 (Fin n))) (hQM : (Q : Set (Sym2 (Fin n))) ⊆ (MG G τ).edgeSet)
      (hcards : ∀ v, Nonempty (Recon.card G v ≃g Recon.card (TW G τ Q) v))
      (x : Fin n) (hx : τ x = x) (s₀ : ℕ) (hspan : SpanBound G τ s₀)
      (R : PatL) (hk : R.1 + 1 + 2 * s₀ ≤ n) (z : Fin n) :
      rhAvoid R (TW G τ Q) x z = rhAvoid R G x z
  ```
  With it, `S z z' := walkSeed (del A x) z z' ∧ ∀ R in range, rhAvoid R G x z = rhAvoid R G x z'`
  satisfies the three seed hypotheses of `fixed_seed_iso` (naturality of `rhAvoid` along
  `extE (g x)` is the `card_sub` argument). Not attempted here.
- **Not formalised (routine, not needed above):** seeded CR refines plain CR
  (`CRS S A m ⊆ CRS S' A m` for S ⊆ S'); it needs a sum over the fine classes inside a coarse one.

## 6. Flaw checks done

- Vacuity: the class is non-empty (five script witnesses); `fixed_extend` uses no H1.
- No hypothesis asserts the conclusion: recognition is a G-only condition; alignment enters only
  through `pm_rows`, `closed_tie` and the card isomorphism at x.
- Tournaments, hypergraphs, infinite trees: the route rests on the checked Hagos tie
  (`closed_tie`) and on symmetric adjacency matrices; none of the three settings has it.
