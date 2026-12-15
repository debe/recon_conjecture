# Round 30 Latin sitting: handoff

**Status: stopped at a closed proof of the obligation (B2), not at the budget** (about
30 minutes of wall clock of the 2.5 hours, ending about 08:55 UTC, 2026-12-15).

- (B2) `LatinCloses`, the **single-family** version, compiles as a whole proof.
- Combined with the descent draft, the induction hypothesis on smaller orders disappears
  and the dichotomy collapses to the single blocker (B1). (B1) alone is compiled to be
  equivalent to the class statement, for every class.
- Nothing here is checked. Everything is a Scratch draft that compiles locally (exit 0,
  no warnings, axioms within `propext`, `Classical.choice`, `Quot.sound`). No gate
  operation, no commit, no ledger change except two lease heartbeats (`r30-descent`).
  No independent review has happened. The frozen leaf is unchanged and open.

## Files and reproduction

```sh
STEP=conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1
cd lean && lake env lean Recon/Scratch/$STEP/r30_latin.lean                 # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_latin_descent.lean         # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_latin_witness.lean         # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_latin_root_candidate.lean  # exit 0
cd lean && lake env lean Recon/Scratch/$STEP/r30_latin_tournament.lean      # exit 0
```

| Scratch source | archive copy | SHA-256 |
|---|---|---|
| `r30_latin.lean` | `latin.lean.txt` | `16f4d9294441ad9f7e8c6ab7b569bc721ab602ef125cea98b4aa31335fb46f88` |
| `r30_latin_descent.lean` | `latin_descent.lean.txt` | `9879b5d63aa57d41b4326212566e33354d07b7429bea01ea3cac07cabb0f4637` |
| `r30_latin_witness.lean` | `latin_witness.lean.txt` | `4860cdbaa35a9dfa2218da246abad3320d41608c9a2ff30155784b86bf1f3c00` |
| `r30_latin_root_candidate.lean` | `latin_root_candidate.lean.txt` | `51d92c8a488b224ce24c502f06f72b478a5eeeafb637041019641280ccfff8ed` |
| `r30_latin_tournament.lean` | `latin_tournament.lean.txt` | `066e39391e4d29d28e0e279cd8504ef5b27c296d2471bbb598e00ba747efce07` |
| `r30_latin_axioms.lean` | `latin_axioms.lean.txt` | `94c13d91fd6c58df7940a056dac469f4357d4ac3c4dce9470c6c4e0f8bcebce8` |
| `r30_latin_descent_axioms.lean` | `latin_descent_axioms.lean.txt` | `3bb2a0fb9b997fa2abfde4081c4dd1e5b666a88118e9980a2676ed6629e70ba1` |
| `r30_latin_witness_axioms.lean` | `latin_witness_axioms.lean.txt` | `e71b14788d9c1cd9bef2aa8c36e2b1cf0b13e3e67affacc22ca9306a0bb54d98` |
| `r30_latin_root_candidate_axioms.lean` | `latin_root_candidate_axioms.lean.txt` | `7ecff34cda99272418054580c4f75d2bf1a23bba817ed648ee8debefbdf0c5f9` |
| `r30_latin_tournament_axioms.lean` | `latin_tournament_axioms.lean.txt` | `c5794a9b75497cd15b073308658eb77f18835d1ce3583d8acff47d851f6efaad` |

`compile.log` (2026-12-15, 08:46 UTC, Lean 4.36.0) holds the command, the hashes, the exit
codes (all 0, empty output for the five sources) and 33 `#print axioms` lines, none
outside the three standard axioms. The `_axioms` files are the sources plus
`#print axioms` lines. Whole proofs compile, not only statements; no `sorry`, `admit`
or `native_decide`.

Imports. `r30_latin.lean`: `Mathlib`, the leaf statement module (not used by any proof)
and the checked `L_…__pointed_pair_symmetric` (`extE`, `extE_a`, `extE_ne`, `extE_adj`,
`deg_extE`, `deg_T0`, `ncard_sum`). `r30_latin_tournament.lean`: `Mathlib` only. No
Scratch file imports another one. Copies, each verified byte-identical by script:

- `ite_one_pos`, `ite_one_neg`, `nbr_card`, `latin_two_degree` in `r30_latin.lean` are
  copied from `r30_descent_latin.lean`;
- `namespace Recon.R30Exterior` in `r30_latin_descent.lean` is the whole namespace of
  `r30_descent_exterior.lean`.

The copied code is recompiled inside these files, so the results below do not depend on
the review of the `r30_descent` drafts for their proofs; they do depend on it for the
meaning of the copied definitions (`Dfin`, `MinPair`, `Coherent`, `GlobalMin`, `Extends`).

---

## Part 1. (B2) is closed locally (`r30_latin.lean`, namespace `Recon.R30LatinClose`)

Variables `{n : ℕ} {G H : SimpleGraph (Fin n)} {σ : Equiv.Perm (Fin n)}`,
`p_t := extE (e t)`.

```lean
lemma col_bij (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
    (hL : ∀ x y, x ≠ y → ∀ a, extE (e x) a ≠ extE (e y) a) (a : Fin n) :
    Function.Bijective (fun z => extE (e z) a)
lemma row_bij (e) (hL) (c : Fin n) : Function.Bijective (fun z => (extE (e z)).symm c)

theorem regular_card_iso (hn : 3 ≤ n) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
    (hreg : ∀ x y, (G.neighborSet x).ncard = (G.neighborSet y).ncard) (z : Fin n) :
    ∀ a b, H.Adj (extE (e z) a) (extE (e z) b) ↔ G.Adj a b       -- no Latin hypothesis
theorem latin_deg_le (hn : 3 ≤ n) (e) (hL) (x y : Fin n) :
    (G.neighborSet y).ncard ≤ (G.neighborSet x).ncard + 1

theorem latin_two_degree_sigma_iso (hn : 3 ≤ n)
    (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
    (hL : ∀ x y, x ≠ y → ∀ a, extE (e x) a ≠ extE (e y) a) (d : ℕ) (a₀ b₀ : Fin n)
    (ha₀ : (G.neighborSet a₀).ncard = d) (hb₀ : (G.neighborSet b₀).ncard = d + 1) :
    ∀ y a, H.Adj (σ y) (σ a) ↔ G.Adj y a

theorem latin_closes (hn : 3 ≤ n) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
    (hL : ∀ x y, x ≠ y → ∀ a, extE (e x) a ≠ extE (e y) a) : Nonempty (G ≃g H)

def LatinCloses : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))
    (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)),
    (∀ x y, x ≠ y → ∀ a, extE (e x) a ≠ extE (e y) a) → Nonempty (G ≃g H)
theorem latinCloses : LatinCloses

-- the same with no declaration outside Mathlib in the statement
def cardOfPerm {m : ℕ} {A B : SimpleGraph (Fin m)} (t u : Fin m) (p : Equiv.Perm (Fin m))
    (h0 : p t = u) (hp : ∀ a b, a ≠ t → b ≠ t → (B.Adj (p a) (p b) ↔ A.Adj a b)) :
    Recon.card A t ≃g Recon.card B u
lemma extE_cardOfPerm … (a : Fin m) : extE (cardOfPerm t u p h0 hp) a = p a
theorem latin_closes_perm {m : ℕ} (hm : 3 ≤ m) {A B : SimpleGraph (Fin m)}
    (p : Fin m → Equiv.Perm (Fin m)) (hinj : Function.Injective (fun t => p t t))
    (hp : ∀ t a b, a ≠ t → b ≠ t → (B.Adj (p t a) (p t b) ↔ A.Adj a b))
    (hL : ∀ t t', t ≠ t' → ∀ a, p t a ≠ p t' a) : Nonempty (A ≃g B)
def LatinFamilyIso : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (p : Fin n → Equiv.Perm (Fin n)),
    Function.Injective (fun t => p t t) →
    (∀ t a b, a ≠ t → b ≠ t → (H.Adj (p t a) (p t b) ↔ G.Adj a b)) →
    (∀ t t', t ≠ t' → ∀ a, p t a ≠ p t' a) → Nonempty (G ≃g H)
theorem latinFamilyIso : LatinFamilyIso
```

The isomorphism is explicit:

- **regular case** (all degrees equal): every filled card map `p_z` is an isomorphism;
  this is `deg_extE` plus `deg_T0`, and needs no Latin hypothesis;
- **two-degree case** (degrees `d` and `d + 1` both occur): **the alignment `σ` itself is
  an isomorphism** `G → H`;
- `latin_deg_le` shows there is no third case.

The argument of `latin_two_degree_sigma_iso` (it is the compiled proof, in words). Write
`A` for adjacency indicators, `ℓ_G(a) = [deg_G a = d]`.

1. `(i)` is the copied `latin_two_degree`: for `a ≠ z`, `A_H(σ z, p_z a) = ℓ_G(a)`.
2. `(ii)` follows from `(i)` and `deg_extE`: for `a ≠ z`, `A_G(z, a) = [deg_H (p_z a) = d]`.
3. Fix `y ≠ a` and put `c = σ y`. In a Latin family the row `z ↦ p_z⁻¹ c` and the column
   `z ↦ p_z a` are both bijections of `Fin n` (`row_bij`, `col_bij`), so
   `Σ_z A_G(p_z⁻¹ c, a) = deg_G a` and `Σ_z A_H(c, p_z a) = deg_H c = deg_G y`.
4. The two sums agree term by term except at `z = y` and `z = a` (the card map `p_z`
   preserves the pair `{p_z⁻¹ c, a}` unless `z` is one of its two vertices). At `z = y`
   the terms are `A_G(y, a)` and `ℓ_G(a)` by `(i)`; at `z = a` they are `ℓ_G(y)` by `(ii)`
   and `A_H(σ y, σ a)`.
5. So `deg_G a − deg_G y = A_G(y, a) − ℓ_G(a) + ℓ_G(y) − A_H(σ y, σ a)`, and
   `deg + ℓ = d + 1` gives `A_G(y, a) = A_H(σ y, σ a)`.

In matrix form: the permutation matrices of a Latin family sum to the all-ones matrix
`J`; summing the card identities `P_z A_G − A_H P_z = (rank ≤ 2, degree data)` over `z`
turns the left side into `J A_G − A_H J`, which is degree data too.

Non-vacuity (`r30_latin_witness.lean`, hand-built, decided by the kernel):
`p3_witness` (the path on three vertices with the three transpositions: all hypotheses
of `LatinFamilyIso`, degrees 1 and 2) and `k3_witness` (the triangle with the three
rotations).

The all-families version and `latin_all_card_rigid` are no longer needed.

---

## Part 2. How (B2) combines with (B1) (`r30_latin_descent.lean`, namespace `Recon.R30LatinDescent`)

At a coherent locally minimal pair the cards with hole in the support `D` are a Latin
family for the pair `(G[D], H[S])`. Transporting to `Fin |D|` and applying
`latin_closes_perm` gives `G[D] ≃g H[S]` outright, so the hypothesis on smaller orders
(`hRC`, `hIH`) of the descent draft is not needed.

```lean
theorem support_iso (hmin : MinPair e x y) (hA : Coherent e x y)
    (h3 : 3 ≤ (Dfin e x y).card) :
    Nonempty (G.induce (Dfin e x y : Set (Fin n)) ≃g H.induce (Sfin e x y : Set (Fin n)))
theorem coherent_min_iso (hn : 3 ≤ n) (hxy : x ≠ y) (hmin : MinPair e x y)
    (hA : Coherent e x y) : Nonempty (G ≃g H)
theorem extends_coherent (hG : GlobalMin e x y) (hE : Extends e x y) :
    ∃ e' : ∀ t, Recon.card G t ≃g Recon.card H (σ t), MinPair e' x y ∧ Coherent e' x y
theorem globalMin_extends_iso (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hE : Extends e x y) : Nonempty (G ≃g H)
theorem globalMin_not_extends (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hnon : ¬ Nonempty (G ≃g H)) : ¬ Extends e x y
theorem globalMin_support_proper (hn : 3 ≤ n) (hxy : x ≠ y) (hG : GlobalMin e x y)
    (hnon : ¬ Nonempty (G ≃g H)) : ∃ a, extE (e x) a = extE (e y) a
theorem iso_iff_coherent_min {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) :
    Nonempty (G ≃g H) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
        (x y : Fin n), x ≠ y ∧ MinPair e x y ∧ Coherent e x y

def ExtensionAtMin (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), C n G → ¬ Nonempty (G ≃g H) →
    ∀ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
      x ≠ y → GlobalMin e x y → Extends e x y
theorem extensionAtMin_iff (C) : ExtensionAtMin C ↔ Recon.ClassReconstructible C

-- minimum over all alignments as well
def GlobalMinAll (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n) : Prop :=
  ∀ (σ' : Equiv.Perm (Fin n)) (e' : ∀ t, Recon.card G t ≃g Recon.card H (σ' t))
    (z z' : Fin n), z ≠ z' →
    Finset.card (targetRel (e x) (e y)).support ≤ Finset.card (targetRel (e' z) (e' z')).support
theorem exists_globalMinAll (hn : 2 ≤ n) (hGH : Recon.Hypomorphic G H) :
    ∃ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t))
      (x y : Fin n), x ≠ y ∧ GlobalMinAll e x y
theorem globalMinAll_of_iso (hn : 2 ≤ n) (φ : G ≃g H) (h : GlobalMinAll e x y) :
    Dfin e x y = ∅
def ExtensionAtMinAll (C) : Prop :=          -- no nonisomorphism hypothesis
  ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), C n G →
    ∀ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
      x ≠ y → GlobalMinAll e x y → Extends e x y
theorem extensionAtMinAll_iff (C) : ExtensionAtMinAll C ↔ Recon.ClassReconstructible C
def ExtensionAtMinNonIso (C) : Prop := …     -- both restrictions; weakest compiled form
theorem extensionAtMinNonIso_iff (C) : ExtensionAtMinNonIso C ↔ Recon.ClassReconstructible C
theorem nonIso_min_facts (hn : 3 ≤ n) (hnon : ¬ Nonempty (G ≃g H)) (hxy : x ≠ y)
    (hG : GlobalMinAll e x y) :
    (∃ a, extE (e x) a = extE (e y) a) ∧ ¬ Extends e x y ∧
      ∀ σ' e' z z', z ≠ z' → MinPair e' z z' → ¬ Coherent e' z z'
```

Assessment of the combination.

- `min_counterexample_dichotomy` of the descent sitting had two branches and an
  induction hypothesis. The Latin branch is now closed (`latin_closes`), and the
  hypothesis `hIH` is gone (`globalMin_extends_iso`). What is left is exactly
  `¬ Extends e x y` at every global-minimum pair of a nonisomorphic pair
  (`globalMin_not_extends`), with a proper support (`globalMin_support_proper`).
- The first "structural limit" recorded in the descent handoff no longer holds: the
  descent is class-agnostic and needs nothing below the leaf. For the leaf's class `C`,
  `extensionAtMin_iff C` reads `ExtensionAtMin C ↔ S_<leaf>`.
- These equivalences are honest in both directions: **(B1) is as strong as the class
  statement**. They move the difficulty and do not reduce it. In a nonisomorphic pair the
  conclusion of (B1) is false at every global minimum (`globalMin_not_extends`), so
  proving `ExtensionAtMinNonIso C` means deriving a contradiction from a nonisomorphic
  pair whose minimal pair has proper support.
- The second structural limit of the descent handoff stands in this form: a coherent
  locally minimal pair has support of size 0, or at least 3 and then the support is a
  module (`card_ge_three`, `support_is_module`; not compiled as one statement). So for a
  prime `G` the only coherent minimal pairs have empty support (the two filled maps
  already coincide) or full support (the Latin case, now closed). The descent has no
  mechanism in between for prime graphs.
- The picture of the earlier handoff, "rung 3 from below and rigidity from above", is
  now one-sided: the top is closed, and the Latin regime is the easy extreme, because
  averaging over a Latin family is exact.

## Exact remaining obligation

Fully quantified, compiled as a definition (a candidate Prop, not a theorem), in its
weakest form; `C` is the class of the step being attacked:

```lean
def ExtensionAtMinNonIso (C : (n : ℕ) → SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), C n G → ¬ Nonempty (G ≃g H) →
    ∀ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
      x ≠ y → GlobalMinAll e x y → Extends e x y
```

with `Extends e x y := ∀ z ∈ Dfin e x y, ∃ f : card G z ≃g card H (σ z), ∀ a ∉ Dfin e x y,
extE f a = extE (e x) a`. By `extends_of_inner` only `z ∉ {x, y}` matters. Equivalent
targets, all compiled: produce a coherent locally minimal pair in some family of some
alignment (`iso_iff_coherent_min`), or refute `nonIso_min_facts`. The smallest open
instance is support size 3, which is the `ThreeCycleBothHoles` situation of the round 30
report; nothing in this sitting touches it.

## Sanity check against tournaments

Which steps use undirected finite simple-graph structure:

1. **`deg_T0`** (the alignment preserves the degree of the deleted vertex; proved through
   the checked edge count `|E(G)| − |E(G − x)| = deg x`). It is used for
   `deg_H (σ x) = deg_G x` in `latin_two_degree`, `latin_deg_le`, `regular_card_iso`
   and in step 3 above. For tournaments the arc count of a card carries no information
   and the statement is false.
2. **Symmetry of adjacency**: `G.adj_comm` turns the row sum of step 3 (an in-degree of
   `a`) into `deg_G a`, while the column sum is an out-degree of `c`; `deg_extE` uses
   `adj_comm` twice.
3. Finiteness: injective implies bijective for rows and columns, and the degree sums.

The statement itself is **false for tournaments**, with a compiled witness
(`r30_latin_tournament.lean`, `Mathlib` only, hand-built, decided by the kernel):
`R1` = a source joined to a cyclic triangle, `R2` = a cyclic triangle joined to a sink,
on `Fin 4`. `both_tournaments`, `latin_family` (the table `tp` is a family of
injections with `tp t t = t`, `tp t` preserves arcs off `t`, and any two rows disagree
everywhere) and `not_isomorphic` all compile. So `LatinFamilyIso` with arcs in place of
edges fails at order 4, and the proof breaks exactly at step 1: the alignment sends the
source (score 3) to the sink (score 0).

Sketch, not compiled: if one adds the hypothesis that the alignment preserves scores,
the same double count goes through for tournaments (`n = 2(d + 1)` replaces
`deg + ℓ = d + 1`). So the argument is specific to graphs only through `deg_T0`; this
is not in conflict with Stockmeyer's pairs unless they carry a score-preserving Latin
family, which I did not examine (UNVERIFIED either way).

Hypergraphs: for `k ≥ 3` a card map leaves all edges through the hole undetermined and
the one-bit identity `deg_extE` has no analogue; not examined further.

## Candidate root (not proposed)

`LatinFamilyIso` mentions only Mathlib declarations and could be proposed as a root of
the `found` program (suggested id `found_latin_family_iso`); it is the top of the
support ladder and a tool for any module descent. `r30_latin_root_candidate.lean` is a
gate-shaped draft: imports `Mathlib`, `Recon.Basic` and the checked
`L_…__pointed_pair_symmetric`; helpers in `namespace Recon.Checked.L_found_latin_family_iso`;
the last declaration spells the statement out where the gate wants
`Recon.Statements.S_found_latin_family_iso`. A grep for the gate's forbidden tokens
finds none. The step does not exist; proposing, the two fidelity reviews and approval
are the strategist's and the human's decision. The hypothesis
`Function.Injective (fun t => p t t)` stands for "the alignment is a bijection"; I did
not check whether it can be dropped.

Whether to re-root the leaf on `ExtensionAtMin` through `check-reduction` is a
reducer's decision. A split by support size would be kernel-checkable with
`extensionAtMinAll_iff` as the implication, but its children would not be visibly
smaller than the leaf.

## Sketch remarks toward (B1) (paper only, not compiled, not results)

- Every card map is an isomorphism up to degree data: for `a ≠ z`,
  `A_G(z, a) − A_H(σ z, p_z a) = deg_G a − deg_H (p_z a)` (this is `deg_extE`). Any
  multiset of card maps whose permutation matrices sum to a multiple of `J` can be
  averaged as in Part 1; a Latin family is the simplest such multiset.
- Trace dichotomy for coherent rows. Let `Z` be a set of at least two cards that agree
  with the common map `φ` off `D`. Comparing the multisets of exterior traces of `D`
  and `S` through each card of `Z`: either every `z ∈ Z` has the trace of its target
  `σ z`, or all `z ∈ Z` have one trace `T₁`, all `σ z` one trace `T₂`, and `T₁ ≠ T₂`.
  With `|D| = 3` the second case is the unequal trace exchange of
  `ThreeCycleBothHoles`. With `Z = D ∖ {w}` and `|D| ≥ 4` the second case is impossible
  by the same count, and the first makes `D` a module.

## Assessment

- (B2) is closed locally by a short, explicit argument; it should be reviewed
  independently (statement fidelity of `LatinCloses` / `LatinFamilyIso`, the two
  witnesses, reproduction of the compile log) before anything is built on it.
- The order descent is now a clean equivalence, `ExtensionAtMin C ↔ ClassReconstructible C`,
  with no induction and no Latin residue. It does not shrink the leaf. The remaining
  blocker (B1) is an extension problem for a partial isomorphism at a minimal pair of
  proper support; I have no mechanism for it.
- Reusable: `latin_closes_perm` (a Latin family of near-isomorphisms gives an
  isomorphism), `coherent_min_iso`, `iso_iff_coherent_min`, and the tournament witness
  as a guard for any later averaging argument.
