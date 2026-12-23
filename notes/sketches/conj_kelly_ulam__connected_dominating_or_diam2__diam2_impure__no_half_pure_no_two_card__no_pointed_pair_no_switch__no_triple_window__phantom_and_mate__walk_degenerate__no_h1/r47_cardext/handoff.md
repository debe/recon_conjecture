# r47_cardext: leaf members without `Cfg0` (every card automorphism extends)

Thinker handoff, round 47. **Nothing here is checked.** Local compiler artifact only (Scratch).
The requested contradiction `LeafPred n G → NoCfg0 G → False` was **not obtained**; it is recorded
as the Prop `LeafNoCfg0Empty` (statement only). What compiles is the normal form of the leaf
clauses under `NoCfg0`, and the exact relation between `NoCfg0` and "card automorphisms extend".

## Files

- Draft: `lean/Recon/Scratch/<D-noH1>/r47_cardext.lean` (954 lines, namespace
  `Recon.Scratch.r47_cardext`).
- Archive (this directory): `r47_cardext.lean.txt` (byte-identical, `cmp` clean),
  `r47_cardext_body.lean` (hand-written part), `gen47.py` (assembler), `compile.out`.
- Imports: `Mathlib`, the frozen `Recon.Statements.S_<D-noH1>`, checked
  `Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class`
  (`card_add_deg`, `bit_law`, `ncard_iso`, `restrictIso`).
- `gen47.py` copies verbatim: `LeafPred` from the trusted statement file (pinned by
  `example : S_<D> = ClassReconstructible LeafPred := rfl`), r46 lines 23-93, 438-513, 535-610
  (plumbing, `Cfg0`, clause readings and their projection pins), r45 lines 93-106, 127-133,
  647-657, 664-674 (`deg_aut`, `OutWin`, `S1set/S2set/K2`, `T1set/T2set/K3`).
- Compile: `cd lean && lake env lean Recon/Scratch/<D-noH1>/r47_cardext.lean`.
  Output: exit 0, no error, no warning, no `sorry`. All 21 `#print axioms` lines list only
  `propext`, `Classical.choice`, `Quot.sound` (`cfg1_of_twoCard_aut`: `propext`, `Quot.sound`).
- Every item below is a full compiled proof unless marked STATEMENT ONLY.

## Correction to the task wording

"`NoCfg0` ⟺ every automorphism of every card preserves `N(a)`" holds in one direction only.
Compiled exact relation:

    theorem noCfg0_iff (G : SimpleGraph (Fin n)) : NoCfg0 G ↔ CardAutPres G ∧ NoPseudoCross G

`CardAutPres G := ∀ a ψ t, G.Adj a t.1 → G.Adj a (ψ t).1` (ψ an automorphism of `G - a`);
`NoPseudoCross G`: every `Cfg0 G a b c` has an automorphism of `G - a` mapping `b` to `c`.
`Cfg0` only asks `b, c` removal-similar in `G - a`; the half not covered by card automorphisms
is `b, c` pseudo-similar in the card. UNVERIFIED whether a graph with `CardAutPres ∧ ¬NoCfg0`
exists: it needs a card with pseudo-similar vertices, and no witness was built (literature,
UNVERIFIED here: the smallest graphs with pseudo-similar vertices have 8 vertices).
All leaf theorems below take the stronger `NoCfg0`; those that only need `CardAutPres` say so.

## Part A: one-point extension (any vertex type; no finiteness unless stated)

    lemma extPoint (G : SimpleGraph V) {S T : Set V} {u u' : V} (hu : u ∉ S) (hu' : u' ∉ T)
        (α : G.induce S ≃g G.induce T) (hα : ∀ t : S, G.Adj u t.1 ↔ G.Adj u' (α t).1) :
        ∃ β : G.induce (insert u S) ≃g G.induce (insert u' T),
          (β ⟨u, _⟩).1 = u' ∧ ∀ t : S, (β ⟨t.1, _⟩).1 = (α t).1
    theorem ext1 (G) (α : G - u ≃g G - u') (hα : ∀ t, G.Adj u t.1 ↔ G.Adj u' (α t).1) :
        ∃ φ : G ≃g G, φ u = u' ∧ ∀ t, φ t.1 = (α t).1
    theorem cardIso_ext_or_moves [Fintype V] (G) (α : G - u ≃g G - u') :
        (∃ φ : G ≃g G, φ u = u' ∧ ∀ t, φ t.1 = (α t).1) ∨
        (∃ x, G.Adj u x.1 ∧ ¬ G.Adj u' (α x).1)

The last one (finite; uses the checked card edge count for `deg u = deg u'`) says: the leaf's
`∃ u u' α x, G.Adj u x ∧ ¬ G.Adj u' (α x)` conjunct is exactly "some card isomorphism is not
induced by an automorphism of `G`".

## Part B: under `CardAutPres`

    theorem cardAut_extends (h : CardAutPres G) (a) (ψ : G - a ≃g G - a) :
        ∃ φ : G ≃g G, φ a = a ∧ ∀ t, φ t.1 = (ψ t).1            -- Aut(G - a) = Aut(G)_a
    theorem cardIsoMoves_iff_pseudo (G) (hP : CardAutPres G) (u u') :
        CardIsoMoves G u u' ↔ (Nonempty (G - u ≃g G - u') ∧ ∀ φ : G ≃g G, φ u ≠ u')
    theorem stab_pair (hP : CardAutPres G) (huv : u ≠ v) (h : G - {u,v} ≃g G - {u,v}) :
        (∀ x, G.Adj v (h x).1 ↔ G.Adj v x.1) ↔ (∀ x, G.Adj u (h x).1 ↔ G.Adj u x.1)
    theorem twoCardAut_extends (hP : CardAutPres G) (huv : u ≠ v) (g : G - {u,v} ≃g G - {u,v})
        (hv : ∀ x, G.Adj v (g x).1 ↔ G.Adj v x.1) :
        ∃ φ : G ≃g G, φ u = u ∧ φ v = v ∧ ∀ x, φ x.1 = (g x).1
    theorem twoCardAt_iff_ext (G) (hP : CardAutPres G) (u v) : TwoCardAt G u v ↔ TwoCardExt G u v

`TwoCardExt G u v`: `u ≠ v`, the 2-card is unique, and every automorphism of `G - {u,v}` maps
`N(u)` into `N(u)`. So the double-coset condition of `two_card_narrow` collapses: the two
stabilisers coincide and both equal the restriction of `Aut(G)_{u,v}`.

## Part C: the leaf

    theorem leaf_noCfg0_twoCard (G) (h : LeafPred n G) (h0 : NoCfg0 G) (u v) (huv : u ≠ v) :
        (∃ T : Finset (Fin n), Nonempty (G - {u,v} ≃g G.induce T) ∧ (T : Set _) ≠ {u,v}ᶜ) ∨
        (∃ g : G - {u,v} ≃g G - {u,v},
          (∃ x, G.Adj u x.1 ∧ ¬ G.Adj u (g x).1) ∧ (∃ x, G.Adj v x.1 ∧ ¬ G.Adj v (g x).1))
    theorem cfg1_of_twoCard_aut (G) (huv : u ≠ v) (g) (x) (hx : G.Adj u x.1)
        (hnx : ¬ G.Adj u (g x).1) : Cfg1 G v u x.1 (g x).1
    theorem leaf_noCfg0_levels (G) (h : LeafPred n G) (h0 : NoCfg0 G) (u) : ∃ j, (...) ∧ (...)
    theorem leaf_nearReg_ext, leaf_nearReg_orbits, leaf_walkLin_ext      -- NoCfg0 NOT used
    theorem leaf_two_level (G) (h : LeafPred n G) (h0 : NoCfg0 G) (h1 : NoCfg1 G) (u v)
        (huv : u ≠ v) : ∃ T : Finset (Fin n), Nonempty (G - {u,v} ≃g G.induce T) ∧ (T : Set _) ≠ {u,v}ᶜ
    theorem two_level_aut_extends (G) (h0 : NoCfg0 G) (h1 : NoCfg1 G) (huv : u ≠ v) (g) :
        ∃ φ : G ≃g G, φ u = u ∧ φ v = v ∧ ∀ x, φ x.1 = (g x).1
    theorem leaf_two_level_counts (G) (h : LeafPred n G) (h0 : NoCfg0 G) (h1 : NoCfg1 G) :
        (∀ u v, u ≠ v → OutWin G u v → (S2set G u v).ncard ≤ (S1set G u v).ncard) ∧
        (∀ u v w, u ≠ v → u ≠ w → v ≠ w → (T2set G u v w).ncard ≤ (T1set G u v w).ncard)

- `Cfg1 G v a b c` is `Cfg0` of the card `G - v` at apex `a`, written inside `G`
  (`G - {v,a,b} ≃ G - {v,a,c}`, `a ~ b`, `a ≁ c`, all four distinct); `NoCfg1 G` = none exists.
- `leaf_noCfg0_twoCard`: for every pair, the 2-card is repeated, or one automorphism of it moves
  both `N(u)` and `N(v)`; the latter is a `Cfg0` of the card `G - v` with apex `u`.
- `leaf_noCfg0_levels`: `¬half_pure` with `disjoint_of_no_cfg0`: at every `u` one level `j`, an
  adjacent pair `{u,y}` (`deg y = j+1`) and a non-adjacent pair `{u,y}` (`deg y = j`), each with
  an impure coincidence to a DISJOINT pair `{x',y'}`, `deg x' = deg u`, `deg y'` = `j` resp. `j+1`.
- `leaf_nearReg_ext`, `leaf_walkLin_ext`: on the whole leaf (no `NoCfg0`), near-regular with
  card-homogeneous classes forces every card isomorphism to be induced by `Aut G` (degree
  classes are orbits); walk-linear with `A - deg u'` a non-eigenvalue forces the same for card
  isomorphisms into `G - u'`. `NoCfg0` adds nothing to these two clauses beyond the case
  `u = u'`.
- `leaf_not_tplus`, `leaf_not_w3`: projection pins of the leaf's T+ and W3 clauses against the
  r45 pieces (type-checked projections `h.1.1.1.1.2.1`, `h.1.1.1.2`).

## Exact blocker (STATEMENT ONLY, compiled defs)

    def LeafNoCfg0Empty : Prop :=
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → LeafPred n G → NoCfg0 G → False
    def LeafTwoLevelEmpty : Prop :=
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → LeafPred n G → NoCfg0 G → NoCfg1 G → False

`twoLevel_of_noCfg0 : LeafNoCfg0Empty → LeafTwoLevelEmpty` (trivial weakening; compiled).
Neither Prop is known. Why the attack stalls, clause by clause, under `NoCfg0`:

- `¬two_card`: reads "2-card repeated, or a 2-card automorphism not induced by `Aut(G)_{u,v}`".
  The second alternative is a `Cfg0` one level down (in a card), which `NoCfg0` does not forbid.
- `¬P`, `¬half_pure`: give impure coincidences between disjoint pairs; no clause restricts a
  coincidence between disjoint pairs. One descent step turns it into a `Cfg0` of
  `G - {x, y}` (two levels down), never of `G`.
- `¬T+`, `¬W3` (with `NoCfg1` added): pure counts `|S2| ≤ |S1|`, `|T2| ≤ |T1|` of unexplained
  coincidences; consistent with several pointed classes of equal size inside one 2-card class.
- near-regular, walk-linear, `¬T`: only say certain card isomorphisms are induced by `Aut G`.

Next fully quantified missing lemma (not proved, not known): `LeafTwoLevelEmpty`. A proof needs
a constraint linking an impure coincidence `G - {x,y} ≃ G - {u,v}` between DISJOINT pairs to
`Cfg0`/`Cfg1`; nothing compiled here or in r45/r46 provides one.

## Universality (cannot finish alone)

`extPoint`, `ext1`, `cardAut_extends`, `stab_transfer`, `stab_pair`, `twoCardAut_extends` hold
for infinite graphs (no finiteness hypothesis) and for any symmetric irreflexive binary
structure. The finite steps (`pres_iff_of_cardIso`, `into_iff`, hence `cardIso_ext_or_moves`,
`leaf_noCfg0_twoCard`) use only "an injection of a finite set into itself is onto" and the card
edge count. None of this separates graphs from the settings where reconstruction fails; the
content is structural bookkeeping for the leaf, not a route to the conjecture by itself.

## Vacuity note

No member of `LeafPred` is known (rounds 44-46), so every `LeafPred` theorem here may be
vacuous; that is the open question itself. `NoCfg1` at `n = 4` forces `G` complete or empty
(3 deleted vertices leave single vertices), so the two-level statements carry content only for
larger `n`.
