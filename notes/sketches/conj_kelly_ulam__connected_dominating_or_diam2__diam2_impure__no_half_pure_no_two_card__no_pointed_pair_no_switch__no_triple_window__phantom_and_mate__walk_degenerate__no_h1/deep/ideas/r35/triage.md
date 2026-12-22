# r35 triage (red team): repeated-card ideas i1-i6

Nothing here is checked. Leaf N is still frozen. No idea closes any part of N or names a
mechanism that does. Everything below is a review of local Scratch artifacts plus sketch evidence.

## Reproduction

All six drafts `lean/Recon/Scratch/<N>/ideas_r35_{1..6}.lean` were recompiled with
`cd lean && lake env lean Recon/Scratch/<N>/ideas_r35_<i>.lean`. Each exits 0 and contains
no `sorry`, `axiom` or `native_decide`. Every `#print axioms` lists only propext, Classical.choice
and Quot.sound, or a subset of them. i1-i3 and i5 import only Mathlib and Recon.Basic. i4
imports only Mathlib. i6 also imports `L_kelly_card_edges_add_degree` and `L_kelly_edge_count`,
which are both checked on main. Each file's prose matches what it actually proves, with the
mismatches listed below. In i2 and i1 the `ToeplitzReconstructible` and `OpenOrbitReversal`
lines that `#check` prints are statement elaboration only. i1's `OpenOrbitReversal` does
have a proof (`openOrbitReversal`); i2's `ToeplitzReconstructible` does not.

## Findings (concrete)

1. **One mechanism appears four times.** i1 Idea 1 (`OpenOrbitReversal`), i2 Obl. 1
   (`OneCycleReversal`), i5 Idea 1 (`ReflectionExtends`) and i6 Idea 2 (`FirstReturn`) are the
   same lemma: on the p-cycle of the hole the pattern is Toeplitz, and `adj_comm` makes the
   reversal an automorphism. All four are about Aut(G) only. K never appears and no hypothesis
   of N is used. None has a consumer that reaches G ≅ K. Do not rank any of them.
2. **i4: the claim "the bound 3 cannot be raised to 4" is not what the Lean proves.**
   `TwoRepeatedCardsInsufficient` states only card isomorphisms and degree multisets. It has no
   alignment, no `JAut`, no hole-swapping α, β and no orbit count. The hand fit to
   `SmallOrbitGluing` holds only with the roles **swapped**, (x, y) := (5, 4). pend 1 and pend 2
   agree off vertex 5, not off vertex 4. With that swap, α = rotation by 1 and β = rotation by 2
   on C4 satisfy every hypothesis except the orbit bound, the orbit is {0},{1},{2},{3}, and
   `pend_not_iso` holds. I checked this by hand. It is not compiled.
3. **i1 Idea 2: the Stockmeyer failure step is not established.** The proof of
   `RepeatedCardGluing` transfers to tournaments once the score at x is given. The argument
   that the deck does not give the score compares only total arc counts (every card has
   C(n-1, 2) arcs). Other Kelly counts are not considered, so that claim is UNVERIFIED. The only
   failure point actually shown is getting the intertwining triple (θ, θ', ρ), which is closed
   item 1. Under the brief this idea has not named an exact failing step.
4. **i3 Obl. 1: vacuity is open, so the 10% odds are unsupported.** `OnePartialMap` with a
   non-twin repeated pair has no witness on any graph with n ≤ 7. The search is exhaustive:
   `redteam_r35_triage.py`, mode `onepartial`, 1249 graphs. There is a structural reason: every
   F - b must be asymmetric and F - b ≅ F - c only for {a, y}, so F - b needs at least 6
   vertices and n ≥ 8. Satisfiability for n ≥ 8 has not been tested. No graph in N has been
   shown to satisfy it.
5. **i2 Obl. 2 and i5 Idea 2 are the same statement.** A single n-cycle filled card map is
   the same thing as a Toeplitz order. The statement is a new root, needs fidelity review and
   approval, and has no mechanism for K: K's filled map has uncontrolled cycle type. Its overlap
   with N is unknown. Rejected.
6. **i6 Idea 1 rejects itself, correctly.** `supply_iff_iso` (compiled) shows that the
   transport supply is equivalent to G ≅ K.
7. **i4 `SmallOrbitGluing`: the orbit-3 branch is inhabited, but not inside N as far as
   anyone knows.** The search (mode `smallorbit`) finds a witness at n = 5, graph6 `DOC`
   (edges 02 and 34, x = 0, y = 3, orbit {1},{2},{4}). That graph is disconnected, so it is not
   in N. Whether N allows hole-swapping maps with an orbit of at most 3 is undecided.

Witness file: `notes/sketches/<N>/deep/ideas/r35/redteam_r35_triage.py` (claim(G); mode set by
`R35_MODE`). Fidelity: CardPerm, OnePartialMap, JAut and Tr are transcribed literally on labels.
N's hypotheses are **not** encoded, so neither run says anything about N itself.

## Ranked typed obligations (for the user to select; no deep work launched)

None of these closes part of N. Ranks 1 and 2 are plumbing or tools. Rank 3 has content but
low odds.

### 1. `repeated_card_double_coset` (i3 Obl. 2)

Exact Prop: `RepeatedCardDoubleCoset` in `ideas_r35_3.lean`, lines 131-142. `CardPerm` must be
inlined for submission. Only the statement has been compiled.

- Deps: Mathlib and Recon.Basic. It can reuse the compiled Scratch helper `eq_of_agree_off_pair`
  from the same file. No checked dependency is needed.
- Hand check: form 1 holds, with iso t on F and x ↦ x, and the edge count settles the xy bit.
  Brute force over all graphs with n ≤ 5 (scratch `dc.py`) found 0 failures in 635,136
  instances of each form. That is evidence, not proof.
- Consumer: `RepeatedCardGluing` (i1), `RepeatedCardGlue` (i3) and the orbit-3 branch of
  `SmallOrbitGluing` (i4) should follow from it. What remains open is the selection problem:
  putting q into Aut(F)·p·Aut(F), or into the class of its inverse, using deck data. Doing that
  from separate card maps is closed item 1.
- Odds: compiles about 80%. Closes part of N about 0% on its own.

### 2. `repeated_card_align` (bridge from `Recon.Hypomorphic`)

```
∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K → ∀ x y : Fin n, x ≠ y →
  Nonempty (Recon.card G x ≃g Recon.card G y) →
  ∃ (K' : SimpleGraph (Fin n)) (y' : Fin n) (p q : Equiv.Perm (Fin n)),
    Nonempty (K ≃g K') ∧ y' ≠ x ∧ (∀ u v, u ≠ x → v ≠ x → (K'.Adj u v ↔ G.Adj u v)) ∧
    p x = y ∧ (∀ u v, u ≠ x → v ≠ x → (G.Adj (p u) (p v) ↔ G.Adj u v)) ∧
    q x = y' ∧ (∀ u v, u ≠ x → v ≠ x → (K'.Adj (q u) (q v) ↔ K'.Adj u v)) ∧
    G.edgeSet.ncard = K'.edgeSet.ncard
```
Not compiled.

- Deps: `L_kelly_edge_count` (checked) and the Scratch helper `exists_fill` (i5, compiled).
- Proof sketch: pull K back along the filled map of the card isomorphism G - x ≅ K - σx. Then
  y' is the image of σy. Its card is ≅ G - y ≅ G - x.
- Consumer: rank 1 and its corollaries become statements about hypomorphs. This is pure
  plumbing. It gives neither the K-side non-twin property nor the double-coset relation.
- Odds: compiles about 85%. Closes part of N: 0%.

### 3. `repeated_card_nontwin_transfer` (i3's next lemma)

```
∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K → ∀ x y : Fin n, x ≠ y →
  Nonempty (Recon.card G x ≃g Recon.card G y) → (∃ w, w ≠ x ∧ w ≠ y ∧ ¬ (G.Adj x w ↔ G.Adj y w)) →
  ∃ x' y' : Fin n, x' ≠ y' ∧ Nonempty (Recon.card K x' ≃g Recon.card G x) ∧
    Nonempty (Recon.card K y' ≃g Recon.card G x) ∧ ∃ w, w ≠ x' ∧ w ≠ y' ∧ ¬ (K.Adj x' w ↔ K.Adj y' w)
```
Not compiled.

- Deps: none identified. Twin pairs are not a Kelly count, and no mechanism is known.
- Small-n testing is pointless here: the statement follows from G ≅ K, so it holds for
  n ≤ 13 (McKay).
- Consumer: the non-twin hypothesis of i3's `RepeatedCardGlue`, which is itself possibly
  vacuous (finding 4).
- Odds: compiles about 15%. Closes part of N under 1%.

## Rejected

- i1 Idea 1, i2 Obl. 1, i5 Idea 1, i6 Idea 2: duplicates, about G only (finding 1).
- i1 Idea 2: its use needs closed item 1, and its Stockmeyer step is unverified (finding 3).
- i2 Obl. 2 and i5 Idea 2: an unapproved new root with no K mechanism (finding 5).
- i6 Idea 1: equivalent to the target (finding 6).
- A contradiction route through N's last clause, showing that the reversal involution is
  integral-H1 antisymmetric: this would need every reversal-invariant vector to lie in the
  span of walks and degree classes. Nothing forces that, and i1 says as much.

## Precise blocker

No statement weaker than G ≅ K ties a card map of G to K beyond the aligned double-coset
criterion of rank 1. The missing step is a deck-based reason why K's card map q lies in
Aut(F)·p·Aut(F), or in the class of its inverse. Every route to it seen so far is closed item 1.
