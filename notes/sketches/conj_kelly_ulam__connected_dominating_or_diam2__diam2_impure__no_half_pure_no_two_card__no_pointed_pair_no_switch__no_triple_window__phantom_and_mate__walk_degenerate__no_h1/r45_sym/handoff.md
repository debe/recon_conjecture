# Round 45 handoff: SYM (automorphism-explained 2-card coincidences ⇒ T+ / W3)

Status: **compiler artifact only. Nothing here is checked, nothing was submitted** (no desk,
gate, git or borg write). All theorems below compile locally; that is not a ledger fact.

- Draft: `lean/Recon/Scratch/<D-noH1 id>/r45_sym.lean` (780 lines; Scratch is gitignored).
  Archive copies here: `r45_sym.lean.txt` (assembled file), `r45_sym_body.lean.txt`
  (hand-written part), `gen45.py` (pastes the three predicates verbatim from the trusted
  statement files in front of the body), `compile.out`.
- Compile: `cd lean && lake env lean Recon/Scratch/<D-noH1 id>/r45_sym.lean`
  → exit 0, no error, no warning, no placeholder; output = 14 `#print axioms` lines, each
  `[propext, Classical.choice, Quot.sound]` (one is `[propext, Quot.sound]`).
- Imports: `Mathlib`, the three statement modules (leaf D-noH1, `…__pointed_triple_window`,
  `…__pointed_pair_asymmetric`, all `diam2_impure`), and the checked
  `Recon.Checked.L_conj_kelly_ulam__connected_dominating_or_diam2__pure_degree_class`
  (status checked; used: `bit_law`, `ncard_iso`, `card_add_deg`, `restrictIso`).
- Fidelity pins (in the file): `S_<leaf> = ClassReconstructible LeafPred`,
  `S_<W3> = ClassReconstructible W3Pred`, `S_<T+> = ClassReconstructible TPlusPred`, all by
  `rfl`; `leaf_not_tplus := h.1.1.1.1.2.1`, `leaf_not_w3 := h.1.1.1.2`,
  ¬P clause `= h.1.1.1.1.1.2.2.2.1`.

## 1. Outcome in one paragraph

SYM in the first form ("all 2-card isomorphisms induced by automorphisms ⇒ W3 or T+") is
**false as stated**; the obstruction is the degree window, exactly as suspected. The true
version needs one extra condition per witness: the ordered pair `(u, v)` is *out of window*
(`OutWin`, which is literally T+ condition (i) and the complement of the W3 window at `x := u`),
**or** an automorphism of `G` swaps `u, v` and fixes `w` (`Swap3`, W3 only). With that
condition SYM compiles, under hypotheses much weaker than "induced". Under the strong global
hypothesis the condition is also necessary (`w3_iff_of_induced`, `tplus_iff_of_induced`).
Non-regular graphs always have an out-of-window pair, so for non-regular `G` the first form
is true (`SYM`). Leaf members are non-regular (`leaf_nonregular`), so the contrapositive
applies to every member (`leaf_unexplained`, `leaf_unexplained_card`).

## 2. Definitions (all over the repo's Lean vocabulary, local at a target pair)

```lean
def OutWin (G) (u v) : Prop :=          -- deg u ∉ {deg v − [u~v], deg v − [u~v] + 1}
  (G.Adj u v → deg u + 1 ≠ deg v ∧ deg u ≠ deg v) ∧ (¬ G.Adj u v → deg u ≠ deg v ∧ deg u ≠ deg v + 1)
def Induced2 (G) (u v) : Prop :=        -- STRONG: induced by
  ∀ x y, x ≠ y → ∀ e : G.induce {x, y}ᶜ ≃g G.induce {u, v}ᶜ, ∃ φ : G ≃g G, ∀ t, φ t.1 = (e t).1
def Matched2 (G) (u v) : Prop :=        -- WEAK (T+): matched by
  ∀ x y, x ≠ y → Nonempty (G.induce {x, y}ᶜ ≃g G.induce {u, v}ᶜ) →
    ∃ φ : G ≃g G, (φ x = u ∧ φ y = v) ∨ (φ x = v ∧ φ y = u)
def DegStable2 (G) (u v) : Prop :=      -- Aut(G − {u,v}) preserves G-degrees
  ∀ g : G.induce {u, v}ᶜ ≃g G.induce {u, v}ᶜ, ∀ t, deg (g t).1 = deg t.1
def Matched3 (G) (u v w) : Prop :=      -- WEAK (W3): marked coincidences matched by
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (∃ e : G.induce {x, y}ᶜ ≃g G.induce {u, v}ᶜ, ∀ t, t.1 = z → (e t).1 = w) →
    ∃ φ : G ≃g G, φ z = w ∧ ((φ x = u ∧ φ y = v) ∨ (φ x = v ∧ φ y = u))
def DegStable3 (G) (u v w) : Prop :=    -- Aut(G − {u,v}) fixing w preserves G-degrees
def Swap3 (G) (u v w) : Prop := ∃ σ : G ≃g G, σ u = v ∧ σ v = u ∧ σ w = w
```
(`deg a` abbreviates `(G.neighborSet a).ncard`; the file has the full text.)
`S1set`, `S2set`, `K2`, `T1set`, `T2set`, `K3` are the verbatim pieces of the two predicates,
pinned by `tplus_iff_pieces` and `w3_iff_pieces` (`Iff.rfl`).

## 3. What compiles (complete proofs, no placeholder)

Hierarchy of hypotheses, strongest first:
`Induced2` ⇒ `Matched2 ∧ DegStable2` and `Matched3 ∧ DegStable3` (`matched2_of_induced`,
`degStable2_of_induced`, `matched3_of_induced`, `degStable3_of_induced`) ⇒ empty exceptional
set + (iii)/(K) (`S1set_empty_of_matched`, inside `w3_of_matched`) ⇒ predicate.

| Theorem | Statement |
|---|---|
| `tplus_of_matched` | `u ≠ v → OutWin G u v → Matched2 G u v → DegStable2 G u v → TPlusPred n G` |
| `w3_of_matched` | `u,v,w` distinct `→ (OutWin G u v ∨ Swap3 G u v w) → Matched3 G u v w → DegStable3 G u v w → W3Pred n G` |
| `tplus_of_pieces`, `w3_of_pieces` | weakest, card-level form: `S1set = ∅ ∧ K2` (plus `OutWin`) resp. `T1set = ∅ ∧ K3` give the predicate; no automorphism of `G` mentioned |
| `exists_outWin` | `deg a ≠ deg b → ∃ u v, u ≠ v ∧ OutWin G u v` |
| `SYM` | `3 ≤ n → (∃ a b, deg a ≠ deg b) → (∀ u v, u ≠ v → Induced2 G u v) → TPlusPred n G ∧ W3Pred n G` |
| `w3_iff_of_induced` | `(∀ a b, a ≠ b → Induced2 G a b) → (W3Pred n G ↔ ∃ u v w distinct, OutWin G u v ∨ Swap3 G u v w)` |
| `tplus_iff_of_induced` | same hypothesis `→ (TPlusPred n G ↔ ∃ u v, u ≠ v ∧ OutWin G u v)` |
| `not_w3_of_window_noswap` | no symmetry hypothesis: every triple in window with `NoSwapCard` ⇒ `T2 ⊆ T1` everywhere ⇒ `¬ W3Pred n G` |
| `sym_fails_regular_noswap` | regular `∧` all 2-card isos induced `∧` no `Swap3` triple `→ ¬ TPlusPred n G ∧ ¬ W3Pred n G` |
| `leaf_nonregular` | `3 ≤ n → LeafPred n G → ∃ a b, deg a ≠ deg b` (¬P clause + checked 2-card edge count) |
| `leaf_unexplained` | contrapositive, automorphism level (below) |
| `leaf_unexplained_card` | contrapositive, card level (below) |
| `leaf_unmatched_coincidence` | baseline from ¬P alone (below) |

Helper worth reusing: `ext_pointed` (twin argument: under `Induced2 G b d`, a pointed card
isomorphism `(G − a; c) ≃ (G − b; d)` agrees off `{a, c}` with an automorphism `a ↦ b, c ↦ d`),
`twin_swap`, `isoSet`/`isoCard`/`isoPair`, `restrict2`, `deg_aut`.

## 4. Contrapositive on D-noH1 (deliverable 3)

```lean
theorem leaf_unexplained (hn : 3 ≤ n) (G) (h : LeafPred n G) :
    (∃ u v, u ≠ v ∧ OutWin G u v) ∧
    (∀ u v, u ≠ v → OutWin G u v → ¬ (Matched2 G u v ∧ DegStable2 G u v)) ∧
    (∀ u v w, u ≠ v → u ≠ w → v ≠ w → (OutWin G u v ∨ Swap3 G u v w) →
      ¬ (Matched3 G u v w ∧ DegStable3 G u v w)) ∧
    (∀ u v, u ≠ v → OutWin G u v → ∃ x y, x ≠ y ∧
      ∃ e : G.induce {x, y}ᶜ ≃g G.induce {u, v}ᶜ, ¬ ∃ φ : G ≃g G, ∀ t, φ t.1 = (e t).1)

theorem leaf_unexplained_card (G) (h : LeafPred n G) :
    (∀ u v w, u ≠ v → u ≠ w → v ≠ w → (T1set G u v w).Nonempty ∨ ¬ K3 G u v w) ∧
    (∀ u v, u ≠ v → OutWin G u v → (S1set G u v).Nonempty ∨ ¬ K2 G u v)
```
Reading: a member has an out-of-window pair, and at **every** out-of-window pair `(u, v)` either
some pair with `G − {x,y} ≅ G − {u,v}` lies outside the `Aut G`-orbit of `{u, v}`, or an
automorphism of `G − {u,v}` moves a `G`-degree; and at **every** distinct triple the W3
exceptional set is non-empty or (K) fails.

Honesty note: the *global* contrapositive ("some 2-card coincidence is not explained by an
automorphism") needs no SYM. `leaf_unmatched_coincidence` gets it from the ¬P clause alone, in
the strongest sense (two pairs with isomorphic 2-cards, one adjacent and one not, so in
different `Aut G`-orbits), in every degree class. What SYM adds is the localisation at every
out-of-window pair and every triple.

## 5. Why the first form is false (deliverable 4; no enumeration)

Structure: a **regular** graph in which every 2-card isomorphism is induced by an automorphism
and **no automorphism swaps two vertices while fixing a third** (for instance `|Aut G|` odd, in
particular asymmetric). Then:
- T+ is impossible: regularity puts every pair in the window (`not_tplus_of_regular`); the
  strict `<` is not the issue, condition (i) is.
- W3: every `(x,y,z) ∈ T2(u,v,w)` has `deg x = deg u` in the window and is not swap-explained,
  so `T2 ⊆ T1` and `|T1| < |T2|` fails at every triple (`not_w3_of_window_noswap`; the passage
  from "no automorphism swap" to "no card-level swap" is `noSwapCard_of_induced`).

Both are compiled as `sym_fails_regular_noswap`. **Existence of an instance is not established
here** (UNVERIFIED). Consistent evidence only: round 44 `check_frucht.out` reports the Frucht
graph (cubic, `|Aut| = 1`, all 1320 doubly pointed cards pairwise non-isomorphic) outside W3 and
T+; with pairwise non-isomorphic doubly pointed cards `NoSwapCard` holds at every triple, so
`not_w3_of_window_noswap` reproduces that evaluator answer without any symmetry hypothesis.
Whether Frucht satisfies `Induced2` globally was not evaluated.

Corrected form: `w3_of_matched` / `tplus_of_matched` (§3), exact under the strong hypothesis by
`w3_iff_of_induced` / `tplus_iff_of_induced`.

## 6. Caveats

- Non-vacuity of the global strong hypothesis of `SYM` is **not** anchored in Lean. It forces
  every automorphism of every 2-card to extend to `G`, which fails for small graphs (a 2-card
  with 2 vertices always has a swap). The local hypotheses are satisfiable; paper check:
  in `K_{1,3}` with centre `c` and leaf `a`, `OutWin c a` and `Induced2 c a` hold.
- `Matched2`/`Matched3` are sufficient, not necessary: the predicates only need card-level
  explanations (`tplus_of_pieces`, `w3_of_pieces`), and pointed card equivalence is weaker than
  an automorphism (pseudo-similar vertices). The exact "as weak as needed" statement is the
  card-level one.
- The W3 window is tested on `x` against `v`; `OutWin` is that window at `x := u`. Nothing here
  uses the diameter-2 clauses; the same file works verbatim for the `dominating_edge_impure`
  twin leaf if its three predicates are pasted instead (not done).

## 7. Next obligation

Consumer: the D-noH1 leaf. SYM yields no new reconstructible class in the out-of-window case
(it lands inside checked T+ / W3); it is an exclusion criterion for members. The one place
where a fully automorphism-explained 2-card is **not** covered by T+ or W3 is the in-window,
no-swap case. Candidate statement (compiled as a `def`, statement only, status unknown, not a
claim):

```lean
def CandInWindowInduced : Prop :=
  Recon.ClassReconstructible (fun n G => ∃ u v : Fin n, u ≠ v ∧ ¬ OutWin G u v ∧ Induced2 G u v)
```
Blocker for a direct proof: the pointed-card census cannot orient the pair `{u, v}` by degree
inside the window, and without a swap automorphism the two orientations are not interchangeable
(this is precisely what `sym_fails_regular_noswap` records). A proof needs a different way to
tell `u` from `v` in a reconstruction, or a counting argument on the two orientations.
