# Review of r54 `depth` (red team, independent)

Scope: `lean/Recon/Scratch/r54_depth/depth.lean` (and `depth_probe.lean`), `handoff.md`,
`witness_depth.py`/`.log`. **Nothing here is checked.** This is a Scratch draft plus scripts. A
review that finds no flaw is a development handoff, not acceptance.

## 1. Compilation and provenance: PASS

- Recompiled with `cd lean && borg schedule run --label r54rev -- lake env lean
  Recon/Scratch/r54_depth/depth.lean`: exit 0, no diagnostics (J1233, 12.8 s).
- `depth_probe.lean` is `depth.lean` plus `#print axioms`/`#check` lines only (diffed). It also
  compiles (J1234). All 19 printed theorems depend only on `propext, Classical.choice,
  Quot.sound`.
- No `sorry`, `admit`, `axiom` or `native_decide`. `DeckSeparationTarget`, `TutteCharpolyTarget`
  and `BlindWitnessTarget` are `def ... : Prop` and are never asserted.
- `depth.lean` is byte-identical to the archive `depth.lean.txt` (sha256 `7b7bc59f…840b`).
- Lines 1–506 versus `Scratch/r53_twist/twist.lean` (which is byte-identical to the archived
  `twist/twist.lean.txt`): identical after `R53Twist → R54Depth`, apart from the module
  docstring header (lines 5–7, comment only) and the closing `end` moving to the end of the
  file. "Verbatim, namespace renamed" holds up to the comment edit.
- Imports are `Mathlib` and `Recon.Basic` only. Nothing is circular, and no checked or ledger
  result is assumed.

## 2. Soundness and fidelity of the new statements

All of these are kernel-checked locally, so the question is only what they say.

- **`blind_depth`: faithful.** It has the hypotheses of `blind` and
  `∀ x ∈ S, s x = x ∨ s x = τ x ∨ (τ x ∈ S ∧ s x ∈ S)`. The conclusion is
  `charpoly(A'[Sᶜ]) = charpoly((A∘s)[Sᶜ])`. It holds over any commutative ring with ⅟2. It never
  uses symmetry of `A`, as claimed (digraph-valid).
- **`twist_depth`: faithful.** For `tw G τ Q` with `Adm`, the conclusion is
  `charpoly(G^Q − S) = charpoly(G − s(S))`, stated on `induce (↑S)ᶜ` (card-style). The
  `induce_charpoly` bridge is sound.
- **`twist_depth_fix`: faithful.** Under `PtGood` the image `s S = S` (`image_eq_self`), which
  gives the same-set form.
- **"τ-closedness unnecessary": correct.** `PtGood` allows `x ∈ S` with `s x = x` and
  `τ x ∉ S`, and the theorem still holds.
- **"Sharp": two different things.**
  - As a hypothesis of *this proof method*, `OrbGood` is exactly right. Together with the
    automatic s⁻¹-closure (`good_symm`, from finiteness), it is the condition under which
    `Ũ = f + W e` is block-diagonal for `S ⊔ Sᶜ`. Row `x` of `Ũ` is a unit vector iff
    `s x ∈ {x, τx}`, and otherwise its support is `{x, τx, sx, τsx}`.
  - As a condition for the conclusion, it is **not** shown to be sharp. Only witness evidence
    supports it (`Unc d` = pointwise-different sets on one graph, d ≤ 3). The handoff says this
    correctly in "Not compiled, 2".
- **`specDeck`: faithful.** It is `Multiset.map (S ↦ charpoly (H.induce (↑S)ᶜ).adjMatrix ℚ)`
  over `(univ.powersetCard d).val`, the multiset of charpolys of `G − S` over `|S| = d`. It
  depends only on `H`, since the decidability instances are propositionally irrelevant for
  `charpoly`.
- **Deck-recoverability (not compiled; the handoff flags it).**
  - For `1 ≤ d`, each `(n−d)`-set lies in exactly `d` cards. The multiset of induced
    `(n−d)`-subgraphs is therefore `(1/d)·Σ_v` (same multiset in `G − v`), which is Kelly's
    lemma for induced subgraphs. So `specDeck · d` is a deck invariant.
  - `d = 0` needs Tutte (UNVERIFIED here).
  - Edge case `d > n`: both sides are empty.
- **`specDeck_eq_of_orbCovered`: sound, and the proof is a nice construction.**
  - `sel S := ε (Adm ∧ OrbGood · S)`. The predicate is invariant under the flip
    (`orbGood_image_flip_iff`), so `sel (Φ S) = sel S`.
  - It follows that `Φ S := S.image (flipτ τ (sel S))` is an involution of the d-sets.
  - `image_eq_image_flip` turns `twist_depth` into `charpoly(K − S) = charpoly(G − Φ S)`.
  - No hidden hypothesis appears; the `#check` output matches the prose.
- **`orbUnc_nonempty_of_specDeck_ne`: the correct contrapositive.**
- **`mem_orbUnc_iff`, `orbUnc_of_no_adm`, `covered_empty_iff`, `orbUnc_subset_unc`:
  correct.** They are definitional or trivial.
- **`Adm` versus the script.**
  - `Adm` imposes no constraint on `s` restricted to `Fix(τ)`. When `x` or `y` is τ-fixed, both
    sides of `hσ` are 0, and `s` maps `Fix τ` to itself. So `Adm` is (admissible part on moved
    orbits) × `Sym(Fix τ)`.
  - Replacing `s` on `Fix τ` by the identity keeps it admissible, and it only makes `OrbGood`
    easier. So the script's restriction to "identity on τ-fixed points" is lossless for
    coverage, as claimed.
  - The script enumerates lifts of `Aut(M_τ)`. That is complete, because `Adm` forces `s` to
    permute the τ-orbits and to preserve the support of the antisymmetric part.
- **`DeckSeparationTarget` (def only).** Its H1 and non-cut clauses match `BlindWitnessTarget`.
  `Mg` lives on representatives (`i < τ i`), so the cut condition is the intended one. Its
  truth is unknown, as stated.

No vacuity: `Adm` is non-empty on the witness (48 elements), and `hQ` holds there.

## 3. Witness: CONFIRMED

- `python3 -I witness_depth.py`, run from an empty directory, reproduces `witness_depth.log`
  byte for byte (9.2 s).
- `OrbUnc 0, 1, 2 = ∅` and `OrbUnc 3` = the 64 R-layer transversals.
- The decks agree at depth ≤ 2. At depth 3 they differ, and the multisets agree on the
  OrbCovered triples alone, so the difference sits on the transversals (0 of 64 polynomials in
  common there).
- Graph6 alignment, checked independently (`review_g6check.py`):
  - τ = x xor 1 (x < 18) is an automorphism of the decoded G;
  - the decoded K equals `tw(decoded G)` with `Q = {s(0,2), s(0,4)}`;
  - `Q ⊆ M_τ`;
  - there are 0 isomorphic card pairs.
  The round-53 labelling defect is fixed.
- **Wording issue (not a flaw in any statement).** "The sum of the charpolys over the 64
  transversals is equal, so no linear statistic separates" is automatic, and it is not
  evidence of anything:
  - By Jacobi's formula, `Σ_{|S|=d} φ(G − S) = φ^{(d)}(G)/d!` (standard; Cvetković–Doob–Sachs,
    citation not re-checked).
  - So the full depth-d sums agree for every cospectral pair, which `twist_blind` already
    gives.
  - The sums over covered sets agree by the bijection Φ, and subtracting gives the
    transversal sums.
  - "Linear" must also mean linear in the coefficients. Σ f(charpoly) for arbitrary `f`
    determines the multiset.

## 4. General ℓ, and the stop-rule verdict

**The general-ℓ covering sketch holds up and sharpens.**
- My own code (`review_necklace_cov.py`, independent of `witness_depth.py`) solves the lift
  bits over GF(2) by BFS and verifies `hσ` in full. It covers ℓ = 3, 4, 5 and every d ≤ ℓ
  (d ≤ 4 for ℓ = 3).
- Results:
  - `OrbUnc d = ∅` for `d < ℓ`;
  - `|OrbUnc ℓ| = 4^ℓ` (64, 256, 1024);
  - in every computed case, **`OrbUnc d = {S : |S| = d, every layer R_v ∪ R'_v meets S in 1–3
    vertices}`** (e.g. 864 sets at ℓ = 3, d = 4).
- Paper reason, which I find convincing:
  - A single gadget swap at v is admissible; its sign change is a coboundary, absorbed by
    switching bits.
  - Its only non-fixed, non-flipped vertices are layer v, on which ⟨τ, s⟩ is transitive.
  - Any other admissible s needs an odd number of swaps or a rotation, so it is no better.
- `Adm` depends only on the antisymmetric part, and decorations by complete joins and fixed
  vertices contribute zero to it. So the covering pattern is independent of the decoration.
- `review_h1_check.py` confirms H1 (mod-p rank = number of orbits, so the ℚ-rank is too) for
  ℓ = 3–6 and seeds 0–2. The profile is therefore populated for every ℓ tested.
- This is still a sketch for general ℓ, not a compiled statement.

**"No bounded-depth spectral invariant can serve ML on this profile": justified only in a
narrower form.** What is supported (compiled theorem + sketch above + H1 data) is:
- For every D there are H1, non-cut necklace pairs (ℓ > D) with
  `specDeck (tw G τ Q) d = specDeck G d` for all `d ≤ D`.
- That is, the *flat adjacency-charpoly deck* is blind at bounded depth.

The claim is not justified as stated for:
- (a) **Nested or joint spectral decks.** One example is the multiset over v of
  `specDeck (G − v) (d−1)`, which is deck-recoverable and finer than `specDeck G d`. Φ is a
  bijection of d-sets, not of flags, so the compiled theorem does not cover these. A
  flag-compatible selection probably exists (choose `s v = v` via the second lift), but it
  is not shown.
- (b) **The generalized spectrum `A + cI + tJ` at deck level.** It holds pointwise
  (`twist_depth_shift`). The same Φ would work, but that is not compiled.
- (c) **Laplacian-type spectra.** The degree diagonal needs `deg (s x) = deg x`, which `Adm`
  does not give.

The handoff's wording should say "flat adjacency spectral deck". Also, "bounded depth" is not
a natural restriction for reconstruction, because every depth `1 ≤ d ≤ n−1` is deck data. The
dead end excludes uniform-depth spectral arguments, not spectral arguments.

**Stop verdict: AGREE (no reduction of ML), with a wording correction.**
- Generic case: `orbUnc_of_no_adm` makes the criterion void. That is correct, and it is the
  generic situation: with `Aut(M_τ)` trivial, the only candidates are flips, which need `Q` to
  be a cut (sketch, standard switching argument).
- Necklace, `d < ℓ`: empty, so no separation is possible there.
- Necklace, `d ≥ ℓ`: neither empty nor everything.
  - The residual `DeckSeparationTarget` at `d = ℓ` is **not a restatement** of ML. It is a
    strictly stronger, unproven sufficient condition: it asks for a specific spectral datum to
    differ, while ML only needs non-hypomorphism.
  - It has no mechanism and no consumer, so it reduces nothing.
  - "Restatement-level" should read "unmotivated strengthening". The dead-line conclusion is
    the same.

**Worth keeping (as Scratch archive or a dead-end record, not as gate targets now).**
- `blind_depth` and `specDeck_eq_of_orbCovered`: a clean, digraph-valid blindness theorem with
  a reusable epsilon-involution bijection.
- The exact description of `OrbUnc` on the necklace, which is a short paper lemma and would be
  a natural Lean statement if the line reopens.

No ledger step consumes them. Gating them now would add checked library weight with no
downstream use.

## Files

- `notes/sketches/r53_core/depth/review_necklace_cov.py`: independent `Adm`/`OrbUnc`
  enumeration for ℓ = 3, 4, 5.
- `notes/sketches/r53_core/depth/review_h1_check.py`: H1 rank for ℓ = 3–6, seeds 0–2.
- `notes/sketches/r53_core/depth/review_g6check.py`: graph6 alignment check.
