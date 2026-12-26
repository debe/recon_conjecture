# r54 `depth`: depth extension of the twist blindness criterion, typed split, stop rule

Status: **sketch + locally compiled Scratch draft. Nothing here is checked.** No ledger step, no
gate run. One explicit witness graph (the round-53 one, n = 21) was examined by a script; no
enumeration over graphs.

## Outcome

1. **Depth extension compiles, and the sharp hypothesis is weaker than "S τ-closed".**
   For an admissible `s` (the hypothesis of `twist_blind`) and a deleted set `S`:
   - `PtGood τ s S := ∀ x ∈ S, s x = x ∨ (τ x ∈ S ∧ s x ∈ S)` gives
     `charpoly(G^Q − S) = charpoly(G − S)`. In particular `s` fixing `S` pointwise suffices;
     **no τ-closedness of `S` is needed** (Fix(s) is automatically τ-closed, a subset of it need not be).
   - `OrbGood τ s S := ∀ x ∈ S, s x = x ∨ s x = τ x ∨ (τ x ∈ S ∧ s x ∈ S)` gives
     `charpoly(G^Q − S) = charpoly(G − s S)`, where `s S` is `S` with some vertices replaced by
     their τ-mates.
   Reason: with `B x y = A (s x) (s y)`, `A' = Ũ B Ũ⁻¹` for `Ũ = f + W⁻¹ e` (`e = ½(1+P)`,
   `f = ½(1−P)`), and row/column `x` of `Ũ` is the unit vector whenever `s x ∈ {x, τ x}`. So `Ũ` is
   block-diagonal for `S ⊔ Sᶜ` and restricts to `Sᶜ`.
2. **Typed split compiles.** If every `d`-set is `OrbCovered`, the depth-`d` spectral decks
   (multisets of charpolys of `G − S`, `|S| = d`) of `G^Q` and `G` agree; contrapositive: a
   depth-`d` spectral separation forces `OrbUnc G τ Q d ≠ ∅`.
3. **Stop rule: triggered** (details below). The uncovered family is a real, non-trivial
   location on the necklace profile, but it gives no reduction of ML.

## Compiled (0 sorry; axioms `propext, Classical.choice, Quot.sound`)

Draft `lean/Recon/Scratch/r54_depth/depth.lean` (1296 lines; lines 1–506 are the round-53 draft
verbatim with the namespace renamed), archived byte-identical as `depth.lean.txt`
(sha256 `7b7bc59f…7840b`). Command and output: `compile.log` (exit 0, no diagnostics; the second
run in the log appends `#print axioms` / `#check` lines).

    cd lean && borg schedule run --label r54 -- lake env lean Recon/Scratch/r54_depth/depth.lean

Namespace `Recon.Scratch.R54Depth`. Imports `Mathlib`, `Recon.Basic` only. Whole proofs compile,
not only statements.

| Name | Content |
|---|---|
| `blind_conj` | second form of the round-53 conjugation: `A' = (f + W' e)(W A W')(f + W e)`, `(f + W e)(f + W' e) = 1` |
| `Ut`, `Ut_apply`, `Ut_row`, `Ut_col`, `Ut_block` | entries of `f + W_ρ e`; unit rows/columns at `ρ x ∈ {x, τ x}`; block-diagonality for `S ⊔ Sᶜ` |
| `good_of`, `moved_image`, `good_symm` | closure of the hypothesis (finiteness gives `s⁻¹`-closure; the user-facing hypothesis mentions only `s`) |
| `blind_depth` | matrices over a commutative ring with 2 invertible, hypotheses of `blind`, `S` with the three-clause condition ⟹ `charpoly(A'[Sᶜ]) = charpoly((A∘s)[Sᶜ])` |
| `charpoly_subm_perm`, `blind_depth_fix` | `(A∘s)[Sᶜ]` is `A[(sS)ᶜ]` reindexed; same-`S` form under the two-clause condition |
| `blind_depth_shift` | the same for `A + c•1 + t•J` (generalized spectrum; complements of `G − S`) |
| `Adm`, `PtGood`, `OrbGood` | defs: admissible `s` (= hypotheses on `s` of `twist_blind`), the two conditions on `S` |
| `induce_charpoly` | card-style bridge: `charpoly((H.induce Sᶜ).adjMatrix ℚ)` = charpoly of the principal submatrix |
| `twist_depth`, `twist_depth_fix`, `twist_depth_shift` | the three results for `tw G τ Q`, stated on `(tw G τ Q).induce (↑S)ᶜ` vs `G.induce (↑(S.image s))ᶜ` / `G.induce (↑S)ᶜ` |
| `Covered`, `OrbCovered`, `Unc`, `OrbUnc`, `specDeck` | defs of the typed split; `specDeck H d` maps `S ↦ charpoly (H.induce (↑S)ᶜ)` over `powersetCard d univ` |
| `mem_unc_of_charpoly_ne` | pointwise: `charpoly(G^Q − S) ≠ charpoly(G − S)` ⟹ `S ∈ Unc G τ Q |S|` |
| `specDeck_eq_of_orbCovered`, `specDeck_eq_of_covered` | every `d`-set (Orb)Covered ⟹ `specDeck (tw G τ Q) d = specDeck G d` |
| `orbUnc_nonempty_of_specDeck_ne` | **typed target**: decks differ at depth `d` ⟹ `(OrbUnc G τ Q d).Nonempty` |
| `mem_orbUnc_iff` | hitting-set form: `S` uncovered iff for every admissible `s` some `x ∈ S` has `s x ∉ {x, τ x}` and `¬(τ x ∈ S ∧ s x ∈ S)` |
| `orbUnc_of_no_adm`, `covered_empty_iff`, `orbUnc_subset_unc` | no admissible `s` ⟹ every set uncovered; `∅` covered iff `Adm` non-empty; `OrbUnc ⊆ Unc` |
| `flipτ`, `orbGood_image_flip_iff`, `image_eq_image_flip` | the deck bijection: `OrbGood` is invariant under τ-flips of `S`, so the choice of `s` can be made constant on flip classes and `S ↦ s S` is an involution of the `d`-sets |

Statement-only (def, **not** a theorem): `DeckSeparationTarget` (under H1, non-cut `Q`, `Adm ≠ ∅`:
some depth-`d` deck differs). Truth unknown. Without H1 it is false (sketch: an undecorated
necklace has an admissible automorphism, so `G^Q ≅ G` with `Q` not a cut).

## Witness (script, one graph; not Lean)

`witness_depth.py`, output `witness_depth.log` (`python3 -I witness_depth.py`, about 9 s).
Same G as round 53, K built from the Lean `tw`. graph6 now in **identity node order**, verified by
decoding (fix of the round-53 labelling defect):
G `TQQ@OgA?OA?OryrtO?Q?A_?P?A@_?WX`brKB`, K `TK`@OgA?OA?OryrtO?Q?A_?P?A@_?WX`brKB`.

- Full admissible set (identity on the τ-fixed points): 48 permutations over 24 of the 48
  automorphisms of M_τ. The inclusion-minimal sets of orbits moved are exactly the three gadget
  layers `{R_v, R'_v}`.
- The compiled statements hold on every covered set at depth ≤ 3 (both forms).
- **The same-set criterion is sharp on the witness:** `{S : charpoly(K−S) ≠ charpoly(G−S)} = Unc d`
  for d = 0, 1, 2, 3 (sizes 0, 0, 24, 336; the review's 24 and 336).
  `Unc 2 = {x in R-layer 0} × {y in A0, R2, R'2}`.
- `OrbUnc d = ∅` for d ≤ 2, and `OrbUnc 3` = the 64 transversals of the three R-layers (one vertex
  from each `R_v ∪ R'_v`). Decks agree at depth ≤ 2 and differ at depth 3; restricted to the
  OrbCovered triples they agree, so the whole depth-3 difference sits on the 64 transversals (no
  polynomial in common there).
- The **sum** of the charpolys over the 64 transversals is equal for G and K. Only the multiset
  differs, so no linear statistic of the depth-3 deck separates the pair.

## Not compiled (sketch)

1. General ℓ. Admissible `s` induce automorphisms `s̄` of M_τ whose re-signing class is `[Q]`
   modulo cuts; on the necklace these are the automorphisms with an odd number of gadget swaps,
   each of which moves both orbits of some R-layer. Hence, for the necklace with ℓ gadgets:
   `OrbUnc d = ∅` for `d < ℓ` (a `d`-set misses a layer, and the swap at that layer composed with τ
   on one side of a cut is `OrbGood`), and `OrbUnc ℓ` contains all `4^ℓ` exact transversals.
   Confirmed by script only for ℓ = 3.
2. Sharpness in general (`Unc` = pointwise-different sets) is witness evidence only.
3. Literature link, UNVERIFIED (primary not read): for a single gadget swap the block `Ũ` on the
   4 moved vertices has rows `½(1, −1, 1, 1)` up to order, the Godsil–McKay switching matrix
   (Godsil, McKay, Aequationes Math. 25 (1982)). On the necklace profile `G^Q` is a local
   4-vertex switching of `G` at any gadget, up to a partial τ relabelling.

## Transfer check (tournaments / hypergraphs / infinite trees)

A blindness result, so the check is reversed: `blind_depth` uses only that `A` commutes with
`P_τ`; it never uses symmetry of `A`, so it holds verbatim for digraphs. No graph-specific input
enters, which is consistent with it not being able to prove reconstruction.

## Stop-rule verdict

- **In general: everything.** Without an admissible `s` the criterion is void
  (`orbUnc_of_no_adm`); that is the generic case, since `Adm` needs an automorphism of M_τ with
  the right re-signing class.
- **Necklace profile, depth `d < ℓ`: empty.** Spectral deck data are blind below the number of
  gadgets (compiled reduction to covering; the covering itself is sketch 1, script-confirmed for
  ℓ = 3). ℓ is unbounded, so no bounded-depth spectral invariant can serve ML on this profile.
  This extends the round-53 dead end from depth ≤ 2 to depth < ℓ.
- **Necklace profile, depth `d ≥ ℓ`: neither empty nor everything** (gadget transversals), a
  genuine narrowing of the *location* of any spectral separation, sharp on the witness. For ML
  it is **restatement-level**: the residual obligation is "the spectral deck differs on the
  transversals whenever Q is not a cut" (`DeckSeparationTarget` on this profile), an
  unstructured nonlinear statement (linear statistics already tie on the witness) with no
  mechanism and no hypomorphic test instance. It has no consumer other than ML itself.

Verdict: **no reduction of ML; the stop rule applies to the spectral-depth line.** Recommended
record: dead end "spectral deck at depth < number of gadgets is blind on the necklace profile;
at larger depth the difference is confined to gadget transversals and is multiset-only".

## Next obligation

None recommended on this line. If the line is ever reopened, the single missing lemma is, fully
quantified: for the necklace profile with ℓ gadgets under H1 and `Q` not a cut,
`specDeck (tw G τ Q) ℓ ≠ specDeck G ℓ` (the instance `d = ℓ` of `DeckSeparationTarget`), together
with "hypomorphic ⟹ equal `specDeck` at every depth `d ≥ 1`" (Kelly; not compiled here).
