# Round 31 B1 — Ille–Kocay source comparison

**Verdict:** the round-30 transposition exclusion covers **support two**, not
all of the both-holes-fixed case. The later sections supply no route to
`Extends` at `GlobalMinAll` without an additional, unforced permutation
relation. The local Lean artifact translates those relations and records a
barrier for the main premise in §§3–4; it does not close B1.

## Primary source and dictionary

Pierre Ille and William Kocay, *Graph Reconstruction by Permutations*,
*Ars Combinatoria* **86** (2008), 321–343 ([publisher scan](https://combinatorialpress.com/article/ars/Volume%20086/volume-86-paper-29.pdf)).
Read the scan by local OCR, pp. 321–343 (PDF page 1 = printed p. 321).
Kocay (1988), cited there as [4], is not used; its theorem content remains
UNVERIFIED. No novelty inference is drawn from the comparison.

Write `p_x := extE (e x)`, `p_y := extE (e y)`, `u := σ x`, `v := σ y`.
Relabel the target as `H.comap σ`. The paper's holes `i,j` are now `x,y`
**on source labels**, and its filled maps are `q_x = p_x.trans σ.symm`,
`q_y = p_y.trans σ.symm`, fixing `x,y` respectively. The paper composes
**left to right** (p. 322), exactly Lean `Equiv.trans`, not Lean permutation
multiplication in that order. Its transport `G^p` means `G.comap p.symm`.

| Paper expression | In the repository's coordinates |
|---|---|
| `r = q_x q_y⁻¹` | Source permutation `p_x.trans p_y.symm`, i.e. `a ↦ p_y⁻¹(p_x a)`. |
| `q_y⁻¹ q_x` | Conjugate to `ρ := targetRel (e x) (e y) = p_y.symm.trans p_x` on original target labels. For `p = p_x` **or** `p_y`, `ρ(p a) = p(r a)`. |
| `G^{q_x}`, `G^{q_y}` | On original target labels the corresponding copies are `A := G.comap p_x.symm`, `B := G.comap p_y.symm`, with `A.comap ρ = B`. |
| `G^r = G^{r⁻¹}` (p. 325) | `G.comap r.symm = G.comap r`, equivalent to `G.comap (r.trans r) = G` (`r² ∈ Aut(G)`). In target coordinates exactly `A.comap (ρ.trans ρ) = A`; **not** an automorphism condition on `H` and **not** `ρ² = 1` in general. |

`Dfin e x y` is the support of `r`; its image under either filled map is
the support of `ρ`. `r x = x ↔ ρ u = u`, and `r y = y ↔ ρ v = v`.
Cycle lengths and same/different-cycle type transfer with these labels:
under `p_x`, the image of `y` is `ρ v`, in the cycle of `v`, not necessarily
`v` itself. Also `ρ v = p_x y ≠ u`, so a single transposition cannot move
both holes. The forward partial product has forbidden vertices
`{x, q_x⁻¹(y)} = {x, r⁻¹(y)}`, and its inverse has forbidden vertices
`{y, q_y⁻¹(x)} = {y, r(x)}` (Lemma 1.2). The discrepancy `G △ G^r`
meets the latter set on every edge; under the square condition it meets
both (Lemmas 2.1–2.2, pp. 325–326). Applying `p_y` to the latter set gives
`{v,u}` in the two-lift coordinates. This is not a statement that all
**other** card maps preserve those holes or those discrepancy edges.

## Exact overlap and remaining case

- **pp. 328–331, §2 type 2.** Under the square condition, distinct hole
  cycles of unequal lengths give `G ≅ H` (Theorem 2.7). One fixed hole and
  one moved hole falls there. When both holes are fixed the authors give
  the common two-deletion and the alternating attachments along `r`-cycles,
  then explicitly leave the case open in general, **including** the
  possibility `r² = 1` (Fig. 6 and p. 331). Involution permits arbitrarily
  many disjoint transpositions. The discrepancy and degree arguments here
  use finite simple undirected graphs: unordered edges, their even symmetric
  differences at equal size, and degrees from single-vertex deletions.
- **Round-30 local overlap.** `distinct_not_one_swap` and
  `targetRel_support_ge_three` in `r30_fullcard_build/source.lean.txt` exclude
  *one* swap between any two filled maps of a nonisomorphic hypomorphic pair,
  with no `GlobalMinAll`, square or residual-class premise. By the exact
  conjugacy, this includes the support-two **both fixed** subcase left by
  Ille–Kocay, as well as support two with one hole moved. Support zero is
  the equal-row case (Cor. 1.9, p. 324); a permutation cannot have support one.
  The general open family of §2 (support larger than two) is not covered.
  Under the square condition an odd-order `r` is itself an automorphism
  (a power of `r²`), so Lemma 1.8 already handles it; in particular a single
  3-cycle cannot satisfy that condition in a nonisomorphic pair. This does
  not remove support three from B1, which never assumes the square condition.
- **Why the degree-square argument does not simply sum over swaps (sketch).**
  When both holes are fixed, `ρ` preserves the common exterior off `{u,v}`.
  The pair `{u,v}` agrees by the hole degree equality. For an exterior
  vertex `t`, put `X(t) = 1_{A.Adj u t}`, `Y(t) = 1_{A.Adj v t}`. From `A`
  to `H`, `X` is replaced by `X ∘ ρ`, while `Y` and exterior degrees stay
  unchanged. `X,Y` are invariant under `ρ²` in §2. Thus on each orbit `O`
  the change in the squared-degree sum is `2 Σ_{t∈O} (X(ρ t) − X(t))Y(t)`:
  zero if one bit is constant, `−|O|` if both alternate in phase, `+|O|` if
  they alternate in opposite phases. These signs can cancel. **One hand
  control:** holes `u,v`, exterior `a,b,c,d` independent;
  `A = {ua, uc, va, vd}`, `ρ = (a b)(c d)`, `H = {ub, ud, va, vd}`.
  The two restrictions hold and the changes are `−2,+2`, with
  `H ≠ A` and `H ≠ A.comap ρ`. The whole graphs *are* isomorphic via
  `(a d)(b c)` fixing `u,v`; use that isomorphism as the alignment and at
  the other holes. This controls only the extension of the **two-lift
  equality** argument, not B1 or a nonisomorphic minimum.

## Why the later arguments do not transfer to B1

For distinct `x,y,z`, §§3–4 start by assuming
`G' := G^{r_xy} = G^{r_xz}`. Lemma 3.1 (p. 331) says `r_yz ∈ Aut(G')`:
transporting the first expression by `r_yz` gives the second. In the target
coordinates the shared-left premise is exactly `A.comap (targetRel (e y)
(e z)) = A`, with **`A` the lift from `x`, not `H`**. Lemma 3.2 bounds
`G △ G'` to cross-pairs when `{y,q_y⁻¹(x)}` and `{z,q_z⁻¹(x)}` are disjoint;
those preimages mean `p_y⁻¹(u)` and `p_z⁻¹(u)`. Lemma 3.3 (p. 332) takes the
union of the images of that **same** discrepancy under the partial maps at
`y,z` to obtain the discrepancy of `G^{q_x}` and the aligned target. The
common transported graph is essential to this use of the two maps.

Theorem 3.10 (p. 336): under the shared-left equality and four distinct
labels `y,z,q_y⁻¹(x),q_z⁻¹(x)`, the aligned target equals one of
`G^{q_x},G^{q_y},G^{q_z}`. It propagates the at-most-four discrepancies
through the partial maps, using parity at equal size and degree multisets
in the surviving cases. Section 4 retains the same equality for its
three-label and two-label analysis (pp. 337–343); even with it some cases
only bound the difference, e.g. Theorem 4.10's type-1 near-miss. Theorem 4.9's
closing case assumes `q_y⁻¹(x)=q_z⁻¹(x)` and type 2 for `r_yz`. Section 5
suggests other relations, not a way of forcing one. The two-pair **edge**
differences there are not support-two **permutation** hypotheses.

**Rigid, pairwise-distinct cards.** Each target card type has exactly one
match, so `σ' = σ` for every alignment; rigidity then forces every row
of every family. Minima can tie across pairs, but no legal adjustment of
any row or alignment exists. At such a minimum `Extends` means exactly that
for every `z ∈ Dfin`, the *existing* row `extE (e z)` agrees with `p_x` on
all `a ∉ Dfin`. Separately, pairwise distinctness alone forces any global
automorphism to fix every vertex (it sends each card to an isomorphic card).
Thus the §2 square premise reduces to involutivity here; §3's premise forces
`p_y = p_z`, already impossible for distinct holes in a nonisomorphic pair
(Cor. 1.9). This is a premise barrier, not a counterexample to reconstruction.

At `GlobalMinAll`, a **closing** instance of a source criterion at any pair
or triple would already give `G ≃g H`, contradicting the nonisomorphism
premise of B1 (or giving `Dfin = ∅` via local `globalMinAll_of_iso`). The
source does not supply such an instance, a legal change that produces one,
or maps at support holes agreeing on the whole exterior. The minimum
compares support sizes; no implication from that inequality to the square
or shared-left relation was found. Neither the source argument nor this
probe exploits a hypothesis of the actual residual class, including
`no_h1`: a square automorphism need not be an involution acting as `−1` on
the integral kernel. These are general finite-simple-graph criteria, not a
residual class reduction.

## First formal obligation: premise barrier, not a bridge

In namespace `Recon.R31Ille` (notation `push G p := G.comap p.symm`,
`sourceRel f g := (extE f).trans (extE g).symm`):

```lean
theorem no_sharedLeft_of_distinctCards {n : ℕ} (hn : 3 ≤ n)
    {A B : SimpleGraph (Fin n)} (hAB : Recon.Hypomorphic A B) (hnon : ¬ Nonempty (A ≃g B))
    (hDistinct : ∀ i j, Nonempty (Recon.card A i ≃g Recon.card A j) → i = j)
    {i j k a b c : Fin n} (hjk : j ≠ k)
    (e : Recon.card A i ≃g Recon.card B a) (f : Recon.card A j ≃g Recon.card B b)
    (g : Recon.card A k ≃g Recon.card B c) :
    push A (sourceRel e f) ≠ push A (sourceRel e g)
```

This consumes an actual shared-left premise, not a change of maps. The
source translation and barrier are short with checked `isoOn`, `extE_a`,
`extE_adj`, `deg_extE`, `deg_T0` from the pointed-pair-symmetric module and
Mathlib's `Equiv.trans_apply` (`Logic/Equiv/Defs.lean`), `SimpleGraph.comap_adj`
(`Combinatorics/SimpleGraph/Maps.lean`) and graph extensionality. Formalizing
the whole §§3–4 case analysis is larger and would not supply the missing
premise. No API gap for the barrier; the remaining issue is mathematical.

- Source: [`ille/source.lean.txt`](ille/source.lean.txt), byte-identical to
  `Recon/Scratch/<frozen-leaf>/r31_ille.lean` under `lean/`.
- Compile from `lean/`: `lake env lean Recon/Scratch/<frozen-leaf>/r31_ille.lean`;
  [exact command and log](ille/compile.log), exit 0. `fixed_holes`,
  `square_translation`, `sharedLeft_iff_targetAut` and the barrier are
  complete local theorems, not merely elaborated statements. No Scratch
  imports. No gate submission, checked increment or ledger change.
- Started 2026-12-15 12:53:31 UTC, Sol/high. Stopped at the premise barrier;
  no new B1 bridge justified. Parent lease left unchanged.
