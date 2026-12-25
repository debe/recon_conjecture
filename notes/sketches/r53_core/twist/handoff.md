# r53 `twist_spectrum`: does the spanning (spectral) layer see [Q]?

Status: **sketch + locally compiled Scratch draft. Nothing here is checked.** No ledger step,
no gate run. One explicit witness graph was verified by a script; no enumeration.

## Outcome

**The pure spectral route to Lemma ML is dead, with a compiled reason and one explicit witness.**
The characteristic polynomial of G, of its complement, of every `A + c·1 + t·J`, and of every
aligned card `G − v` (equivalently all closed-walk counts at every vertex) can all agree for
`G` and `G^Q` with `Q` **not** a cut, **under real walk-and-degree H1**, with `G ≇ G^Q`.

Why (the structural reason):
- The twist leaves the τ-symmetric part of the adjacency matrix unchanged and multiplies the
  τ-antisymmetric part by −1 on the Q-blocks (compiled: `twist_sym_part`, `twist_anti_part`).
- H1 is a statement about the symmetric part only (walk vectors and degree indicators are
  τ-symmetric). The antisymmetric part is the signed matching graph (M_τ, σ, inner edges) only.
- Spectral data never couple the two parts. So any permutation `s` of the vertices that
  commutes with τ and carries the signed matching graph to its Q-re-signing gives cospectrality,
  **even when `s` is not an automorphism of G** (it may destroy complete blocks and
  fixed-point attachments, which is exactly what H1 uses). Compiled: `blind`, `twist_blind`.
- In a CFI necklace every gadget swap `R_v ↔ R'_v` (with a switching) is such an `s`, and every
  vertex is fixed by one of them, which gives the pointed version.

## Compiled (0 sorry; axioms `propext, Classical.choice, Quot.sound`)

Draft: `lean/Recon/Scratch/r53_twist/twist.lean` (505 lines), archived byte-identical as
`twist.lean.txt`. Command and output: `compile.log` (exit 0, no diagnostics).

    cd lean && borg schedule run --label r53t -- lake env lean Recon/Scratch/r53_twist/twist.lean

Namespace `Recon.Scratch.R53Twist`. Imports: `Mathlib`, `Recon.Basic` only.

| Name | Content |
|---|---|
| `rep`, `Mg`, `Dg`, `tw` | defs; the final `example` shows by `rfl` that `tw`, `Mg` are the `let`-bound `twist`, `M` of `S_found_matching_twist_normal_form` / `_iso_cut` |
| `odd_of_D` | on a Q-block (Q ⊆ E(M_τ)) exactly one of `x ~ y`, `x ~ τy` holds |
| `twist_sym_part` | `A_K x y + A_K x (τy) = A_G x y + A_G x (τy)` (any commutative ring) |
| `twist_anti_part` | `A_K x y − A_K x (τy) = (if D x y then −1 else 1) · (A_G x y − A_G x (τy))` |
| `pow_sym_part`, `twist_pow_sym` | for every k: `(A_K^k) x y + (A_K^k) x (τy) = (A_G^k) x y + (A_G^k) x (τy)` over ℤ, **unconditionally** for Q ⊆ E(M_τ). So closed-walk counts at v agree iff the v → τv walk counts agree |
| `blind_mat`, `blind` | matrices over a commutative ring with 2 invertible; τ involution, `s` commuting with τ, `A` τ-invariant, equal symmetric parts, `A' x y − A' x (τy) = A (s x)(s y) − A (s x)(τ(s y))` ⟹ `A'.charpoly = A.charpoly` and `(A'^k) v v = (A^k) v v` whenever `s v = v`. Proof: `A' = U A U⁻¹`, `U = ½(1+P) + ½W(1−P)` |
| `blind_shift` | same hypotheses ⟹ `(A' + c•1 + t•J).charpoly = (A + c•1 + t•J).charpoly` (generalized spectrum; complements) |
| `twist_blind` | the three conclusions for `tw G τ Q` over ℚ, from the single hypothesis `hσ` on `s` |

Statement-only (defs, **not** theorems): `TutteCharpolyTarget` (deck determines charpoly;
Tutte 1979, UNVERIFIED primary), `BlindWitnessTarget` (what `witness.py` verifies).

## Witness (script, one graph; not Lean)

`witness.py`, output `witness.log`. Decorated necklace, ℓ = 3 gadgets, 9 pairs + 3 fixed
points, n = 21, decoration = seed 0 of a seeded draw of the symmetric part.
graph6 G `T`DCPGA?OA?OVyVtG?O_AO?OOAD??WX`brKB`, K `T`DCPGA?OA?OVyVtA?Q?AC?P?AD??WX`brKB`.
Verified by exact integer arithmetic:
- τ is an involutive automorphism; M_τ (definition of the checked statements) is the necklace;
- H1: rank(walk vectors + degree indicators) = 12 = number of τ-orbits;
- Q = {A₀R₀, A₀R′₀} ⊆ E(M_τ), not a cut;
- `hσ` of `twist_blind` holds for `s0` (swap R₀ ↔ R′₀) and `s1` (swap R₁ ↔ R′₁ composed with τ
  on one side of a cut); neither is an automorphism of G; every vertex is fixed by one of them;
- charpoly(K) = charpoly(G), same for complements, and charpoly(K − v) = charpoly(G − v) for
  all 21 vertices (and complements of cards);
- G ≇ K; not hypomorphic (0 of 21 cards match), as expected.

Extra numerical observation on the same witness (not a theorem): the antisymmetric walk
kernels satisfy `N_k(K) = ε ∘ N_k(G)` entrywise with a sign pattern ε independent of k
(k ≤ 12). Consequently `hom(Θ_{a,b,c}, G) = hom(Θ_{a,b,c}, K)` for all 1 ≤ a ≤ b ≤ c ≤ 12
(orders up to 35 > n), and likewise for the series composition of two such digons (≤ 4).
So on necklaces the theta layer (fields_menu W2b) is blind as well.

## Not compiled (sketch)

1. `charpoly A = charpoly(A_sym) · charpoly(A_anti)` as an explicit factorization over orbit
   index types. Avoided: the conjugation `U` gives the consequences directly. So
   "charpoly(G) = charpoly(G^Q) iff the two signed matrices are cospectral" is a sketch.
2. Cut direction as a diagonal ±1 conjugation: not redone; the checked normal form already has
   `G.comap(partial swap) = twist (cut S)`.
3. `charpoly(G − v)` from the diagonal of the resolvent (only checked numerically on the witness).
4. Step 3 (Hamiltonian cycles). Sketch: `2n·#Ham(G) = Σ_{W ⊆ V} (−1)^{n−|W|} tr(A[W]^n)`, and
   for |W| < n the layer sums are Kelly data. So for hypomorphic G, K:
   `2n(#Ham(G) − #Ham(K)) = tr(A_G^n) − tr(A_K^n)`, which is the n-th spectral moment. Tutte's
   Hamiltonian count therefore adds nothing to charpoly on a hypomorphic pair, and is blind
   wherever `twist_blind` applies.
5. The same Möbius argument for thetas: for |V(Θ)| = n, inj − hom is Kelly data, so on a
   hypomorphic pair the spanning-theta difference equals the hom difference,
   `⅛ Σ_cyc Σ_{u,v} T_a (N_b N_c − N'_b N'_c)`, which vanishes whenever N' = ε ∘ N.

## Relation to earlier paper work

t5 Prop N1 (paper) is the pointed closed-walk tie on necklaces; i3 B.3 lists charpoly as dead
"within Theorem K's budget". New here: a compiled general criterion in the exact encoding of
the checked twist statements, valid for all k (not only k ≤ n/2), covering the generalized
spectrum, with H1 holding on an explicit witness.

## Transfer check (tournaments / hypergraphs / infinite trees)

The argument is a blindness result, so the check is reversed: it uses only that τ is an
automorphism and that A commutes with P_τ. It never uses symmetry of A, so it holds verbatim
for digraphs. The graph-specific input (Tutte: deck ⇒ charpoly; fails for tournaments at n = 5
by the librarian's unconfirmed computation, and for 3-uniform hypergraphs by Cooper–Okur)
enters only in `TutteCharpolyTarget`, which is exactly the input shown here to be insufficient
by itself: it is satisfied by a non-cut twist under H1.

## What the spectral layer still gives (necessary conditions, sketch)

For an aligned hypomorph K = G^Q, Tutte + alignment force equal closed-walk counts at every
vertex, hence by `twist_pow_sym` equal v → τv walk counts for every k. This removes every M_τ
in which some vertex-deleted signed graph has a unique Q-odd elementary structure (for example
unicyclic M_τ), but not the necklace profile.

## Next obligation

Spectral, Hamiltonian and theta data are exhausted on the necklace profile. The remaining
room is data that couples the symmetric and antisymmetric parts through non-τ-invariant
vertex sets, i.e. the card maps themselves (t5 Prop N2: a marking that survives a deletion).
Next fully quantified lemma to formalize (consumer: ML on the necklace profile):

> For G, τ, Q as in `twist_blind`, with `s` fixing `x` and satisfying `hσ`: if
> `e : card (tw G τ Q) x ≃g card G x` then the vertex map of `e` does not preserve the
> partition of the doubleton orbits into s-fixed and s-moved orbits unless Q is a cut.

This is N2 in the vocabulary of the compiled criterion; its Lean statement should be written
against `tw`, `Mg`, `Dg` of this draft before any further spectral work.
