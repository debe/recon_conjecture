# r68 KRYLOV handoff: `OrbitKrylov` compiles; F1 (`admissible_free`) is unconditional

Status: nothing here is checked. "Compiles" = local `lake env lean`, exit 0, no hole, axioms
`[propext, Classical.choice, Quot.sound]` (`compile.log`). No gate, desk write, git or borg message.
`<R>` = this step id. 2026-12-27.

## Files

| What | Path |
|---|---|
| Lean: `r67_span.lean` lines 1–7588 verbatim (namespace `Recon.Scratch.R67S`), additions after `ROUND 68 KRYLOV` (line 7590) | `lean/Recon/Scratch/<R>/r68_krylov.lean` |
| additions alone | `r68_krylov_additions.lean.txt` |
| compiler verdict, sha256, axiom lines | `compile.log` |

Command: `cd lean && borg schedule run --label r68k -- lake env lean Recon/Scratch/<R>/r68_krylov.lean`
(about 21 s wall). Imports are unchanged from r67.

## Compiled (round-68 part)

- `krylov_shift (G) (M) (c : ℕ → ℤ) (hrel : ∀ x, ∑ i ∈ range (M+1), c i * wv G i x = 0) :
  ∀ t x, ∑ i ∈ range (M+1), c i * wv G (i+t) x = 0`. The relation moves along
  `wv (j+1) = A · wv j` (`wv_succ_adj`, `Finset.sum_comm`).
- `krylov_of_rel (G M K c) (hKM : K ≤ M) (hK : c K ≠ 0) (htop : ∀ i, K < i → c i = 0) (hrel) (f)
  (hf : ∀ j < K, ⟨f, wv j⟩ = 0) : ∀ j, ⟨f, wv j⟩ = 0`. Strong induction: at `j = K + t` the
  shifted relation leaves `c K · ⟨f, wv j⟩ = 0`, and ℤ is a domain.
- **`orbitKrylov : OrbitKrylov`**. With `S = {x | x ≤ τ x}` and `m = |S|`, the family
  `i ↦ (wv G i)|_S`, `i : Fin (m+1)`, in `S → ℤ` is not linearly independent
  (`LinearIndependent.fintype_card_le_finrank`, `Module.finrank_fintype_fun_eq_card`; this works
  over ℤ, so there are no casts). `Fintype.not_linearIndependent_iff` gives the relation `g`.
  τ-invariance (`gen_inv`, and either `x ∈ S` or `τ x ∈ S`) lifts it to all of `Fin n`. `K` is
  `Nat.findGreatest (c · ≠ 0) m`, and `krylov_of_rel` finishes.
- **`admissible_free (G τ) (h1 : H1 G τ) (hfree : ∀ x, τ x ≠ x) : ∃ s₀ t, SpanBound G τ s₀ ∧
  TreeSpan G τ t ∧ s₀ + t ≤ n`** := `admissible_of_free orbitKrylov`.

## Consequence

Fodder F1 is closed locally: under integral H1, a fixed-point-free τ has an admissible pair
`s₀ = t = m = n/2`. The r67 caveat still applies. After `test_trace_tie`, tree tests no longer
need an admissible pair. The pair still decides which non-tree patterns are `Usable` and how much
the pinned base costs in `pin_base_tie`. It does not touch `RoomTarget67 LeafD`.

Porting note: to check this, the r67 chain behind `SpanBound`/`TreeSpan` (`spanBound_of_h1`,
`treeSpan_of_h1`) would have to be checked first. The three Krylov lemmas need only `wv`,
`wv_succ_adj` and `gen_inv`.
