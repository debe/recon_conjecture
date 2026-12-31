# Round 91, line ATTACK: card maps against the walk reflection

Nothing checked, nothing submitted. Tags: **[local]** = whole proof, `lake env lean` exit 0, no `sorry`, standard axioms,
unreviewed; **[stmt]** = compiles as a statement only; **[derived]** = my paper argument, unreviewed; **[script]** = exact
arithmetic on the two n = 8 control graphs of the audit, calibration only. Notation of `brief.md`; Π = P_{U−}, so Q = 1 − 2Π;
C_x = QP_x; N_x = the −1 space of C_x; r = dim U−, r′ = dim U+, c = r + r′.

## 0. Answer

1. Steps 1–5 of the brief are **[local]**, in a stronger form: for any rational orthogonal T that fixes 1 and e_x (not only
   a symmetric Q), with joint cyclicity at the one hole x and nothing else. So they hold verbatim for the hole-dependent
   T_x of the squarefree case (audit E1). Step 8 is not used.
2. New at a single hole **[local]**: **Fix(P_x) ⊆ Fix(T)** (`fix_subset`). A card map has no fixed vertex that Q moves, and the
   indicator of every cycle of f_x inside V⁻ lies in W. This is integrality at one hole and is beyond steps 4–5.
3. The target is restated exactly **[local + derived]**: for ψ irreducible, G ≅ K iff Q or Q′ is a permutation matrix
   (`iso_pinned` [local]) iff P_U has no block of size ≥ 3 on one of the two sides [derived]. The surviving configuration
   is "a block of size ≥ 3 on each side" (section 3).
4. The swap case is not an obstruction but half of the conclusion: swap pairs are exactly the 2-blocks, they are kept
   (with F) by every card map of the other side, and G ≅ K iff one side consists of swap pairs only. One swap pair forces
   nothing more.
5. **Both families together: I found no consequence.** Each family constrains a different diagonal block of R
   (V⁺-holes see R on V⁻, V⁻-holes see R on V⁺); every identity I derived that mixes a V⁺-hole with a V⁻-hole reduced to
   the two card equations. By the coordinator's stop rule I stop here. `ReflectCore` [stmt] is open and I have no route.
6. r90's closing step is generalised **[local]** (`involution_flips`, `krylov_close`), and on paper it stalls at corank ≥ 3
   in one explicit way (section 2, item 6).

## 1. Compiled

`lean/Recon/Scratch/r91_reflect/attack/Structure.lean` (784 lines, imports `Mathlib` only, namespace `Recon.Scratch.R91A`).
From `lean/`: `lake env lean Recon/Scratch/r91_reflect/attack/Structure.lean`, exit 0, no warnings; axioms `propext`,
`Classical.choice`, `Quot.sound` for every theorem below (`unit_structure`: `propext`, `Quot.sound`). Archive and log:
`attack/Structure.lean.txt`, `attack/Structure.compile.log`. Not gate-shaped (definitions `pmI`, `cardM`, `cmat`, `JC`).

Conventions: `ev x` = e_x; `cardM A x` = padded card matrix; `JC A x` = 1 and e_x jointly cyclic for A;
`cmat f T` = the matrix with entries `T (f u) v` (it is C_x); `WO A d` = d ⊥ all walk vectors;
`SimpleU A` = every non-zero walk-orthogonal vector generates all of them (what irreducible ψ gives).
Common hypotheses **(H)**: `Aᵀ = A`, `Tᵀ * T = 1`, `T 1 = 1`, `T e_x = e_x`, `f x = x`,
`∀ v w ≠ x, (T * A * Tᵀ) (f v) (f w) = A v w`, `JC A x`. No 0/1 entries, no zero diagonal, no irreducibility.

| Name | Statement | Brief |
|---|---|---|
| `card_cyclic` | `JC A x` gives joint cyclicity of 1, e_x, A e_x for the padded card | step 1 |
| `card_involution` | (H) ⟹ `cmat f T` is symmetric, squares to 1, commutes with `cardM A x`, fixes 1 and e_x | step 1 |
| `card_symm` | (H) ⟹ `T (f u) v = T (f v) u`; for symmetric T = Q this is Q P Q = P⁻¹ | steps 1, 3 |
| `extends_only_if_perm` | (H) and f respects the edges at x ⟹ `T (f u) v = [u = v]`: T is the permutation matrix of f | step 2 |
| `swap_structure` | Q symmetric involution, `Q (f u) v = Q u (f v)` ⟹ a row with an entry 1 is a unit vector; the set S of such rows is f-invariant (so is its complement); the partner σ has σ(f u) = f⁻¹(σ u); `Q u u = 1 → Q (f u) (f⁻¹ u) = 1` | steps 4, 5, with swaps |
| `unit_structure` | the same without symmetry of T: an entry 1 at (a, b) moves to (f b, f⁻¹ a) | squarefree |
| `fix_subset` | (H), T fixes every walk vector, `z ∘ f = z` ⟹ `T z = z` | **new** |
| `fixed_vertex` | (H), T fixes walk vectors, `f u = u` ⟹ `T e_u = e_u` | **new** |
| `neg_space_zero` | a vector negated by C_x and walk-orthogonal is 0 (N_x ∩ U = 0) | **new** |
| `fix_chain` | C z = z, z(x) = 0 ⟹ C (A z) = A z | new |
| `close_of_fixed_pair` | C z = z, C (A z) = A z, z(x) ≠ 0 ⟹ C = 1 | r90 weight step, general |
| `krylov_close` | C z = z, (A^j z)(x) = 0 for j < m, (A^m z)(x) ≠ 0, A^{m+1} z ∈ span(z..A^m z) ⟹ C = 1 | r90 close, any corank |
| `involution_flips` | (H) with T = Q symmetric fixing walk vectors, f² = 1, Q z = −z ⟹ z ∘ f = −z | r90 sign step, general |
| `commutant_sign` | `SimpleU A`, O orthogonal, O A = A O, O 1 = 1 ⟹ O fixes walk vectors and is +1 or −1 on walk-orthogonal vectors | audit E2 |
| `iso_pinned` | `SimpleU A`, T orthogonal fixing walk vectors, g an isomorphism A → T A Tᵀ ⟹ T is the permutation matrix of g, or (T d) ∘ g = −d on walk-orthogonal d. With T = 1: Aut(G) ⊆ {1, R} | audit E2 |
| `ReflectCore` | **[stmt]** the next obligation, section 4 | target |

Which need what: everything down to `krylov_close` except `swap_structure` and `involution_flips` works for a
non-symmetric T, so for squarefree ψ at a hole with all P_i e_x ≠ 0. `swap_structure`, `involution_flips` need T symmetric.
Only `commutant_sign`, `iso_pinned` need the simple module. That T_x of audit E1 satisfies (H) is the audit's [derived].

## 2. Derived (paper, unreviewed)

1. **P_U has blocks.** Join u, v when P_U(u, v) ≠ 0. Blocks: singletons = X₀; 2-blocks = swap pairs (P_U = ½[[1, −1], [−1, 1]],
   that is 1_{v,v′} ∈ W and e_v − e_v′ ∈ U; "equal walk profiles" alone is not enough); **T-blocks** = size ≥ 3.
   A cut D is a choice of side per block. R e_u is a unit vector iff u is in a block of size ≤ 2.
   So Q is a permutation iff V⁻ has no T-block, and (with `iso_pinned`) **G ≅ K iff V⁺ or V⁻ has no T-block.**
2. **One hole, x ∈ V⁺, any card map f.** Let S = X₀ ∪ V⁺ ∪ (swap pairs of V⁻), T⁻ = the T-blocks of V⁻.
   - f keeps S and T⁻; on S the permutation κ = σf is an involution, an automorphism of G[S] − x (`swap_structure`).
   - Fix(P) = Fix(Q) ∩ Fix(C) and U− ∩ N_x = 0, so dim N_x = n − r − #cycles(f) [script: all card maps of the controls].
   - f has no fixed vertex in V⁻, and 1_O ∈ W for every cycle O ⊆ V⁻: every vector of U sums to 0 on O.
   - On a cycle O ⊆ T⁻ in cyclic order, R(o_i, o_j) = h(i + j) with Σh = 1, Σh² ≤ 1; so Σ_{u∈O} R(u,u)² ≤ 1 (|O| odd) or
     ≤ 2 (|O| even) [script]. If R(u,u)² > ½ on T⁻, f is an involution there.
   - C n_x = 1_{f⁻¹N_K(x)} =: n_x + δ_x, and N_x = ℚ[A_x]δ_x. No vector with z(x) ≠ 0 is transported with its neighbour
     sums unless δ_x = 0, that is unless Q = P (`close_of_fixed_pair`). r90's `extend_of_weight` can only fire when Q is
     already a permutation; for exotic maps it never fires.
3. **The control `` G`WOiS ``** has blocks {0,2,5,7} (rank 2), {1,3}, {4,6}: one T-block. Every cut has it on one side, so
   every K is isomorphic to G; the holes on the other side have only exotic maps, 4-cycles on the T-block with
   h = (½, ½, −½, ½) up to rotation, the same local model as the block B of corank two with q = 2. All statements of
   section 1 and item 2 hold on every card map of both controls (`attack/calib.py`, `calib.log`, assertions).
4. **Local model of a T-block under one map.** On the part of ℚ^O where f acts through ζ_k (k ≥ 3), R is v ↦ α_k v̄ with
   α_k ∈ ℚ(ζ_k), α_k ᾱ_k = 1; R is a permutation of the cycle iff all α_k = ζ_k^s with one s matching the sign on the
   alternating vector. T-blocks are the other norm-one choices. So one family alone cannot exclude them, which agrees with
   r90 (15 vertices, all four A-cards) and with the control.
5. **Where the two sides do not meet.** For x ∈ V⁺ the equation P_xQP_x = Q involves only R on V⁻; for y ∈ V⁻ only R on V⁺.
   A T-block β⁺ ⊆ V⁺ is seen by V⁻-holes as "fixed-point-free, normalises R_β⁺", and by V⁺-holes only through the involution
   κ_x. Tried and reduced to the card equations: R = C′_y(P_y⁻¹P_x)C_x; the residue of the card walk series at the roots
   of ψ; trace and cycle counts (dim N_x = r + e − 2 dim(U− ∩ E₂), e = number of even cycles); lattice index of N_x
   against U−; Fix(P_x) ∩ Fix(P_y) ⊆ W. None gives a relation between a V⁺-hole and a V⁻-hole beyond item 2.
6. **Commuting regime.** If f_x is an involution: P = −1 on U− (`involution_flips`), C = +1 on U−, and
   Y := U ∩ Fix(C) contains U− + A U−, with A(Y ∩ e_x^⊥) ⊆ Y (`fix_chain`). Either Y = U and then Q = P_x, or
   Y ∩ e_x^⊥ = span(z₀, A z₀, .., A^{d−1} z₀) for one z₀ with d ≤ c − 2 and all these vanishing at x (paper: a subspace Y°
   of a simple module with dim(Y° + AY°) = dim Y° + 1 is such a Krylov space). So **r ≤ c − 2**, that is r′ ≥ 2: for r′ = 1 an
   involutive card map at a V⁺-hole gives Q = P_x. Corank two with q ≥ 3 is the case c = 2. At corank ≥ 3 the stall
   "U− inside a short Krylov space that vanishes at x" is not excluded.

Walls. Symmetry of A: `card_cyclic`, `commutant_symm`, `neg_space_zero` (adjoints), and the existence of T. For tournaments
there is no orthogonal T and the commutant step fails. Finiteness: all sums over `Fin n`. Restatement check: for the
restriction of a global isomorphism, C = 1 and sections 1–2 are empty; they are not empty on exotic maps (control graph),
and no conclusion is the isomorphism. `ReflectCore`'s conclusion is the isomorphism: it is the target, not a trigger.

## 3. The exact surviving configuration

ψ irreducible, K = QAQ aligned, all n cards isomorphic, and **P_U has a block β⁺ ⊆ V⁺ and a block β⁻ ⊆ V⁻, both of size ≥ 3.**
Then for every x ∈ V⁺ and every card map f_x: f_x keeps the union of T-blocks of V⁻, has no fixed vertex in V⁻, satisfies
R(f_x u, v) = R(u, f_x v) on V⁻, every cycle indicator in V⁻ lies in W, C_x ≠ 1, δ_x ≠ 0; the same with sides exchanged.
Aut(G) = 1, K ≇ G, no card map extends over its hole, WR fails at every vertex (audit). Corank two with p = q = 2 is the
smallest instance (β⁺ = A, β⁻ = B, both of rank 1) and is excluded only by the checked eight-hole argument, which needs two
holes of one side and one of the other. No graph in this configuration is known (audit section 4).

## 4. Next missing lemma, fully quantified

`ReflectCore` in `Structure.lean` [stmt]: for all n, graphs G, K on `Fin n`, rational matrices Q, Q′ with
Qᵀ = Q, Q² = 1, Q′ᵀ = Q′, Q′² = 1, QQ′ = Q′Q; Q and Q′ fix every walk vector of G; QQ′d = −d for every walk-orthogonal d;
Q A_G Q = A_K; `SimpleU A_G`; every vertex x has Q e_x = e_x or Q′ e_x = e_x; every vertex has a card map G − x → K − x:
then Q or Q′ is a permutation matrix. The r43 normal form is a hypothesis here, not formalised.

I have no smaller joint statement to offer. The corank-two proof suggests the shape "two holes x₁, x₂ of one side with
f_{x₁}(N(x₁)) ∖ x₂ = f_{x₂}(N(x₂)) ∖ x₁ give an automorphism of a card, and a hole of the other side extends it to K", but
that equality of the two pseudo-neighbourhoods is not derived at corank ≥ 3, and I could not derive it.

## 5. Odds and advice

- `ReflectCore` by this line: about 5 %. Single-hole algebra is exhausted (everything is equivalent to "C_x is central in
  the card algebra"), and the joint lever is missing.
- Cheap and sound next: gate-shape `card_involution`, `fix_subset`, `iso_pinned` only if a consumer appears; none exists
  now, since the r43 normal form is unformalised and no leaf member with irreducible ψ is known.
- Squarefree ψ: every row of section 1 except `swap_structure`, `involution_flips`, `commutant_sign`, `iso_pinned` applies at
  each hole with all P_i e_x ≠ 0. Not done: the analogue of item 1
  (blocks) when the D_i differ, and any test of `fix_subset` with a non-symmetric T_x.

Files: `attack/calib.py`, `attack/calib.log`, `attack/Structure.lean.txt`, `attack/Structure.compile.log`.
