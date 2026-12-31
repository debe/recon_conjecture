# Round 91 brief: card maps against the walk reflection (REFLECT)

Nothing here is checked. Tags: **[local]** compiled in an earlier round; **[derived]** paper argument by the main session,
2026-12-31, unreviewed: treat it as a claim to test.

## Why this is not a repeat

- r43 `spectral/notebook.md` (refereed on paper) has the static normal form: if the non-main polynomial ψ is irreducible
  over ℚ, an aligned hypomorph is K = Q G Q with Q a rational reflection. It never used the card maps, and stopped at (WS).
- r89/r90 used the card maps, for walk corank 2 only. `r90/close.md` §5 says that at corank ≥ 3 the reflection fails first.
  For irreducible ψ it does not fail: r43 S2 supplies it at every corank.
- Nobody has combined the two.

## Setting

G on V, n ≥ 3, A = A_G. K aligned hypomorph (same-index cards isomorphic), K ≠ G. W = walk span (contains 1), U = W^⊥,
c = dim U, ψ = charpoly of A on U, **irreducible**. R = 2P_W − 1.
r43 S2: signs D split V = V⁺ ∪ V⁻, D commutes with P_W; Q = identity on V⁺, = R on V⁻; A_K = Q A_G Q.
Q′ := QR does the same with V⁺ and V⁻ exchanged. X₀ := {x : e_x ∈ W}; both Q and Q′ fix e_x for x ∈ X₀, and those
vertices are kept separate: V = X₀ ∪ V⁺ ∪ V⁻ (disjoint, V± outside X₀). For x outside X₀, irreducibility makes 1 and
e_x jointly cyclic. `commutant_involution` [local, `r89_noh1/CorankTwo.lean`] holds at any corank.

## The derivation to test [derived]

Let x ∈ V⁺, P = P_x any card map at x, as a permutation of V with P x = x.
1. C := P⁻¹Q commutes with the matrix of G − x, fixes 1, is a symmetric involution. So P = QC and **Q P Q = P⁻¹**.
2. P = Q (up to the hole) iff C = 1 iff P ∪ {x ↦ x} is an isomorphism G → K.
3. Q is invariant: Q(P⁻¹u, Pv) = Q(u, v) for matrix entries (check the direction).
4. Let F = X₀ ∪ V⁺, the coordinates Q fixes. For u ∈ F: 1 = Q(u,u) = Q(P⁻¹u, Pu), so Q e_{Pu} = e_{P⁻¹u}. Hence either
   - Pu ∈ F and then P²u = u, or
   - Pu, P⁻¹u ∈ V⁻ are distinct and **Q swaps them** (a "swap pair": e_v − e_{v′} ∈ U, equal walk profiles).
5. With no swap pair in V⁻: P preserves F and V⁻, P is an involution on F, and C splits: a permutation on F, and Q∘P on V⁻.
   The −1 space N_x of C splits along F and V⁻ and is invariant under the card matrix.
6. For x ∈ V⁻ the same holds with Q′ and F′ = X₀ ∪ V⁻.
7. For x, y ∈ V⁺ the composite P_y⁻¹P_x = C_y C_x is a permutation of the vertices of one graph G (holes filled).
   All P_x (x ∈ V⁺) lie in one group normalised by Q, and Q inverts each of them.
8. N_x is spanned by the vectors R_A(λ) e_x, R_A the resolvent, over a Galois-stable set of λ with R_A(λ)_xx = 0 and
   (R_A(λ)1)_x = 0.

Corank 2 is the case V⁺ = A, V⁻ = B, X₀ = hub. The checked file for that case is
`lean/Recon/Checked/L_found_walk_corank_two.lean` (read it with the Read tool), and `r90/residual.md` describes its last step.

## Target

For ψ irreducible, any corank: G ≅ K, or a contradiction, from cards at all holes. Failing that, the strongest exact
statement about the card maps, and the precise configuration that survives.

## Rules

- Lean first: statement, then build. Drafts in `lean/Recon/Scratch/r91_reflect/<label>/`. Paper steps are tagged [derived].
- Heavy commands: `borg schedule run --label <x> -- <cmd>`. From `lean/`: `lake env lean <file>`.
- Do not run `gate.py`, `desk.py`, git, or borg messages. Do not write to trusted paths; read `Statements/` and `Checked/`
  with the Read tool. If a hook blocks a command, do not work around it.
- No enumeration as evidence. One explicit graph to kill or calibrate a lemma is fine.
- Restatement check: assume a global isomorphism G → K, restrict it to the cards; if your trigger then holds automatically
  and your conclusion is just that isomorphism, it is a restatement. Say so.
- Vocabulary: checked / local / derived. Never "proved" for unchecked work. "I could not" is a good outcome.
- Say which step uses symmetry of A (tournaments) and finiteness.
- Python on any downloaded file: `-I`. No outside requests naming the user or the project.
