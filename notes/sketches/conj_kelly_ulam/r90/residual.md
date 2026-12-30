# Round 90, line RESIDUAL: walk corank two, p = q = 2

Nothing checked, nothing submitted. Tags: **[local]** = whole proof, `lake env lean` exit 0, no `sorry`, standard axioms,
unreviewed, resting on the unreviewed local files of r89 NOH1, r90 BUILD and r90 CLOSE; **[stmt]** = compiles as a
statement only; **[derived]** = my paper argument, unreviewed; **[script]** = solver runs at fixed hub sizes, guidance only.
Notation as in `close.md`: Δ = A_K − A_G = a bᵀ + b aᵀ, A = {x1, x2 | x3, x4} (signs + + − −), B = {y1, y2 | y3, y4},
hub R. G joins A⁺ to B⁻ and A⁻ to B⁺.

## 0. Answer

1. `TwoTwoCardMaps` is a theorem **[local]** (`twoTwoCardMaps`, `CardShape.lean`). No step of CLOSE's paper argument
   needed a correction. The count |B| = 4 is not used: one point moved by f² forces every point of B to be moved.
2. `ResidualTwoTwoFalse` is **not compiled**. It is reduced **[local]** to the existence of a non-trivial automorphism of G
   (`residual_of_theta`, using `aut_trivial` **[local]**). As a bare proposition that is equivalent to the target, so it
   is a fixed form of the contradiction, not a smaller statement.
3. A complete paper argument for that automorphism is in section 2 **[derived]**. It uses all eight A- and B-holes, no
   R-hole. Its end result and its intermediate structure pass a solver test on 2484 solutions of the card-map system
   (section 3). It is unreviewed, and steps 3 to 8 are not formalized.
4. The case where the A-holes use different 4-cycles does not occur (step 3: parity of the number of hub vertices of one
   type).
5. The reviewer's shortcut (p = q = 2 implies the checked walk-rigid-apex condition at some vertex): I found no argument
   and no counterexample. In a residual counterexample WR fails at every vertex by the checked step, so the statement must
   be shown for G alone, without card maps, and I see no mechanism for "some hub card has walk corank exactly 2".
   Not pursued further.

## 1. Compiled

`lean/Recon/Scratch/r90_corank/residual/`, namespace `Recon.Scratch.R90R`.

| File | Name | Content |
|---|---|---|
| `CardShape.lean` | `card_symm`, `card_symm_int` | for a card map f at x ∈ A: q([f i = j] − [f j = i]) = b(f i) b(j) − b(f j) b(i), q = \|B⁺\|, no bound on q |
| | `shape_of_symm` | pure: for q = 2 either f² = 1 and b∘f = ±b, or f² = 1 off B, f keeps B and b∘f² = −b on B |
| | `transport_b` | Σ_{w ~ v} b(f w) = q a(f v) + μ b(f v) for v ≠ x |
| | `twoTwo_shape`, `twoTwoCardMaps` | the statement `TwoTwoCardMaps` of `Close.lean` |
| `Theta.lean` | `aut_trivial` | p, q ≥ 2, corank 2: every automorphism of G is the identity |
| | `residual_of_theta` | `ThetaExists → ResidualTwoTwoFalse` |
| | `supp_iff`, `hub_transport`, `hub_image_iff` | steps 1 and 2 below |
| | `adj_transfer` | G(f v, f w) ↔ G(v, w) off the hole when the images are not split between A and B |
| | `ThetaExists`, `SameRotation` | **[stmt]** only |

## 2. The argument [derived]

Fix card maps f_i at x_i and h_j at y_j. Each f_i, completed by x_i ↦ x_i, satisfies K(f v, f w) = G(v, w) off the hole.

1. **Shape [local].** f_i is a 4-cycle ρ_i on B with ρ_i² the flip of b, an involution off B, and maps A − x_i into R.
2. **Sums [local].** For r ∈ R: Σ_{y ∈ N_B(r)} b(ρ_i y) = 2 a(f_i r), and a(f_i r) ≠ 0 exactly for r ∈ f_i(A − x_i).
3. **Rotations.** On B there are three sign vectors with sum zero: b, c = (+ − − +), d = (+ − + −) in the order y1..y4,
   and b∘ρ ∈ {±c, ±d}. Hub vertices see ∅, B or one vertex of each sign, so a pair of type c (c constant on it) or of
   type d. By 2, if b∘ρ_i = ±c the hub has exactly three vertices of type c. For w ∈ R outside the image,
   N_B(f_i w) = ρ_i N_B(w), and ρ_i exchanges the two pairs of type d; so the number of hub vertices of type d is even.
   Hence all four A-holes use the same class; name it c. For x_i ∈ A⁺ the c_i-sums on the three vertices are
   (+2, −2, −2), for x_i ∈ A⁻ they are (+2, +2, −2). So ρ_1 = ρ_2 =: ρ, ρ_3 = ρ_4 = ρ⁻¹ (`SameRotation` [stmt]), the image
   set F := f_i(A − x_i) is the same for all i, and with labels such that ρ = (y1 y2 y3 y4): F = {r⁺, s, s′},
   N_B(r⁺) = {y1, y4}, N_B(s) = N_B(s′) = {y2, y3}, f_1 x2 = f_2 x1 = f_3 x4 = f_4 x3 = r⁺.
4. **A-neighbourhoods of F.** [x_j ~ f_i x_k] = [f_i x_j ~ x_k] for j, k ≠ i. With the balance at hub vertices, the
   four maps give: N_A(r⁺), N_A(s), N_A(s′) are all ∅, or all A, or N_A(r⁺) is a pair P and {N_A(s), N_A(s′)} is
   {P, A − P} or the two balanced pairs of the other class.
5. **Count.** For w ∈ R − F: N_F(f_i w) = f_i(N_A(w) − x_i). Counting the vertices of R − F with exactly one neighbour
   in F through f_1, .., f_4 gives: on R − F each of the four balanced pairs of A occurs equally often as its complement.
6. **F is common to A- and B-holes.** Dually the B-holes have a class c′ on A, an image set F′ = {t⁺, u, u′} of exactly
   the hub vertices of A-type c′, signs (+, −, −). By 5, F contains one more vertex of type c′⁻ than of type c′⁺. By 4
   either F = F′, or F ∩ F′ = {r⁺} with r⁺ of type c′⁻. Dually either F′ = F or F ∩ F′ = {t⁺}. In the second case
   r⁺ = t⁺, but t⁺ has type c′⁺. So F = F′ = {p, q, z} with p = r⁺, q = t⁺, and, in labels with σ = (x1 x2 x3 x4) at B⁺:

   | | N_A | N_B |
   |---|---|---|
   | p | {x2, x3} | {y1, y4} |
   | q | {x1, x4} | {y2, y3} |
   | z | {x2, x3} | {y2, y3} |

   f_1 = (x2 p)(x3 z)(x4 q)ρ, f_2 = (x1 p)(x3 q)(x4 z)ρ, f_3 = (x4 p)(x1 z)(x2 q)ρ⁻¹, f_4 = (x3 p)(x1 q)(x2 z)ρ⁻¹;
   h_1 = (y2 q)(y3 z)(y4 p)σ, h_2 = (y1 q)(y3 p)(y4 z)σ, h_3 = (y4 q)(y1 z)(y2 p)σ⁻¹, h_4 = (y3 q)(y1 p)(y2 z)σ⁻¹,
   each times an involution of R′ := R − F.
7. **Types on R′.** Every f_i and h_j is an automorphism of G[R′]. A vertex w ∈ R′ has a type (α, β, φ):
   α = N_A(w) ∈ {∅, A, {x1, x3}, {x2, x4}}, β = N_B(w) ∈ {∅, B, {y1, y3}, {y2, y4}}, φ = N_F(w) ∈ {∅, F, {z}, {p, q}}.
   Write + and − for the two pairs in each coordinate and a bar for their exchange. Then
   f_1: (α, β, φ) ↦ (φ, β̄, α), f_2: ↦ (φ̄, β̄, ᾱ), h_1: ↦ (ᾱ, φ, β), h_2: ↦ (ᾱ, φ̄, β̄).
   So π := f_2 f_1 h_2 h_1 on R′ acts by (α, β, φ) ↦ (ᾱ, β̄, φ).
8. **Automorphism.** Θ := (x1 x4)(x2 x3) on A, (y1 y4)(y2 y3) on B, the identity on F, π on R′. It keeps G[A] and
   G[B] (both are invariant under all sign-respecting double transpositions, by A_G a = αa − 2b and A_G b = βb − 2a),
   flips a and b, keeps the six neighbourhoods of the table, keeps G[R′], and carries types as required. So Θ is an
   automorphism of G that moves x1, against `aut_trivial`.

Where the hypotheses enter: corank two in steps 1, 2 and in `aut_trivial`; all four A-cards in 3 to 5, all four B-cards
in 6; steps 3 to 8 are combinatorial. The word h_1 f_2 f_1 h_1 has the same action on types, so three card maps suffice
for step 8 once the core of step 6 is known; that is CLOSE's three-hole lemma, with his gap 3 supplied by step 6.
Walls: steps 1, 2 use the symmetry of A_G and the zero diagonal (fails for tournaments); finiteness throughout. The
contradiction is an explicit symmetry, not a separation of cards.

## 3. Solver test [script]

`residual/theta_check.py` (card-map system of `close/ab_cards.py --exotic`, no corank condition). For each solution it
checks, without labels: S1 equal signs give equal rotations and opposite signs inverse rotations; S2 the eight image
sets coincide; S3 Θ is an automorphism of G.

| Run | Solutions | Failures | Θ moves hub vertices |
|---|---|---|---|
| hub size 3, unpinned, all solutions | 384 | 0 | no |
| hub size 4, 5, 6, unpinned, first 400 each | 1200 | 0 | in 240 |
| hub size 9, 11, 13, core of step 6 pinned, a hub vertex of B-type d required | 900 | 0 | in all (4 to 10 vertices) |

The pinned system is satisfiable, so the table of step 6 is consistent. These runs test steps 3 to 8 on graphs that have
the shape of step 1; they are not the argument. There is no second, separately written check of this test.
`residual/explore.py` prints hub types and automorphisms (`explore_m6.log`). Run with `residual/run.sh <script> <args>`
(scratch virtualenv with python-sat).

## 4. Artifacts and next obligation

- Lean: `lean/Recon/Scratch/r90_corank/residual/CardShape.lean` (299 lines), `Theta.lean` (173 lines); archives and logs
  `residual/*.lean.txt`, `residual/*.compile.log`. From `lean/`: `lake env lean Recon/Scratch/r90_corank/residual/CardShape.lean`
  and `… /Theta.lean`, both exit 0; axioms `propext`, `Classical.choice`, `Quot.sound`. Imports: `Mathlib`, `Recon.Basic`,
  `r89_noh1.CorankTwo`, `r90_corank.build.NormalForm`, `r90_corank.close.Close`; hand-made oleans for the last two and for
  `CardShape` (`lake env lean -o .lake/build/lib/lean/Recon/Scratch/r90_corank/<dir>/<File>.olean <file>`). Not gate-shaped.
- **Missing, fully quantified:** `ThetaExists` in `Theta.lean`: for n ≥ 3 and G, K on `Fin n` with `CorankTwo n G`, all
  same-index cards isomorphic, K ≠ G, `BiSwitch G K a b`, both walk-orthogonal, |A⁺| = |B⁺| = 2: there is a permutation
  θ ≠ 1 with G(θ v, θ w) ↔ G(v, w). First unformalized step: `SameRotation` [stmt] (step 3), then steps 4 to 8 in order.
- Not done: review of section 2; any formalization of steps 3 to 8; R-holes (not needed by the argument).
