# r59_clauses: kill test of the round-58 split. ¬PR (and ¬PR-plus) follow from the PC+ clause

Status: **sketch-level Lean artifact. Compiles locally; nothing is checked, nothing submitted.**
No `gate.py`, no desk write, no git, no borg. 2026-12-26. `<N>` = this directory's step id (D-noH1).

## Verdict

**Negative for the route, with a compiled reason.** The round-58 class PR (marked pair-card
rigidity, both forms) is contained in the checked class `slice_determined` (PC+), whose negation
is a conjunct of all four open leaves. So on every leaf line the class that was split off is
empty, and the hypothesis ¬PR carries nothing that the PC+ conjunct did not already give. No
contradiction, no membership and no smaller residue follows from the ancestor clauses and ¬PR;
the obligation at each leaf is the one its parent had.

**The same holds for PR-plus** of the parallel draft `r59_prplus` ("two cards and the degree
sequence determine G"): `prplus_sub_pc` compiles against the exact text of
`r59_prplus/aux_prplus.pred.txt`. Its four reduction bundles would split off an empty class again
and would spend id characters on the H1 leaves (225 and 228 of 236). **Do not submit them.**

This is a class-level statement. At statement level `S_leaf ⟺ S_parent` was already known from
the checked sibling; what is new is that the remainder class did not shrink.

## Files

| File | What |
|---|---|
| `lean/Recon/Scratch/<N>/r59_clauses.lean` (= `r59_clauses.lean.txt`, 791 lines) | development file, namespace `Recon.Scratch.R59` |
| `compile.log` | command, sha256, output |
| `paths.py.txt` | script that located the PC+ conjunct in the eight statement texts (inputs: `desk.py status` dumps) |

Compile: `cd lean && lake env lean Recon/Scratch/<N>/r59_clauses.lean` → exit 0, no errors, no
warnings, no `sorry`; 18 `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`.
Imports: Mathlib; checked modules `L_kelly_edge_count`, `L_kelly_card_edges_add_degree`,
`L_kelly_degree_sequence`, `L_…no_half_pure_no_two_card__pointed_pair_symmetric` (helpers `extE`,
`extE_a`, `extE_ne`, `extE_adj`, `extE_symm_eq`, `isoOn`, `deg_extE`, `ncard_sum`, `restrict`); the
eight statement modules of the four leaves and their parents (the four leaf modules are local, not
on main).

## What compiles (full proofs)

The clause texts are verbatim: the PC+ text and the ¬PR text were cut from the ledger
`statement_lean` of the leaf, each occurs exactly once in the bodies that contain it
(`paths.py.txt`), and the four `split_noop_*` theorems typecheck against the real statement modules.

- **`pr_sub_pc (G) : (target form ∨ source form of PR) → (∃ u v, u ≠ v ∧ ∀ K, H1 → H2 → H3 → Nonempty (G ≃g K))`**,
  from `prS_sub_pc` (PC+ pair `(u, v) = (z, s)`, uses H1 and H2) and `prR_sub_pc` (pair `(z, r)`,
  uses H1, H2 and H3). **`not_pr_of_not_pc (G) : ¬ PC+ → ¬ PR`**.
- **`prplus_sub_pc`, `not_prplus_of_not_pc (G) : ¬ PC+ → ¬ PR-plus`** (`prplusS_sub_pc`,
  `prplusR_sub_pc`; helpers `adjust1`, `adjust2`, `pullX`, `deg_of_card`).
- **`split_noop_{D_noH1, E_noH1, D_H1, E_H1} : S_<leaf> ↔ S_<parent>`** for
  `…no_h1__no_pair_rigid` (D, E) and `…__rest__r__r__r__r` (D, E). The forward direction is
  `h n hn G ⟨hG, not_pr_of_not_pc G hG.<path>⟩` with `hG` the parent body, so it is the class
  inclusion parent ⊆ remainder and does not use the `pair_rigid` sibling. Paths to the PC+
  conjunct: `.1.1.2.1` (no-H1 parents), `.1.1.1.1.1.1.1.1.2.1` (H1 parents).
- **`notPC_phantom (G) : ¬ PC+ → ∀ u v, u ≠ v → ∃ K, ¬ Nonempty (G ≃g K) ∧ (∃ τ, ∀ x, deg_G x = deg_K (τ x)) ∧ (∃ a c, a ≠ c ∧ Nonempty (K − a ≃g G − u) ∧ Nonempty (K − c ≃g G − v)) ∧ ∀ p, p.1 ≠ p.2 → Nonempty (K − p ≃g G − {u,v}) → ∃ q, (q.1 ≠ q.2 ∧ Nonempty (G − q ≃g G − {u,v})) ∧ pt K G p q`**.
  The usable normal form of the PC+ conjunct on every leaf.
- Helpers: `mainK` (round-58 `mainB` with the hypomorph replaced by a graph with the degree
  sequence of `G` and two cards at distinct vertices), `edges_eq_of_degBij` (handshake),
  `two_cards` (equal counts of one pointed type transfer "two cards isomorphic to `G − x`"),
  `two_distinct`, `typed_pairs` (H2 and H3 force every pair of `K` in the 2-card class to be
  `G`-typed; weighted double count over ℚ), `pt_*`.
- `threeCard_reconstructible` (optional, see the end).

## Why (short)

¬PC+ at `(u, v)` supplies `K ≇ G` with the degree and neighbour-degree-sum multisets of `G`, the
pointed-type counts of the 2-card class of `{u, v}` and its 2-card count. From H2 at `(z, s)` and
`(s, z)`, `K` has cards `K − a ≅ G − z`, `K − c ≅ G − s`; if `a = c` is forced then `G − z ≅ G − s`,
`G` has two pairs of that type with different first vertices, and the count gives `K` a second one
(`two_cards`). Then `f = e_s ∘ e_z⁻¹ : G − {z, r} → G − {v, s}` with `r = e_z(c)`, `v = e_s(a)` lies
in the degree window (edge counts) and preserves isolated degrees (degree multiset). If PR held at
`(s, z)`, `e_z⁻¹ ∪ {z ↦ a}` would be an isomorphism `G → K`. The source form needs `K − c` to be a
card of `G` for the prescribed `c = e_z⁻¹(r)`: that is `typed_pairs`; the case `K − c ≅ G − z` is
repaired by `two_cards` in the other direction. For PR-plus, pull `K` back along the filled `e_z⁻¹`
and move the degree bijection so that it sends `z ↦ a`, `s ↦ c` (`adjust2`).

So the coincidence of ¬PR is the trace of the PC+ phantom on two cards. This agrees with the title
of `phantom_and_mate` ("a phantom at every vertex pair") and with the script data of rounds 58 and
59 (the three witnesses whose PH column was evaluated, `I_NtmP]ug`, `H^ooXKN`, `Gd[ci[`, lie in PH).

## Kill test, clause by clause (paper; only the PC+ row is compiled)

¬PR's coincidence: `c = (z, r; v, s; f)`, `f : G − {z,r} ≅ G − {v,s}`, `a := deg r − [z~r] − deg s ∈ {−1, 0}`
(then `deg v − [v~s] = deg z + a` by the edge counts of the two 2-cards), isolated degrees
preserved, `f ∪ {z ↦ v}` not an isomorphism `G − r → G − s`.

| Clause | Shape it speaks about | Does `c` fall under it? |
|---|---|---|
| pure degree class | pairs with `deg x = deg x′ = deg u`, compares `x~y` with `x′~y′` | Only if degrees match and `[z~r] ≠ [v~s]`. Negated in the leaf: asserts an impure coincidence, no constraint on `c`. |
| GLUE | unique copy of `G − u − v`, factorising automorphisms | `{z,r} ≠ {v,s}`: a second copy. `r = s, v = z`: an automorphism moving `N(z)`. Both consistent; existential on both sides. |
| P (`level_half_pure`) | coincidences from `(u, y)` to `(x′, y′)` with `deg x′ = deg u` | Different degree guard. Negated: existence only. |
| N (`two_card_narrow`), US | 1-card isomorphisms `G − u ≅ G − u′` | `c` is bad iff `f` does **not** lift to such a map; these clauses do not see non-lifting 2-card maps. |
| T+, T | counts of unexplained pairs in the 2-card class of `{u, v}` | `(z, r)` lies in the class of `{v, s}`; membership in S1 depends on pointed types. Negated: a lower bound on S1 or a degree-moving automorphism. |
| W3 | triples with `G − {p1,p2} ≅ G − {u,v}`, `p3 ↦ w`, window on `deg p1` vs `deg v` | Yes in shape: `p = (z, r, w0)` meets the isomorphism and window parts of T1 at `(u, v, w) = (s, v, f w0)`. Mate exclusion not determined. Negated: lower bound or window failure. |
| **PC+** | a graph `K` with the 2-card-class statistics of `{u, v}` | **`c` is produced by it**, at `(u, v) = (z, s)` (target) and `(z, r)` (source). Compiled. |
| BS4 | one graph `D`; each `D`-edge `wy` needs `G − {w,y1} ≅ G − {y,w1}` in the flip window | `c` feeds the pair `zs` only when `a = 0 ∧ z~s` or `a = −1 ∧ z≁s`. Negated: one `D` exists. |
| DWC1, WR, H1 layer | walk vectors, involutions | no pair-card content |

Every ancestor clause is the negation of a sufficient condition, hence an existence statement, and
so is ¬PR. No clause forbids a coincidence; a contradiction would need a rigidity theorem.

## The screen for later side classes

A criterion whose reconstruction proof uses of the hypomorph only (a) its degree multiset, (b) two
cards at distinct vertices, (c) the pointed-type and 2-card counts of one 2-card class, is
contained in PC+ and is empty on all four leaves; test a candidate against `notPC_phantom`. PR,
PR-plus and round 58's "virtual degree sequence" fail it. The first rung that the screen does not
kill uses three cards (`PRk 1` of `r59_prplus`, `threeCard` below), counts across two 2-card
classes, or ties the per-pair phantoms `K_{uv}` to the single BS4 mate.

## Gate-shaped candidates

None from this line, and a recommendation against the four `r59_prplus` bundles. Suggested ledger
note (not run): a `dead-end` on the four open leaves, reason `other`: "PR and PR-plus ⊆
slice_determined, so their negations follow from the PC+ conjunct (r59_clauses, compiled
locally)". The checked `pair_rigid` / `pr` siblings stay valid; they are subclasses of a checked class.

## Optional candidate (definitional; not recommended as a split)

`threeCard_reconstructible : Recon.ClassReconstructible (fun n G => ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ∀ K, (∃ τ, ∀ x, deg_G x = deg_K (τ x)) → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Nonempty (K − a ≃g G − u) ∧ Nonempty (K − b ≃g G − v) ∧ Nonempty (K − c ≃g G − w)) → Nonempty (G ≃g K))`
compiles (ten lines): "existential reconstruction number ≤ 3 with the degree sequence"
(Harary–Plantholt 1985; Bollobás 1990: almost every graph has reconstruction number 3; both
UNVERIFIED here). I could not derive its negation from PC+: on paper `K_{uv}` has a third card
`G − w` exactly when `w` lies in a pair whose 2-card is `G − u − v`. Whether leaf ∧ this class is
empty is not decided. The class is true by definition, so it does not shrink the hard part.

## Exact blocker (one)

Unchanged from before round 58, now with a normal form: for each leaf line,
`Recon.ClassReconstructible (fun n G => <parent body>)`, where the parent body gives, by
`notPC_phantom`, at every pair `u ≠ v` a graph `K ≇ G` with the degree sequence of `G`, cards
`G − u`, `G − v` at distinct vertices and `G`-typed pairs throughout the 2-card class of `{u, v}`.
The first statement that is not subsumed, fully quantified and **open**:

`∀ n (G : SimpleGraph (Fin n)), <parent body> → ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ∀ K : SimpleGraph (Fin n), (∃ τ : Fin n ≃ Fin n, ∀ x, (G.neighborSet x).ncard = (K.neighborSet (τ x)).ncard) → (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Nonempty (K.induce {a}ᶜ ≃g G.induce {u}ᶜ) ∧ Nonempty (K.induce {b}ᶜ ≃g G.induce {v}ᶜ) ∧ Nonempty (K.induce {c}ᶜ ≃g G.induce {w}ᶜ)) → Nonempty (G ≃g K)`.

With `threeCard_reconstructible` it would close the leaf. I have no argument for it and none
against it; no leaf member is known to test it on. It implies the leaf statement and is not known
to be weaker than it.
