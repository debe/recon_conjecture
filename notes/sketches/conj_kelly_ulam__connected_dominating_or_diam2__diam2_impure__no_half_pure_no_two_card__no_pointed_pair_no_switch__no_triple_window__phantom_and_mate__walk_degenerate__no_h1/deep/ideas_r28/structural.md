# r28b ideas for N = `<S>__no_h1`: structural / card-level angle

Ideator, 2026-12-13. **Paper only. Nothing here is checked; nothing was compiled; no graph was enumerated.**
S = `…__walk_degenerate`, N = S ∧ no integral-H1 involution. G ∈ N, K an aligned hypomorph (K − v ≅ G − v via
θ_v, a permutation fixing v), Δ = A_K − A_G, 𝒰 = span(walk vectors, degree-class indicators), Γ = Aut(G).
(R) = rows of Δ ⊥ 𝒰 (inside checked `pm_rows`, hr1/hr2); (R_c) = card rows δ_x ⊥ 𝒰(G − x) with the sign
pattern (inline in checked `L_…walk_rigid_apex`, l. 143–286). Read: rounds/28, r28 map/ranking, desk dead ends, t2
§1–5/7/10, r14-t1 (`…phantom_and_mate/t1.md`) §1–4, card_maps_beyond_counts, h1_consistency handoff, PM proof.

## 0. Answers to the two questions (negative, but they decide where the ideas act)

**F1 (paper, 3 lines). For Aut(G) = 1 the no_h1 conjunct is vacuous.** τ = id is an involutive automorphism;
H1 for id says every integer f ⊥ 𝒰 is 0, which ¬DWC1 (in S) refutes. So N ∩ {Γ = 1} = S ∩ {Γ = 1}.
**F2 (paper, t2 §4–5). Γ enters the Δ analysis only through 𝒰 ⊆ Fix(Γ):** symmetry enlarges 𝒰^⊥ and never
constrains a row of Δ; an involution failing H1 gives no block law (K need not be τ-invariant). **So the Γ
trichotomy (trivial / involution failing H1 / odd order) has no child closable from checked steps**: every checked
symmetric tool assumes H1, and the Γ = 1 child is S's asymmetric part unchanged. The informative split is 𝒰 vs
Fix(Γ) (Idea 2); the only child closable from checked steps today is Idea 1.
**F3 (question ii; paper).** The composites ρ_xy = θ_y⁻¹θ_x are corank-2 partial automorphisms
G − {x, θ_x⁻¹y} ≅ G − {θ_y⁻¹x, y} (r14-t1 Lemma 2.1; generic). Graph-specific addition: *if some ρ_xy (x ≠ y)
lies in Aut(G), then θ_x is an isomorphism G → K.* θ_x = θ_yρ preserves every pair avoiding x and every pair
avoiding ρ⁻¹y = θ_x⁻¹y ≠ x; the one pair left is fixed by the edge count (checked `kelly_edge_count`). It fails
for tournaments exactly at Stockmeyer's antipodal pairs (r14-t1 §0). But if every isomorphism between 2-deleted
subgraphs extended to some γ ∈ Γ, γ would map {u, y} onto {x′, y′} preserving adjacency, and ¬pointed_pair,
¬half_pure would fail (mechanism of the judge's `pointed_of_tb`). So every member of S has an exotic
(non-Γ-induced) adjacency-flipping 2-card coincidence at every vertex.
**Verdict on (ii):** compositions force no automorphism-like structure; ¬H1 (about 𝒰 only) meets the card maps
only through (R) and (R_c). All three ideas act on rows.

## Idea 1: RowH1, a sign-restricted H1, and a forest child closable now

**Idea.** In the checked PM proof, H1 is used once: `pm_rows` turns it into `hr` (the rows of *this* Δ are
τ-antisymmetric), and `pm_blocks`, `switch_clause` and `forest_cut` take it from there. A row of Δ is not an
arbitrary vector of 𝒰^⊥: row u is 0 at u, lies in {0, −1} on N(u) and in {0, 1} off N[u] (pattern S, t2 §1).
So H1 can be weakened to *RowH1(τ)*: every sign-patterned integer f ⊥ 𝒰 is τ-antisymmetric. H1 implies RowH1.
¬H1 does not imply ¬RowH1: when H1 fails, the extra directions Fix(τ) ∩ 𝒰^⊥ ≠ 0 need not fit inside a single
row's sign cone (Lemma S / Tucker, t2 §3.1, is a per-row cone condition). So N ∧ RowH1 is the H1-free part where
PM's normal form G^Q still holds.
**First formal obligation (reduction of N, two children, kernel proof = `by_cases` as in `r28_judge_tb.lean`).**
```
RowH1 G τ := ∀ w : ℕ → Fin n → ℤ, (∀ x, w 0 x = 1) → (∀ k x, w (k+1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y) →
  ∀ u : Fin n, ∀ f : Fin n → ℤ, f u = 0 → (∀ y, G.Adj u y → f y = 0 ∨ f y = -1) →
  (∀ y, y ≠ u → ¬ G.Adj u y → f y = 0 ∨ f y = 1) → (∀ k, ∑ x, f x * w k x = 0) →
  (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0) → ∀ x, f (τ x) = -f x
child a: N_body ∧ ∃ τ, (∀ x, τ (τ x) = x) ∧ (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ RowH1 G τ ∧ (M τ).IsAcyclic
child b: N_body ∧ ¬ (same ∃)        -- M verbatim from S_found_matching_twist_normal_form.lean
```
L_a: copy `pm_rows` (60 lines), replace `hP` by RowH1, and supply the sign pattern of `r u` (3 cases). Then
apply `pm_blocks`, `switch_clause` and `forest_cut` from the checked file, and finish as in `forest_reconstruct`.
**Wall avoided.** Dead end 2 (Δ = 0 ceiling): the conclusion is K = π_S G, not K = G. W1: walk data only certify
antisymmetry; integrality does the rest (PM.1).
**Graph-specific step.** PM.1 forces Δ_{x,τx} = 0, so a pair's inner edge cannot flip. Stockmeyer's tournaments
flip exactly that arc (card_maps §2.1).
**Odds.** Child a compiles ~85%, one sitting. Bookkeeping; RowH1 ∖ H1 ∩ S unknown; conjecture progress 0.
**Kill (one sitting).** A paper check shows every integral f ∈ Fix(τ) ∩ 𝒰^⊥ is a ℤ-combination of
sign-patterned rows at *one* vertex (then RowH1 ⇔ H1 and child a is h1_forest relabelled). Stop and do not submit.

## Idea 2: cell-balanced partitions, the H1-free normal form, and permutation-voltage forests (RBF)

**Idea.** Replace the τ-orbits by any colouring c whose cell indicators lie in 𝒰 (integral form: every integer
f ⊥ 𝒰, or every sign-patterned one as in Idea 1, sums to 0 on each cell). By (R), every aligned K then has
|N_K(x) ∩ C| = |N_G(x) ∩ C| for all x and all cells C. If c is equitable for G, it is equitable for K with the
same parameters.
**Normal form without H1 (paper):** K re-wires G's biregular blocks (same block degrees; degree-0 and full blocks
unchanged). Under H1 the only re-wirable blocks are matchings between 2-cells, which gives G^Q.
- 𝒰 ⊆ ℝ^c for every equitable c, so the hypothesis means 𝒰 = ℝ^c, c the stable partition (SC, t2 §6).
- If every cell has size ≤ 2, the product of the cell transpositions is an automorphism with integral H1 (t2
  §5.1 converse: a block between cells of size ≤ 2 is empty, complete or a matching). So **in N, every
  cell-balanced equitable partition has a cell of size ≥ 3**.
- With c = Γ-orbits this gives the useful Γ-split: N_OC (𝒰 = Fix Γ, so some orbit has ≥ 3 vertices) and N_acc
  (𝒰 ⊊ Fix Γ; this contains every asymmetric member by F1 and ¬DWC1).
**RBF (permutation-voltage forest; paper argument).** Suppose c is equitable and cell-balanced, each cell is
internally empty or complete, and each block has G-degree 0, full, or (|C| = |C′| and degree 1 or |C| − 1). If
the graph on cells joined by blocks of degree 1 or |C| − 1 is acyclic, then G is reconstructible.
- In K, inner graphs of degree 0 or |C| − 1 and blocks of degree 0 or full are unique; a (1,1)-biregular block
  is a bijection m_K : C → C′ (degree |C| − 1: its complement). Root each tree, set π_{C′} := m_K π_C m_G⁻¹:
  K = πG with π ∈ ∏ Sym(C), so K ≅ G.
- RBF contains h1_forest (c = τ-orbits) and Idea 1 child a; in N it needs a cell ≥ 3 (S_k-voltages, k ≥ 3).
**First formal obligation.**
(1) `cell_count_transfer`: from copied `pm_rows` internals (hr1, hr2) and cell-balance, every aligned K satisfies
`{y | K.Adj x y ∧ c y = c z}.ncard = {y | G.Adj x y ∧ c y = c z}.ncard`.
(2) Split N into N ∧ RBF (closed by `rbf_reconstructible`) and N ∧ ¬RBF. RBF body (draft, not elaborated):
`∃ c : Fin n → Fin n, Equitable G c ∧ CellBalanced G c ∧ MatchingType G c ∧ (cellGraph G c).IsAcyclic`.
Equitable: c x = c x′ → `{y | G.Adj x y ∧ c y = c z}.ncard` agrees; CellBalanced: the H1-style ∀ w f clause
concluding `∑ x, Set.indicator {y | c y = c z} f x = 0`; cellGraph on colour values, a ~ b iff the block has
matching type. Pattern for the rooted construction: `forest_cut` in the checked file.
**Wall avoided.** W2/W3: the conclusion is K = πG with π ∈ Π (no Δ = 0 claim and no separating count). W1: walk
data enter only as the span hypothesis; uniqueness of degree-0, full and matching structures does the rest.
**Graph-specific step.** A regular simple graph on a cell, or a block of degree 0 or full, is unique. For
tournaments it is not: a 3-cell has two regular orientations, which is a twist inside a cell, Stockmeyer-like.
For 3-graphs the blocks are 3-partite with many realisations of the same degrees. Both counterexample families
escape exactly here.
**Odds.** (1) ~80%; RBF ~45% in 1–2 sittings (the rooted permutation is the work). RBF ∩ N non-empty: unknown,
≤ 30%. Conjecture progress 0. Value: an H1-free normal form and a frozen N_OC target (cyclic S_k-voltages = ML).
**Kill (one sitting).** ¬pointed_pair or ¬two_card (handoff rows 5–6) force matching-type blocks into cells of
size ≤ 2 (RBF ∩ N = ∅); then keep only (1) and the "some cell ≥ 3" lemma as structural facts.

## Idea 3: a card-level involution certificate (CPM), the first non-twin "WR modulo Aut(G − x)"

**Idea.** Symmetry that G lacks can live on a card, and this is where N_acc (asymmetric G) still has structure.
In S, ¬WR gives every card G − x a non-zero admissible δ (sign pattern at x, balanced on card-degree classes,
⊥ card walks), so every card is walk-degenerate relative to N(x).
- If at some x the card C = G − x has an involutive automorphism τ_x with *card* integral H1, the true card row
  δ_x = 1_{N′} − 1_N is τ_x-antisymmetric, so N′ = π_A N for a set A of *split* pairs {a, τ_x a} (x ~ a,
  x ≁ τ_x a); sign and antisymmetry force δ = 0 on fixed points and unsplit pairs.
- If every component of the card's matching graph M_{τ_x} contains at most one split pair, take B = the union of
  the components that meet A. By card PM.2 (π_B C = C^{δ(B)} with δ(B) = ∅), π_B ∈ Aut(C), and π_B N = N′.
- Hence K ≅ C + (x joined to N′) ≅ G. This is t2's WRT endgame (§3.5) with twin permutations replaced by a card
  partial swap. t2 declined the "up to Aut(G − x)" form for lack of a certificate; card-H1 is one.
**Observation (paper):** a split pair at x is exactly a ¬pointed_pair witness at u = x (j = deg τ_x a;
G − {x, a} ≅ G − {x, τ_x a} by τ_x; deg a = j + 1). So card involutions are a natural source of S's degree-gap
witnesses (h1_consistency row 6); CPM is not killed by ¬pointed_pair, and ¬two_card at {x, a} is automatic.
**First formal obligation.** The class, G-only. Its walk and degree clauses are copied from S's ¬WR conjunct
(draft, not elaborated):
```
CPM G := ∃ x : Fin n, ∃ τ : Fin n ≃ Fin n, τ x = x ∧ (∀ y, τ (τ y) = y) ∧
  (∀ y z, y ≠ x → z ≠ x → (G.Adj (τ y) (τ z) ↔ G.Adj y z)) ∧
  (∀ w : ℕ → Fin n → ℤ, (∀ y, w 0 y = 1) → (∀ k y, w (k+1) y = ∑ z, Set.indicator {z | G.Adj y z ∧ y ≠ x ∧ z ≠ x} (w k) z) →
    ∀ f : Fin n → ℤ, f x = 0 → (∀ k, ∑ y, f y * w k y = 0) →
    (∀ j : ℕ, ∑ y, Set.indicator {y | {z | G.Adj y z ∧ z ≠ x}.ncard = j} f y = 0) → ∀ y, f (τ y) = -f y) ∧
  (∀ a b, (G.Adj x a ↔ ¬ G.Adj x (τ a)) → (G.Adj x b ↔ ¬ G.Adj x (τ b)) →
    Relation.ReflTransGen (fun p q => p ≠ x ∧ q ≠ x ∧ τ p ≠ p ∧ τ q ≠ q ∧ q ≠ p ∧ q ≠ τ p ∧
      ¬ (G.Adj p q ↔ G.Adj p (τ q))) a b → b = a ∨ b = τ a)
```
Then `cpm_reconstructible : ClassReconstructible CPM` and the split N ∧ CPM / N ∧ ¬CPM. Steps: (R_c) copied
from the checked WR proof; antisymmetry gives N′ = π_A N; card PM.2 (pattern `switch_clause`, x fixed); the
extension isomorphism. Estimate 250–400 lines.
**Wall avoided.** W5 (map propagation, chart agreement): one card and its linear data only, with no card map
compared across holes. W2: the conclusion comes through g ∈ Aut(C), not through Δ = 0. W0/F1: it does not use
¬H1 at all, so it applies to asymmetric G.
**Graph-specific step.** δ_x is a vertex vector only because the link of x is a vertex set. Kocay's 3-graphs put
the twist in the link, which is a graph (card_maps §2.2). (R_c) uses the symmetric walk ties (Hagos, A = Aᵀ;
t1 §3), which tournaments lack.
**Odds.** Compiles ~55% (two sittings); CPM ∩ N non-empty ~30% (judgement); conjecture progress 0. Relaxing
"≤ 1 split pair per component" leads straight back to signed covers (card ML).
**Kill (one sitting).** Diam ≤ 2, ¬switch or ¬two_card force two split pairs in one component at every card-H1
apex (paper); or card PM.2 does not transfer to `G.induce {x}ᶜ` in one compile session. Record and stop.

## Ranking (my judgement)

1. **CPM (Idea 3).** The only idea aimed at N_acc (all asymmetric members); needs no symmetry of G, explains S's
   pointed-pair witnesses, avoids W5. Open risk: emptiness.
2. **RBF (Idea 2).** It gives the H1-free normal form (K re-wires biregular blocks) and the Γ-split N_OC / N_acc;
   it closes the k-fold forest corner.
3. **RowH1 (Idea 1).** The only child closable from checked helpers today, at ~85%. It is pure bookkeeping, so
   run it only as a warm-up, or merge it into RBF.

None of the three touches the generic core: an asymmetric G whose cards have no H1 involution and whose 𝒰 is not
a partition space. Not recommended: the Γ trichotomy as stated (F2), holonomy compositions (F3), anything that
needs Δ = 0.
