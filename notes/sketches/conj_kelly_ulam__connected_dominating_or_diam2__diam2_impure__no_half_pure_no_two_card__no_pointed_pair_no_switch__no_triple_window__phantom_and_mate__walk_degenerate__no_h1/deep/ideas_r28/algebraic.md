# r28b ideas for N = `<S>__no_h1`: algebraic / spectral angle

Ideator (algebraic), 2026-12-13. **Nothing here is checked; all arguments are paper, mine, unrefereed; no graph
was enumerated or sampled.** S, N as in `notes/rounds/28.md`; 𝒰 = 𝒲 + 𝒟 (walk span + degree-class
indicators); (R) = "every row of Δ = A_K − A_G is ⊥ 𝒰 for an aligned hypomorph K". (R) is literally `pm_rows`, lines 8–69
of `Checked/L_found_matching_twist_normal_form.lean` (`hww`, `hr1`, `hr2`): τ and H1 enter only on the
last line (`exact hP …`), so a τ-free `rows_perp` is a copy of that block. Sibling `structural.md` Idea 2 (RBF,
cell-balanced equitable partitions) overlaps my §0 on orbits; I do not repeat it.

## 0. What produces corank ≥ 2 without H1 (the map)

- **Direction.** For τ ∈ Aut G, 𝒰 ⊆ Fix τ, so Anti τ ⊆ 𝒰^⊥ *always*. "Anti τ ⊋ 𝒰^⊥" is impossible; H1 ⟺
  Anti τ = 𝒰^⊥, and H1 fails exactly when 𝒰^⊥ ⊋ Anti τ, i.e. the τ-invariant accident 𝒰^⊥ ∩ Fix τ ≠ 0.
- **Spectral form.** H1 ⟺ 𝒰 is A-invariant and the reflection R_𝒰 = 2P_𝒰 − I is a permutation matrix (it
  then commutes with A, so it is an involutive automorphism with Fix = 𝒰). If 𝒰 is A-invariant, R_𝒰 is an
  orthogonal "automorphism" of both A_G and A_K (A_K agrees with A_G on 𝒰). So the real content of H1 is
  integrality of R_𝒰; this is Prop AV (t2 §4.2) in spectral clothing: real symmetry is free, 0/1 is not.
- **Swap lemma (paper, from checked pieces).** If G − u ≅ G − v then K := G.comap (swap u v) is an aligned
  hypomorph (Lemma SH, t3), and `hww` in `pm_rows` gives w_k(u) = w_k(v); with `deg_T0`, e_u − e_v ∈ 𝒰^⊥. Row u
  of (R) for this K gives d_uv := 1_{N(v)∖u} − 1_{N(u)∖v} ∈ 𝒰^⊥. So, with π_rs = card classes (removal
  similarity), π_w = walk-and-degree classes, π_orb = Aut-orbits:  **𝒰 ⊆ ℝ^{π_w} ⊆ ℝ^{π_rs} ⊆ Fix Γ ⊆ Fix τ.**

| gap | meaning | literature | in N lands in |
|---|---|---|---|
| g1 = ℝ^{π_w} ⊖ 𝒰 | walk/degree level sets not linearly spanned; quotient eigenvalue not main | Rowlinson 2007 (main eigenvalues; rank W ≤ #cells of an equitable partition) [read, via options_algebraic O3] | ¬DC (§1 c) |
| g2 = ℝ^{π_rs} ⊖ ℝ^{π_w} | walk-equivalent vertices with different cards (cospectral, not removal-similar) | Godsil–Smith, strongly cospectral vertices, arXiv:1709.07975 UNVERIFIED | ¬DC (§1 c); Idea 2 if on τ-fixed points |
| g3 = Fix Γ ⊖ ℝ^{π_rs} | pseudosimilar vertices (removal-similar, not similar) | Godsil–Kocay JCTB 1982 [sec]; Kimble–Schwenk–Stockmeyer JGT 5 (1981) [sec] | DC-large (§1 b) or ¬DC |
| orbit ≥ 3 | Γ-orbit of size ≥ 3: ℤ₃, S₃ (non-commuting involutions), multiplier groups (Paley-type SRG − v), twin class ≥ 3 | Cvetković–Fowler: #main eigenvalues ≤ #orbits [sec] | DC-large (§1 b) |
| Γ = 1 | asymmetric, corank ≥ 2 by accident only; non-controllable | Godsil, Ann. Comb. 16 (2012) [abs]; O'Rourke–Touri arXiv:1511.05080 [abs] | ¬DC; Idea 3 |

H1 for some τ ⟺ g1 = g2 = g3 = 0 and every Γ-orbit has size ≤ 2 (then the product of orbit transpositions is
τ; t2 §5.1 converse). Any D inside one walk-and-degree class (e.g. a Godsil–McKay set) puts its zero-sum space
(dim |D|−1) in 𝒰^⊥: three walk-equivalent vertices already give corank ≥ 2. GM mates are cospectral, not aligned.

## Idea 1 (rank 1): the deck-native replacement of H1, DC, and the trichotomy of N

**Idea.** H1 asks an automorphism to explain 𝒰^⊥; replace it by the deck's own symmetry. **DC** := every integer
f ⊥ 𝒰 sums to 0 on every card class (𝒰 = ℝ^{π_rs}). (i) H1 ⇒ DC (card classes are τ-invariant, f is
τ-antisymmetric). (ii) DC ⇒ π_rs is equitable: apply DC to row u of (R) for the swap hypomorph of u ~ v:
|N(u) ∩ C| = |N(v) ∩ C| for every card class C (swap u v preserves C). No equitability hypothesis is needed,
unlike t2 §6/RBF. (iii) DC ∧ all card classes ≤ 2 ⇒ H1: τ := swap within each 2-class; for 2-classes
{x,x′}, {y,y′} with a=[xy], b=[xy′], c=[x′y], d=[x′y′], (ii) gives a+b = c+d and a+c = b+d, so b = c, a = d,
so τ ∈ Aut; DC gives f(x′) = −f(x) and f = 0 on singleton classes. So **H1 = DC ∧ (card classes ≤ 2)**,
and in N the H1-type layer is exactly "DC with a card class of ≥ 3 vertices".
**First formal obligation** (reduction `R_<N>_r1`, three children; kernel: `by_cases` twice, as in r28's `split`).
With W(w) := `(∀ x, w 0 x = 1) → (∀ (k : ℕ) (x : Fin n), w (k + 1) x = ∑ y, Set.indicator (G.neighborSet x) (w k) y)`,
P(f,w) := `(∀ k : ℕ, ∑ x, f x * w k x = 0) → (∀ j : ℕ, ∑ x, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} f x = 0)`,
cls x := `{y : Fin n | Nonempty (G.induce ({x}ᶜ : Set (Fin n)) ≃g G.induce ({y}ᶜ : Set (Fin n)))}`:
```lean
DC n G    := ∀ w : ℕ → Fin n → ℤ, W(w) → ∀ f : Fin n → ℤ, P(f,w) → ∀ x : Fin n, ∑ y, Set.indicator (cls x) f y = 0
-- child a (lemma, standalone):  __dc_small_h1
∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), DC n G → (∀ x : Fin n, (cls x).ncard ≤ 2) → H1 n G
-- H1 n G := the `∃ τ : Fin n ≃ Fin n, …` conjunct of S_<N> verbatim (without its `¬`)
-- child b:  __dc_large   Recon.ClassReconstructible (fun n G => N_body ∧ DC n G ∧ ∃ x, 2 < (cls x).ncard)
-- child c:  __not_dc     Recon.ClassReconstructible (fun n G => N_body ∧ ¬ DC n G)
```
Child a's proof: `rows_perp` (copy of `hr1`/`hr2`), card isos K − x ≅ G − x for K = G.comap (swap u v)
(`Equiv.subtypeEquiv`, the pattern in `forest_reconstruct`), equitability, τ from `Small`, the 2×2 `omega` step.
**Walls avoided.** W0: every case has a kernel-checked home. Dead end 1 / W2: no vertexwise tie beyond 𝒰 is
claimed; card indicators enter 𝒰 *by hypothesis*, and DC is Π-invariant (coset freedom). W1: no G–K walk tie
is needed to separate anything; this only sorts graphs.
**Graph-specific step.** (R) (symmetric A, Theorem H), and symmetry of adjacency in the 2×2 step. For tournaments
(R) fails (t2 §8; Stockmeyer pairs put Δ inside a pair); 3-uniform hypergraphs have no walk span; infinite trees
have infinite card classes. The swap/coset part (Lemma SH) is universal and carries no weight.
**Odds.** Child a compiles: ~65% (250–450 lines). R-file: ~90%. Progress on the conjecture: none; value is a
canonical, deck-recognizable split: b = "symmetric-like" layer (orbits ≥ 3, twin classes ≥ 3, pseudosimilar
triples, the Paley-type SRG − v face *if* it lies in S, UNVERIFIED), c = genuine accident (g1, g2, Γ = 1).
RBF (sibling) applies inside b with c := card class, equitability now free by (ii).
**Kill (one sitting).** If `rows_perp` does not transfer to K = G.comap (swap u v) (it should: only card isos
are used), or if `Small` ⇒ well-defined τ exceeds ~400 lines, restate child a with an explicit pairing
p (`∀ x y, y ∈ cls x → y = x ∨ y = p x`). A referee flaw in (ii) or (iii) kills the idea.

## Idea 2 (rank 2): relative H1 off a rigid fixed set (RH1), an H1-free extension of h1_forest

**Idea.** In N every involution τ ∈ Aut has a τ-invariant accident 𝒰^⊥ ∩ Fix τ ≠ 0 (§0). Suppose that accident
lives on a set B of τ-fixed points: every f ⊥ 𝒰 is antisymmetric off B. Then (paper): for x ∈ B, y ∉ B,
Δ_{x,τy} = −Δ_{x,y} while x sees y and τy alike (τx = x), so the sign pattern forces Δ_{x,y} = 0; hence row x
of Δ is supported in B, and if no sign-patterned 0/±1 row ⊥ 𝒰 at x is supported in B∖x ("B-rigid"; automatic
when |B| ≤ 2, since rows sum to 0), row x vanishes; by symmetry of Δ so does column x. Then `hr` (full
antisymmetry) holds for every u, x, and the **checked, H1-free** lemmas `pm_blocks`, `switch_clause`,
`forest_cut`, `forest_reconstruct` (`L_found_matching_twist_normal_form.lean:72–267`, hypotheses read: none
takes hP) finish: K = G^Q, Q a cut when M_τ is acyclic.
**First formal obligation** (standalone class; then split N or child c by `by_cases RH1`):
```lean
Recon.ClassReconstructible (fun n G => ∃ τ : Fin n ≃ Fin n, ∃ B : Finset (Fin n), (∀ x, τ (τ x) = x) ∧
  (∀ x y, G.Adj (τ x) (τ y) ↔ G.Adj x y) ∧ (∀ b ∈ B, τ b = b) ∧
  (∀ w : ℕ → Fin n → ℤ, W(w) → ∀ f : Fin n → ℤ, P(f,w) → ∀ x, x ∉ B → f (τ x) = -f x) ∧
  (∀ w : ℕ → Fin n → ℤ, W(w) → ∀ x ∈ B, ∀ δ : Fin n → ℤ, (∀ y, y ∉ B → δ y = 0) → δ x = 0 →
     (∀ y, G.Adj x y → δ y = 0 ∨ δ y = -1) → (∀ y, ¬ G.Adj x y → δ y = 0 ∨ δ y = 1) → P(δ,w) → δ = 0) ∧
  (SimpleGraph.fromRel (fun i j : Fin n => i < τ i ∧ j < τ j ∧ ¬ (G.Adj i j ↔ G.Adj i (τ j)))).IsAcyclic)
```
B = ∅ is exactly h1_forest. With |B| = 2, B = {a, b}: corank = |I| + 1, a, b walk-equivalent fixed points; in N
they are not twins (else τ·(a b) is an H1 involution) and, by Idea 1 (iii), not a DC 2-class, so RH1 ∩ N sits in
child c (g2 or g3 on fixed points). Relation to sibling's RowH1: RH1 gets `hr` from the *symmetry* of Δ
(columns at B), not from a hypothesis on all admissible rows; the two are complementary.
**Walls avoided.** W5/ML: no card map is needed; acyclic M_τ only. W2: conclusion is K ≅ G via π_S, not Δ = 0.
**Graph-specific step.** Δ symmetric with the 0/±1 sign pattern (fixed point x sees y and τy alike ⇒ Δ_{x,y} = 0);
fails for tournaments (reversals inside pairs), irrelevant for hypergraphs (no (R)).
**Odds.** Compiles ~60% (200–350 lines on top of checked lemmas). Value: unknown; P(RH1 ∩ N ≠ ∅) ~25%
(my guess). Extensions: B with τ-pairs (M_τ gains B-vertices), or B ranked as in Idea 3 instead of rigid.
**Kill (one sitting).** A paper pass showing that in S two walk-equivalent τ-fixed points a, b are forced to be
removal-similar with DC on {a, b} (then RH1 ∩ N = ∅ by Idea 1 (iii)); build anyway only if cheap.

## Idea 3 (rank 3): rigid decks, where Δ = 0 is lossless, and an admissible-support forest (ASF)

**Idea.** If all n cards are pairwise non-isomorphic (rigid deck, RD), then Γ = 1, Π = 1, and every isomorphism
G → K of an aligned hypomorph is the identity, so **G reconstructible ⟺ every aligned hypomorph equals G**.
The twin-ceiling dead end ("Δ = 0 classes lie in removal-similar ⇒ twins") is vacuous on RD, and by sibling F1
and ¬DWC1, RD ∩ S ⊆ N ∩ ¬DC. So G-only Δ = 0 certificates are exact there. Certificate: let Adm x δ := δ x = 0,
δ ∈ {0,−1} on N(x), δ ∈ {0,1} off N[x], δ ⊥ 𝒰; Φ x y := ∃ δ, Adm x δ ∧ δ y ≠ 0. Rows of Δ are admissible
(R), so Δ_{xy} ≠ 0 ⇒ Φ x y ∧ Φ y x. If a rank r makes mutually-Φ pairs differ in rank with at most one smaller
neighbour, take x in supp Δ of maximal rank: row x has exactly one nonzero entry but sums to 0 (w₀ = 1). So Δ = 0.
Generalises GWR (t2 §9); odd cycles of Φ also force 0 (alternating signs), so only even G-alternating cycles of
mutually admissible pairs can carry Δ.
**First formal obligation** (standalone, ~200–350 lines: `rows_perp`, `Finset.exists_max_image`, DWC1 endgame):
```lean
Recon.ClassReconstructible (fun n G => ∃ r : Fin n → ℕ,
  (∀ x y, Φ x y → Φ y x → r x ≠ r y) ∧ (∀ x y y', Φ x y → Φ y x → Φ x y' → Φ y' x → r y < r x → r y' < r x → y = y'))
-- Φ x y := ∃ δ : Fin n → ℤ, δ x = 0 ∧ (∀ z, G.Adj x z → δ z = 0 ∨ δ z = -1) ∧ (∀ z, ¬ G.Adj x z → δ z = 0 ∨ δ z = 1)
--          ∧ (∀ w : ℕ → Fin n → ℤ, W(w) → ((∀ k : ℕ, ∑ z, δ z * w k z = 0) ∧ ∀ j : ℕ, ∑ z, Set.indicator {y : Fin n | (G.neighborSet y).ncard = j} δ z = 0)) ∧ δ y ≠ 0
```
**Walls.** Dead end 2: avoided by scope (stated for all G, but lossless only on RD; outside RD it lies under the
twin ceiling, as it must). W1: G-only, no G–K tie. W3: no counting beyond (R).
**Graph-specific step.** Symmetry of Δ (Δ_xy ≠ 0 gives both Φ x y and Φ y x) and zero row sums from (R); for
digraphs an arc reversal has Δ_yx = −Δ_xy and no (R), so neither input exists.
**Odds.** Compiles ~60%. Bites N: ≤ 15% (my guess): S's ¬mate and ¬pointed_pair supply many local
switches, which tend to create admissible 4-cycles.
**Kill (one sitting).** Paper pass: does the ¬mate witness D (degree-balanced local switch, ≤ 4-vertex counts
equal, G Δ D ≇ G) or ¬pointed_pair force, at every vertex, two mutually admissible rows on a G-alternating
4-cycle? If yes, ASF ∩ S = ∅: drop it.

## What stays hard, and where

- **b minus forests (transportation layer).** DC, a card class ≥ 3, equitable π_rs, and a mixed block that is
  neither homogeneous nor part of a matching forest: K re-wires biregular blocks with the same degrees. This is
  ML with S_m-valued instead of ℤ₂-valued cocycles; under H1 it shrinks to h1_cyclic. Linear tools are blind
  (Prop AV); only card maps can decide it (W5).
- **c minus RH1/ASF (accident layer).** g1/g2 accidents carried by short admissible rows on even alternating
  cycles. Godsil–McKay-type and Γ = 1 non-controllable graphs live here. Needs card data. No idea here is
  progress on the conjecture; they sort N or close fragments of it.

## Sources

Repository: `notes/rounds/28.md`; `<S>/deep/ideas/r28/{map,ranking}.md`; `<S>/t2.md` §2–§10; `desk.py status <S>`
dead ends; `notes/literature/options_algebraic.md` (O1, O3, O7); `Statements/S_<N>.lean`,
`Statements/S_found_matching_twist_normal_form.lean`; `Checked/L_found_matching_twist_normal_form.lean`
(`pm_rows`, `pm_blocks`, `switch_clause`, `forest_cut`, `forest_reconstruct`; signatures read);
sibling `structural.md` (§0, Idea 2 opening). Literature (Rowlinson 2007, Godsil 2012, O'Rourke–Touri,
Godsil–Kocay, Kimble–Schwenk–Stockmeyer, Cvetković–Fowler) as recorded, with statuses, in options_algebraic.md;
Godsil–Smith arXiv:1709.07975 from memory, UNVERIFIED; AKRV arXiv:1502.01255 via t2 §6.
