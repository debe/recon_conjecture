# Round 85, line EXTREMAL: the deck at order n adds one to the twin budget

Status words: nothing here is checked. "[local]" = compiles on this machine with standard
axioms, no gate run. "[script]" = numerical check of an identity. "[derived]" = paper only.
"[paper input]" = round 84 / notebook claim that is not compiled.

## 1. Outcome in one paragraph

The equality case p + q = n − 6 of the ring R(2,2;1,1) was not analysed further as a G-only
structure: it is excluded outright once the deck is used at order n. Kocay's lemma for two
patterns that share one vertex (lollipop C_ℓ + pendant path of p edges, and a path of q edges,
together n + 1 vertices) gives one identity more than Kelly's lemma, and on a ring it reads
δ_A(w_p)·δ_C(w_q) ≠ 0 ⇒ ℓ + p + q ≥ n + 1 at the first separating walk lengths. So the compiled
lower budget of round 84, `n ≤ e + f + 4 + p + q`, becomes `n + 1 ≤ e + f + 4 + p + q` [local].
Together with the upper moment bound (C4.10(a), [paper input], Lean Prop
`RingJointMoments (fun e f => min e f + 2)`) the window is empty at e = f = 1 [local, conditional
on that Prop]. For general e, f > 0 the window shrinks from max(e,f) values to max(e,f) − 1.

Where order-n information enters (brief rule 2): only in `glue_count_eq` (all n aligned cards,
patterns with n + 1 vertices in total). Restatement check (rule 3): the conclusions are budget
inequalities and emptiness of a ring class, not an isomorphism statement. All statements are
about the setting `RingSettingFEmpty` (aligned cards G vs G^Q, Q not a cut, H1, F = ∅): they
constrain hypothetical counterexamples and are vacuous if there are none.

## 2. Lean artifacts [local]

Rebuild: `python3 notes/sketches/conj_kelly_ulam/r85/extremal/assemble_budget.py`
Compile: `cd lean && lake env lean Recon/Scratch/r85_extremal/<file>.lean`

| File (lean/Recon/Scratch/r85_extremal/) | Imports | Result of compile (2026-12-30) |
|---|---|---|
| `glue.lean` (416 lines) | Mathlib, Recon.Basic | exit 0, 0 errors; `glue_count_eq`: propext, Classical.choice, Quot.sound |
| `bridge.lean` (904 lines) = glue + bridge | Mathlib, Recon.Basic | exit 0, 0 errors; `glue_walk_raw`: same axioms |
| `budget.lean` (4699 lines) = r84 `b2_consumer.lean` + glue + bridge + deltas | Mathlib, checked `L_kelly_hom_count`, `L_found_matching_twist_normal_form` | exit 0, 0 errors, about 9 s; four final theorems: same axioms |

Archive of the parts: `notes/sketches/conj_kelly_ulam/r85/extremal/{glue.lean, bridge_part.lean.txt,
budget_delta.lean.txt, final_delta.lean.txt, assemble_budget.py}`. Scratch files use `#print axioms`,
`variable`, `open … in`; a gate submission needs the usual reshaping.

### 2.1 Kocay's lemma for two patterns with one common vertex (`glue.lean`)

```lean
def IsHomR {U : Type} (R : U → U → Prop) (Y : SimpleGraph (Fin n)) (f : U → Fin n) : Prop :=
  ∀ a b, R a b → Y.Adj (f a) (f b)
def glueCount (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (Y : SimpleGraph (Fin n)) : ℝ :=
  ∑ f₁ : U₁ → Fin n, ∑ f₂ : U₂ → Fin n,
    if IsHomR R₁ Y f₁ ∧ IsHomR R₂ Y f₂ then (coll f₁ f₂ : ℝ) else 0   -- coll = #{(u,v) : f₁ u = f₂ v}
theorem glue_count_eq (R₁ : U₁ → U₁ → Prop) (R₂ : U₂ → U₂ → Prop) (G K : SimpleGraph (Fin n))
    (hc : ∀ z, Nonempty (Recon.card G z ≃g Recon.card K z))
    (h12 : Fintype.card U₁ + Fintype.card U₂ ≤ n + 1)
    (h1 : Fintype.card U₁ < n) (h2 : Fintype.card U₂ < n) :
    glueCount R₁ R₂ G = glueCount R₁ R₂ K
```

Proof shape: coll = h·(n − |joint image|) + J pointwise, where J = coll on pairs of injective
maps and 0 otherwise (`span_inj`: a pair with spanning joint image and a collision is a pair of
injective maps); the h-part by double counting over the avoided vertex (`weighted_sum_eq`, one
card per vertex); the J-part equals Σ_y s₁(y)·s₂(y), s_i(y) = number of injective homs through y
(`inj_pairs`, `through_eq`: total minus the count in the card at y). Self-contained: it does not
use the round 53 Scratch file. Patterns are arbitrary relations on arbitrary finite types, so the
lemma is reusable (any two graphs, trees, cycles).

### 2.2 Walk-matrix form (`bridge.lean`)

```lean
theorem glueCount_lolli_path (Y : SimpleGraph (Fin n)) (L p q : ℕ) :
    glueCount (lolliRel L p) (pathRel q) Y = gsum Y (L + 1) p q
theorem glue_walk_raw (G K : SimpleGraph (Fin n))
    (hc : ∀ v, Nonempty (Recon.card G v ≃g Recon.card K v)) (ℓ p q : ℕ) (hℓ : 3 ≤ ℓ) (hq : 0 < q)
    (h : ℓ + p + q ≤ n) : gsum G ℓ p q = gsum K ℓ p q
```

`lolliRel L p` on `Fin (L+p+1)`: cycle 0..L, pendant path L..L+p. `gsum Y ℓ p q = Σ_y H₁(y)·H₂(y)`,
H₁(y) = w_p(y)(A^ℓ)_{yy} + Σ_{k=1}^{ℓ−1} Σ_x w_p(x)(A^k)_{xy}(A^{ℓ−k})_{xy} + Σ_{d=1}^{p} Σ_x (A^ℓ)_{xx}(A^d)_{xy} w_{p−d}(y),
H₂(y) = Σ_{a=0}^{q} w_a(y) w_{q−a}(y). Tool: a transfer recursion with site weights (`Z`, `Z_eq`,
`Z_skip`, `Z_two`) that turns "homs of a path with marked positions" into matrix powers.

### 2.3 The ring (`budget.lean`, namespace `B2Ring`)

```lean
theorem glue_walk_identity : GlueWalkIdentity          -- glueSum G ℓ p q = glueSum K ℓ p q, aligned cards, ℓ+p+q ≤ n
theorem glueSum_twist … :                               -- τ-side, no deck beyond r84's aligned_diagonal
    glueSum (twist G τ Q) ℓ p q - glueSum G ℓ p q =
      ∑ k ∈ Finset.Ico 1 ℓ, ∑ x, ∑ y, walkRow G p x * pathRoot G q y * imbalance G (twist G τ Q) τ k (ℓ - k) x y
theorem ring_twin_budget_plus_unconditional :
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun n G _ _ RA RC e f => 0 < e → 0 < f →
        ∀ xt xf yt yf : Fin n, (RA true)[1]? = some xt → (RA false)[1]? = some xf →
          (RC true)[1]? = some yt → (RC false)[1]? = some yf →
          ∀ p q : ℕ, 0 < p → 0 < q →
            walkRow G p xt ≠ walkRow G p xf → (∀ k < p, walkRow G k xt = walkRow G k xf) →
            walkRow G q yt ≠ walkRow G q yf → (∀ k < q, walkRow G k yt = walkRow G k yf) →
            n + 1 ≤ e + f + 4 + p + q)
theorem ring_short_connectors_empty_of_moments :
    ProductPatternRing.RingJointMoments (fun e f => min e f + 2) →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → max e f ≤ 1 → False)
theorem ring_empty_of_moments_plus :
    ProductPatternRing.RingJointMoments (fun e f => e + f + 1) →
    ProductPatternRing.RingSettingFEmpty (fun p q _ _ => p = 2 ∧ q = 2)
      (fun _ _ _ _ _ _ e f => 0 < e → 0 < f → False)
```

`ring_twin_budget_plus_unconditional` has no hypothesis beyond the setting. The other two are
conditional on a `RingJointMoments` Prop, which is a statement-only Prop from round 84:
range `min e f + 2` is C4.10(a) [paper input; round 84 review: re-derived, script-tested at
(0,0),(1,1),(0,1),(1,2)]; range `e + f + 1` is OPEN for max(e,f) ≥ 2 (round 84 needed `e + f + 2`).

Signs (review point 3): the product pattern (V) is not assumed. The proof of
`ring_twin_budget_plus` goes through the compiled `weight_slice`, `sign_split`,
`four_extract_gen` (with `rooted_slot_balance` from aligned cards), `twin_slot`, `sign_cases`;
it uses only that the common sign is ±1 and that slot counts are ≥ 0 with one of them > 0.
Cards (review point 4): the full aligned deck is used inside `glue_count_eq`; `tears_of_noniso`
and `one_card_tear` were not needed.

## 3. The argument on paper [derived; (i),(iii) script-checked]

(i) Kocay step. P(Y) := #{(φ₁, φ₂, u, v) : φ_i hom F_i → Y, φ₁(u) = φ₂(v)} = Σ_{u,v} hom(X_{uv}, Y),
X_{uv} = F₁ and F₂ glued at u = v. If |F₁| + |F₂| ≤ n + 1 and both < n, P(G) = P(K) for aligned
decks. Classical (Kocay, "On reconstructing spanning subgraphs", Ars Combin. 11 (1981); citation
from memory, UNVERIFIED); here compiled directly, so nothing rests on the citation.

(ii) For unicyclic X whose cycle has length ℓ = Q-girth:
hom(X, K) − hom(X, G) = −2ε Σ_{s,t} x_s y_t Σ_ψ Π_i t_{T_i}(ψ(i)) (Lemma X of the notebook, any
order of X); with F₁ = lollipop, F₂ = path every X_{uv} is of this kind.

(iii) Evaluation on a ring, all p, q ≥ 1, all e, f ≥ 0 [script: 628 + 689 non-zero instances,
ratio exactly −4ε in every one, `r85/extremal/glue_identity.py`, Test A; the instances are ring
graphs with a twist, no hypomorphy assumed]:
Σ_{u,v} [hom(X_{uv}, K) − hom(X_{uv}, G)] = −4ε Σ_{a=0}^{q} [δ_A(w_p) δ_C(w_a w_{q−a}) + δ_C(w_p) δ_A(w_a w_{q−a})].
At the first separating lengths (p₀, q₀) only a ∈ {0, q} survive and the right side is
−8ε(1 + [p₀ = q₀]) δ_A(w_{p₀}) δ_C(w_{q₀}) ≠ 0. Hence ℓ + p₀ + q₀ ≤ n is impossible:
**κ_A + κ_C ≥ n − ℓ + 1** (C4.10(c) has n − ℓ). Lean proves this through `glueSum_twist` without
the closed formula: the k-slices give ΔAC·κ₁(k) + ΔCA·κ₂(k) with κ ≥ 0, κ₁(e+2) > 0.

Tournament filter: step (i) is pure counting and holds for digraphs. What fails there is the
τ-side: symmetry of A^k (used in the rooted counts and in the first-separator cancellation) and
the self-adjoint quotient behind the moment bound.

## 4. Consequences for the ring classes (F = ∅)

Window for e, f ≥ 1 [local + paper input]: n − e − f − 3 ≤ κ_A + κ_C ≤ n − min(e,f) − 5.

| (e, f) | status |
|---|---|
| (0,0), ℓ = 4 | C4.10(e) [paper input], unchanged |
| (1,1), ℓ = 6 (the assigned case) | empty: `ring_short_connectors_empty_of_moments` [local, conditional on `RingJointMoments (min e f + 2)`] |
| (0,1), (1,0), ℓ = 5 | empty on paper [derived]: κ_A + κ_C ≥ 2N − 4 and κ ≤ r − 1 force r ≥ N − 1; r = N contradicts C4.10(d) (d_A + d_C ≤ 4 < 5); r = N − 1 is word for word the second half of C4.10(e) (moments m = 0, 1, 2). Not compiled: `twin_slot`, `ring_twin_budget`, `ring_moment_window` assume 0 < e, 0 < f. Identity (iii) at e = 0 or f = 0 is script-checked only. |
| max(e,f) ≥ 2 | OPEN, window of max(e,f) − 1 values |

With fixed vertices (F ≠ ∅) the paper window of C4.10(d) becomes
min(e,f) + 5 ≤ d_A + d_C ≤ |F| + ℓ − 1 [derived; step (iii) was not re-checked with F ≠ ∅].

## 5. What is left, as exact obligations

N1 (builder, low risk). Zero-length connectors: prove `twin_slot` and with it `ring_twin_budget`,
`ring_twin_budget_plus`, `ring_moment_window` without `0 < e`, `0 < f` (hubs b = c or d = a), then
the (0,1)/(1,0) row above is a corollary of `RingJointMoments (min e f + 2)` exactly like (1,1).

N2 (the real gap). For max(e,f) ≥ 2:
`ProductPatternRing.RingJointMoments (fun e f => e + f + 1)` restricted to those rings, i.e.
Δ(Ā^m) = 0 for min(e,f) + 3 ≤ m ≤ e + f + 1. Typed obstruction: a bridge of length m between the
A- and C-positions closes cycles of lengths e + 2 + m and f + 2 + m, so for m > min(e,f) + 2 one
of them is longer than ℓ and Q-odd closed walks of length in (ℓ, ℓ + max(e,f) − 1] enter (longer
Q-odd cycles of M, or a winding cycle plus an inner-edge loop). The setting says nothing about
them. First instance: (e,f) = (1,2), ℓ = 7, one moment m = 4, corrections from Q-odd closed
8-walks. At (1,1) the analogous identity was 4εΔ(Ā⁴) + 2T₇ = 0 with T₇ a sum over Q-odd closed
7-walks [derived].

N3 (same wall from the other side) [derived, not compiled]. Kocay with two common vertices:
P₂(Y) := Σ over pairs of homs of the number of 2-matchings among their collisions is equal for
aligned decks when |F₁| + |F₂| ≤ n + 2 (same proof: spanning pairs are injective with exactly two
common vertices). On the ring this is one more identity at ℓ + p + q = n + 1, but the doubly glued
patterns have a second cycle through the tail and the path, of any length up to about p + q, so
uncontrolled Q-odd closed walks longer than ℓ appear here as well. A gain beyond +1, on either
side, needs a statement about Q-odd closed walks longer than ℓ (a second layer of `hexh`); for
N2 the lengths ℓ + 1, …, ℓ + max(e,f) − 1 suffice.

N4 (candidate root for the `kelly` program, not proposed). `glue_count_eq` in graph form: for
hypomorphic G, H on n vertices and F₁ on k₁ < n, F₂ on k₂ < n vertices with k₁ + k₂ ≤ n + 1,
#{(φ₁, φ₂, u, v) : φ₁ u = φ₂ v} agrees. The Scratch proof is self-contained (Mathlib + Recon.Basic).

## 6. Equality structure (work item 1) [derived, not compiled; superseded for (1,1)]

Kept for the next extremal case (κ_A + κ_C = n − ℓ + 1). With κ_A = N − 3 + s, κ_C = N − 3 − s:
ℝ^Ω = 𝒲_{N−4} ⊕ X_{2+s} ⊕ Y_{2−s} orthogonally (𝒲_c = span{Ā^k 1 : k < c}, X, Y the Krylov spaces of
δ_A, δ_C), Ā is orthogonally similar to a weighted spider with three legs of lengths N − 5, 2 + s,
2 − s; the X–Y coupling vanishes (m = 3 moment), the couplings to the 𝒲-leg do not, Δ(Ā⁴) ≠ 0 is
forced. Thin filtrations (dim 𝒫_k = k + 1) are not contradictory by themselves (the path quotient
has them), so integrality on the G-side alone gave no contradiction; this is why the deck was
brought in at order n instead. No witness graph was built: the planned "double involution"
candidate (N = 12) would attain the old equality but is excluded as a hypomorph by section 2.

## 7. Script

`notes/sketches/conj_kelly_ulam/r85/extremal/glue_identity.py` (about 4 s), log
`glue_identity.log`. Test A: identity (iii) on ring graphs R(2,2;e,f) with random extra orbits
and inner edges, (e,f) ∈ {(1,1),(1,2),(2,1),(2,2),(1,3)} and separately (0,1),(1,0),(0,2),(0,0):
failures 0, |D/rhs| = 4 in every non-zero instance. Test B: brute-force check of the Kocay
decomposition on random 6- and 7-vertex graphs (identity check, not evidence for anything).

## Corrections after review (main session, `review_extremal.md`)

- F1: `glue_count_eq` is Kocay's lemma for two factors, not new. Round 53's `kocay_cover_count` and
  `connected_spanning_count` already are compiled order-n constraints on every aligned twist. New is the use
  for a budget on the ring.
- F2: `glue_identity.py` tests |D/rhs| = 4 only. The sign −4ε is confirmed by the reviewer's script.
- F3: the N3 claim (two common points) needs another proof: inj(F₁)·inj(F₂) minus non-spanning pairs.
- F4: tournaments fail at the normal form K = G^Q (no involutive automorphism), not at symmetry of A^k.
- Without the deck clause `RingSettingFEmpty` has explicit members at (1,1), (0,1), (1,2) [script], so its
  other clauses are consistent.
