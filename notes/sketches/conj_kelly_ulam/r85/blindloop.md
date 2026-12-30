# Round 85, line BLINDLOOP: blind pairs on an odd closed walk

Status words: nothing here is checked. Labels: **[local]** = `lake env lean` exit 0, no `sorry`,
axioms `propext, Classical.choice, Quot.sound`; **[script]** = script evidence; **[derived]** = paper
argument, unreviewed. All statements below concern configurations for which **no hypomorphic pair is
assumed**: only the cards named are used.

Setting (round 84): `G`, involutive automorphism `τ`, pairs `{x, τx}`, matching graph `M`, `K = G^Q`
(blocks in `Q` swapped), integral H1. A pair is blind when `K - x ≅ G - x` at both of its vertices.

## 1. Result in one paragraph

Two blind pairs joined by the only twisted block (a "couple") are governed by one linear criterion.
If the two card maps are in normal form, every walk vector of `G` is (invariant under the first map) +
(invariant under the second), so under H1 every function orthogonal to both invariant spaces is
`τ`-anti-invariant. A common matching neighbour of the couple gives a `τ`-invariant such function, so
**the twisted block of a couple lies on no triangle of `M`** [local, normal form]. The same criterion
explains every sampled system of the reviewer's kind (L = 3, 4, 5) [script]. On the construction side
the criterion says exactly which orbit types are allowed, and designs built from it give
**couples under H1 on a Q-odd 4-cycle (2 of 4 pairs blind, n = 23) and two couples on a Q-odd 8-walk
(4 of 8 blind, n = 43)** [script, second independent check]. Share 1/2 is reached; share above 1/2
needs one connector pair between two couples, which the criterion forbids in every abelian design
[derived].

## 2. Lean artifacts (all [local])

Directory `lean/Recon/Scratch/r85_blindloop/`. Command, each file:
`cd lean && lake env lean Recon/Scratch/r85_blindloop/<File>.lean` → exit 0 (deprecation/linter
warnings only). `#print axioms` on the main theorems: `[propext, Classical.choice, Quot.sound]`.
Imports: `Mathlib` only (`Target.lean` also `Recon.Basic`). `H1`, `LocalTwist`, `MatchBlock`, `wk` are
verbatim copies from `r84_review/review.lean`. None of them uses `tears_of_noniso`, `c22` or the deck.

### `Split.lean` — proofs

```lean
theorem walk_mem (G Gh : SimpleGraph (Fin n)) (U : Fin n → Prop)
    (hoff : ∀ x y, ¬ (U x ∧ U y) → (G.Adj x y ↔ Gh.Adj x y))
    (S : (Fin n → ℤ) → Prop)
    (hadd : ∀ p q, S p → S q → S (fun x => p x + q x)) (hone : S (fun _ => 1))
    (hop : ∀ p, S p → S (fun x => ∑ y, ad Gh x y * p y))
    (hU : ∀ r : Fin n → ℤ, (∀ x, ¬ U x → r x = 0) → S r) (k : ℕ) : S (wk G k)

theorem split_anti (G Gh : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ) (U : Fin n → Prop)
    (hoff …) (S …) (hadd …) (hone …) (hop …) (hU …)
    (hdegS : ∀ j : ℕ, S (fun x => if (Gh.neighborSet x).ncard = j then 1 else 0))
    (lam : Fin n → ℤ) (horth : ∀ p, S p → ∑ v, lam v * p v = 0) : ∀ x, lam (τ x) = - lam x

theorem flow_anti_two (G Gh : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h1 : H1 G τ)
    (φ ψ : Equiv.Perm (Fin n)) (a c : Fin n)
    (hoff : ∀ x y, ¬ ((inP τ a x ∨ inP τ c x) ∧ (inP τ a y ∨ inP τ c y)) → (G.Adj x y ↔ Gh.Adj x y))
    (hφ : ∀ x y, Gh.Adj (φ x) (φ y) ↔ Gh.Adj x y) (hφa : φ a = a) (hφu : φ (τ a) = τ a)
    (hψ : ∀ x y, Gh.Adj (ψ x) (ψ y) ↔ Gh.Adj x y) (hψc : ψ c = c) (hψd : ψ (τ c) = τ c)
    (lam : Fin n → ℤ)
    (hlφ : ∀ p : Fin n → ℤ, (∀ v, p (φ v) = p v) → ∑ v, lam v * p v = 0)
    (hlψ : ∀ q : Fin n → ℤ, (∀ v, q (ψ v) = q v) → ∑ v, lam v * q v = 0) :
    ∀ x, lam (τ x) = - lam x
```

`split_anti` is the general form: `G` is `Gh` changed inside a vertex set `U`; `S` is any set of
functions closed under the adjacency operator of `Gh` that contains everything supported in `U`.
Typical `S`: the sum over `u ∈ U` of the functions invariant under a group of automorphisms of `Gh`
fixing `u`. A function with zero sum over every `φ`-orbit and every `ψ`-orbit is called a **flow**;
`flow_anti_two` says that under H1 every flow is `τ`-anti-invariant (the flow space is the cycle space of
the bipartite multigraph whose nodes are the `φ`-orbits and `ψ`-orbits and whose edges are the vertices).

### `Mutual.lean` — proofs

```lean
theorem mutual_no_common_neighbour (G G1 G2 : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (h1 : H1 G τ) (φ ψ : Equiv.Perm (Fin n)) (a c : Fin n) (ha : τ a ≠ a) (hc : τ c ≠ c)
    (hoff1 : ∀ x y, ¬ (inP τ a x ∧ inP τ c y) → ¬ (inP τ c x ∧ inP τ a y) → (G.Adj x y ↔ G1.Adj x y))
    (hoff2 : … G2 …)
    (hφ : ∀ x y, G1.Adj (φ x) (φ y) ↔ G1.Adj x y) (hφa : φ a = a) (hφu : φ (τ a) = τ a) (hφc : φ (τ c) = c)
    (hψ : ∀ x y, G2.Adj (ψ x) (ψ y) ↔ G2.Adj x y) (hψc : ψ c = c) (hψd : ψ (τ c) = τ c) (hψa : ψ (τ a) = a)
    (v : Fin n) (hva : ¬ inP τ a v) (hvc : ¬ inP τ c v) :
    ¬ (¬ (G.Adj v a ↔ G.Adj v (τ a)) ∧ ¬ (G.Adj v c ↔ G.Adj v (τ c)))

theorem card_preserves_del …   -- one card map in normal form preserves G with the block deleted

theorem mutual_blind_no_common_neighbour (G K : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n)
    (h1 : H1 G τ) (a c : Fin n) (ha : τ a ≠ a) (hc : τ c ≠ c)
    (hKoff : ∀ x y, ¬ blockRel τ a c x y → (K.Adj x y ↔ G.Adj x y))
    (hK1 : K.Adj a c ↔ G.Adj a (τ c)) (hGac' : ¬ G.Adj a (τ c))
    (f : Equiv.Perm (Fin n)) (hfu : f (τ a) = τ a) (hfa : f a = a)
    (hf : ∀ x y, x ≠ τ a → y ≠ τ a → (G.Adj (f x) (f y) ↔ K.Adj x y)) (hfc : f (τ c) = c)
    (hfn : (∀ z, ¬ inP τ a z → f (τ z) = τ (f z)) ∨ (∀ z, ¬ inP τ a z → f (τ (f z)) = τ z))
    (h : Equiv.Perm (Fin n)) (hhd : h (τ c) = τ c) (hhc : h c = c)
    (hh : ∀ x y, x ≠ τ c → y ≠ τ c → (G.Adj (h x) (h y) ↔ K.Adj x y)) (hha : h (τ a) = a)
    (hhn : (∀ z, ¬ inP τ c z → h (τ z) = τ (h z)) ∨ (∀ z, ¬ inP τ c z → h (τ (h z)) = τ z))
    (v : Fin n) (hva : ¬ inP τ a v) (hvc : ¬ inP τ c v) :
    ¬ (¬ (G.Adj v a ↔ G.Adj v (τ a)) ∧ ¬ (G.Adj v c ↔ G.Adj v (τ c)))
```

Two auxiliary graphs `G1`, `G2` are allowed so that each card map may rotate its partner pair in
either direction (block emptied or filled); the other three direction combinations follow from
`mutual_no_common_neighbour` by renaming `c ↔ τ c`, `a ↔ τ a` [derived; only the combination
`f (τ c) = c`, `h (τ a) = a` is compiled at card level]. The test function is
`lam v = ([v~a] − [v~τa])·([v~c] − [v~τc])`, zero on the two pairs.

Normal form hypotheses, none automatic: (N1) pinned (`f a = a` at the hole `τ a`); (N2) one step
(`f (τ c) = c`: the partner pair is adjacent in its `f`-orbit; always true when that orbit has length 2
or 3); (N3) `f` commutes with `τ` or is inverted by `τ` off the hole pair.

### `Target.lean` — statement probes plus one consumer

`TriangleTwoBlindDead C` and `CoupleTriangleDead C` are **candidate Props, truth unknown**
(statement-only compile). `CycleBlindDead` is copied verbatim; compiled:
`cycleBlindDead_iff_at : CycleBlindDead C ↔ ∀ k, CycleBlindDeadAt C k` and
`triangle_of_two : TriangleTwoBlindDead C → CycleBlindDeadAt C 2`.

## 3. Obstruction side: what the criterion explains [script]

Scripts in `r85/blindloop/`; systems are the reviewer's sampler (`cyc_dump.cpp` = `r84/review/cyc.cpp`
printing each consistent system). Twisted block `P0P1`, holes at `P0`, `P1`.

| run | distinct systems | H1 | explanation |
|---|---|---|---|
| L = 3 (`cyc_dump_seed2.log`) | 41 | none | all satisfy the hypotheses of `mutual_no_common_neighbour` in every colouring and `P2` is a common neighbour (`explain.py`) |
| L = 4 (`cyc_dump_L4_seed11.log`) | 74 | none | 45 have a `τ`-invariant orbit flow (`flows.py`); the other 29 have a `τ`-invariant flow for the coarsest equitable partitions with the hole pair as singletons in every colouring (`crflow.py`; an instance of `split_anti`) |
| L = 5 (`cyc_dump_L5_seed12.log`) | 77 | none | 38 orbit flow, 39 equitable-partition flow |
| L = 3, holes `P0`, `P2` (twisted block not between the blind pairs) | 0 in 4·10^7 draws | – | nothing to explain |

In the L = 3 systems the forced walk tie is between `P2` and the pair `{φ x, φ⁻¹ τx} = {ψ τx, ψ⁻¹ x}`;
it is not an automorphism (min |Aut| = 2, `forced2.py`), colour refinement does not see it
(`probe0.py`), and the flow `1_x − 1_{φx} + 1_{τx} − 1_{φ⁻¹τx}` is its reason. Caveat: `bl.py` (union-find
with parity) is used only for these explanations, never for a witness.

Multi-step orbits: with a forced five-cycle `(z c w w' c')` through the partner pair (`cyc_m2.cpp`,
type (2,2)), one hole gives many H1 systems (127804 consistent systems, 681647 H1 colourings by rank mod p, 20 s) but
two adjacent holes gave no consistent system in about 10^8 draws (five runs). The compiled theorem does not cover this case.

## 4. Construction side [script, each witness checked twice]

Design principle (converse of the criterion): take `Ghat` invariant under an elementary abelian group
`⟨φ_t, ψ_t⟩ = Z3^{2m}` inverted by `τ`; `i_t = {τa_t, a_t}` plus a fixed mate is a `ψ_t`-line,
`j_t = {τc_t, c_t}` plus a mate is a `φ_t`-line; `G` = `Ghat` with each block `i_t j_t` replaced by a
matching, `K` = one of them swapped. Then `φ_t`, `ψ_t` are card maps by construction. By the criterion
the only admissible orbits are points and coordinate lines [derived]. Pairs spread over two `φ_t`-lines are
matched to `j_t`; pairs spread over two `ψ_s`-lines are matched to `i_s`; two such pairs can be
matched to each other.

| witness | n | closed `M`-walk through the twisted block | blind pairs | share |
|---|---|---|---|---|
| `d5_witness.txt` (`design5.py`) | 25 | length 5, no common neighbour | 2 (adjacent) | 2/5 |
| `r4_1_witness.txt` (`design7.py 1 3 300 … direct`) | 23 | length 4: `i − x − y − j` | 2 (adjacent) | 1/2 |
| `r5_2_witness.txt` (`design7.py 2`) | 43 | length 9 | 4 (two couples) | 4/9 |
| `r4_2_witness.txt` (`design7.py 2 … direct`) | 43 | length 8: `i0 − x − y − j1 − i1 − x' − y' − j0` | 4 | 1/2 |

Second check, separately written (`check_d5.py`, networkx VF2, exact rationals, no prescribed maps; logs
`*_check.log`): `τ ∈ Aut G`; `K` is the one-block swap; H1 holds exactly; degrees within `[2, n−3]`;
`G` and its complement connected (diameters 2/3 or 3/2, so only the degree-window form is claimed; round 84 review,
point 2); `K − x ≅ G − x` exactly at the vertices of the designed pairs; `K ≇ G`;
`|Aut G| = |Aut K| = 2`.

Consequences. (a) "Two `M`-adjacent blind pairs force `K ≅ G`" is false at n = 23 [script] — adjacency is
not the wall. (b) `CycleBlindDead` is not touched: the connector pairs are not blind.

What stops the next pair. Share above 1/2 needs the pattern blind, blind, non-blind, i.e. one connector
pair matched to `j_t` and to `i_{t+1}` (or a common neighbour inside a couple). In an abelian design such
a pair lies in an orbit moved freely by `φ_t` and `ψ_{t+1}`; with `U` = all couple pairs and `S` = the
sum of the spaces invariant under the stabilisers, `split_anti` gives a nonzero `τ`-invariant function
orthogonal to `S` (a mixed character), so H1 fails [derived; seen as H1 defect 4 in `design6.py`, 300
draws]. A blind connector would also have to be a cut vertex of `M` minus the twisted block; in these
designs connectors come in parallel pairs [derived].

## 5. Strongest typed lemma supported by both sides

Compiled: `mutual_blind_no_common_neighbour` (normal form). Candidate without normal form:
`CoupleTriangleDead C` (in `Target.lean`), consumer `TriangleTwoBlindDead` → `CycleBlindDeadAt C 2`
(the coordinator's smallest open case; the reduction from an arbitrary odd `Q` on the triangle to one
twisted block is not compiled).

- Restatement check: it is an emptiness statement about one couple with a common matching neighbour;
  it does not mention reconstruction and is strictly smaller than `CycleBlindDead`.
- Tournament filter: the proof uses `ad G x y = ad G y x` (symmetric adjacency) in `adj_comm` steps
  and in the operator identity; for tournaments the block is not a symmetric object, so it does not transfer.
- Both sides: the designs show that the conclusion is sharp (couples exist under H1 once the common
  neighbour is dropped) and that every hypothesis of the split is used.

**Next fully quantified missing lemma (normal form).** For all `n ≥ 3`, `G K : SimpleGraph (Fin n)` in
the degree window, `τ` with `H1 G τ`, `K` `τ`-invariant, `a c v` with `MatchBlock G τ a c`,
`MatchBlock G τ a v`, `MatchBlock G τ c v`, `K` = `G` with exactly the block of the pairs of `a`, `c`
swapped, and `Nonempty (card K x ≃g card G x)` for `x ∈ {a, τa, c, τc}`: there are representatives
`a' ∈ {a, τa}`, `c' ∈ {c, τc}` and permutations `f`, `h` satisfying the hypotheses
`hfu … hhn` of `mutual_blind_no_common_neighbour` (or of `mutual_no_common_neighbour` with `G1`, `G2`
the block emptied or filled). Truth unknown; it fails for single holes (five-cycle systems with H1
exist), so the second hole must be used. A weaker sufficient target: replace `S` in `split_anti` by
(functions constant on the cells of an equitable partition of `G − block` with `a, τa` singletons) +
(the same for `c, τc`) and show `lam ∉ S^⊥` is impossible.

Second open lemma (share above 1/2): no pair is matched to `j_t` and `i_{t+1}` of two different couples
under H1, outside abelian designs.

## 6. Dead or untested

- Dead: designs D1/D2 (plus couples with connector orbits: the twist at the partner pair is not a local
  twist); `S4` on ordered pairs; ring with one regular connector orbit (`design6.py`, defect 4).
- Abelian single-orbit obstruction (at most two blind pairs per orbit, then `Q` is a cut) [derived].
- Untested: mechanism II (no mate, two partners in one triple), `A5` incidence family, non-abelian
  `⟨φ, ψ⟩`, three consecutive blind pairs.

## Corrections after review (main session, `../r86/review.md`)

- `mutual_blind_no_common_neighbour` does not cover the witnesses d5, r4_2 (there f c = τc). Use
  `couple_no_common_neighbour` [local], either direction at both holes.
- The "next missing lemma" (normal form with a common neighbour) is equivalent to `CoupleTriangleDead DW`.
- The commuting case is settled by one hole [derived]; only the inverted case has content.
- Normal form does not follow from one blind pair: `../r86/review/n2_fail.txt`, `n3_fail.txt` (n = 15) [script].
- The 1/2 barrier is derived only for odd-order abelian designs of coordinate type, and only for a connector
  between two couples. Three consecutive blind pairs and share 3/5 are not excluded.
