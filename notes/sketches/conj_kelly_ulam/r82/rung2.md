# Round 82, line RUNG2: towards one target, and what stops each family

Status: **nothing checked, nothing submitted; no gate, desk write, git or borg message; no tracked
file edited.** Tags: **[local]** = `lake env lean` exit 0 this round, no `sorry`, no `native_decide`,
standard axioms, not independently reviewed; **[script]** = script on explicit graphs or named
families; **[derived]** = my paper argument, unreviewed. Literature is cited with what was read;
the rest is UNVERIFIED. 2026-12-29.

Rung 2, in the form the round-81 review fixed: `K ≇ G`, equal walk-profile multisets (closed and
total walks at every vertex), and every card `G − t` is isomorphic to a card `K − s` with
`profile(K, s) = profile(G, t)`; `s` need not be injective in `t`. Coverage `c(G, K)` = number of
`t` for which this holds.

## 0. Verdict

- **No graph on rung 2 was found.** Best coverage with all walk ties: **36 of 39** (0.92), one
  extension; **51 of 78** (0.65) with three different extensions (both [script], two evaluators).
- **Task 1 [local].** The one-extension obstruction compiles in a general form: any finite vertex
  type, no strong regularity, no walks; only the degree tie of the role swap is used
  (`one_extension_no_rung2`).
- **Two extensions, card maps supplied by automorphisms [derived].** If `G = H − {a, a′}`,
  `K = H − {b, b′}` have equal degree sequences and every card isomorphism comes from `Aut H`, then
  `G ≅ K` (§3). So rung 2 has "ambient corank" at least 3. For corank ≥ 3 the statement is open and
  is, over all coranks, equivalent to "no rung-2 pair at the level of degree sequences" (§4).
- **A family with several extensions and all walk ties [script + derived]:** the twin-class
  blow-ups of arXiv:2608.11930 (Ivanov, August 2026). Their pairs have equal walk-profile multisets
  (not stated in the paper; derived in §5 and confirmed by script), so they are profile-tied
  re-attachments with `r − 1` different extensions, coverage → `1 − 1/r`. What stops them compiles:
  the class of minimum size is never covered (`min_class_not_covered` [local]); the selector
  vertices are not covered either.
- **One reason, in three shapes.** A vertex `t` is covered only if deleting it *creates* a
  coincidence that the pair `(G, K)` does not have. (i) One extension: the tie makes the extension
  regular, a card then remembers its deleted vertex, coverage is one orbit of `Aut S`. (ii) Strongly
  regular ambients, 1 to 3 deletions: ties need orbits that walks cannot tell apart, coverage needs
  automorphisms; rank-3 ambients have no tied pair at all, rigid ones have coverage 1. (iii) Blow-ups:
  the minimum class creates no coincidence. No single typed lemma covers all three; the typed
  candidates are in §4 and §5.
- **Leaf check [script].** 62 rung-1 graphs (strongly regular minus a fixed vertex, 25, 26 and 29
  vertices) all have diameter 2 with diameter-2 complement, and all lie in the sibling classes
  `pure_degree_class` and `level_half_pure`; none satisfies a leaf's positive conditions (§7).

## 1. Lean artifacts

All under `lean/Recon/Scratch/r82_rung2/`; archived copies `rung2/*.lean.txt`; imports `Mathlib` only.
Command, from `lean/`: `lake env lean Recon/Scratch/r82_rung2/<file>.lean`.

| File | Lines | Result | Axioms |
|---|---|---|---|
| `OneExt.lean` | 203 | exit 0, 0 errors, 0 warnings; **whole proofs** | `propext, Classical.choice, Quot.sound` |
| `MinClass.lean` | 54 | exit 0, 0 errors (deprecation warnings `if_pos`/`if_neg`); **whole proofs** | `propext, Quot.sound` |
| `Schurian.lean` | 33 | exit 0; **statement only** (two `def … : Prop`) | none |

Logs: `rung2/logs/{OneExt,MinClass}.compile.log`. A false `example` appended to a scratchpad copy of
`OneExt.lean` is reported as an error. Not gate-shaped (docstrings, `def`, `#print`).

```lean
namespace Recon.Scratch.R82
variable {V : Type*} [Finite V]
-- OneExt.lean
lemma card_deg (S : SimpleGraph V) (x : V) (w : ({x}ᶜ : Set V)) :
    ((S.induce ({x}ᶜ : Set V)).neighborSet w).ncard = (S.neighborSet w.1 \ {x}).ncard
theorem card_iso_extends (S : SimpleGraph V)
    (hreg : ∀ a b, (S.neighborSet a).ncard = (S.neighborSet b).ncard)
    (x y : V) (e : S.induce ({x}ᶜ : Set V) ≃g S.induce ({y}ᶜ : Set V)) : ∃ φ : S ≃g S, φ x = y
theorem one_extension_regular {W : Type*} (S : SimpleGraph V) (v : V) (K : SimpleGraph W)
    (hreg : ∀ a b, (S.neighborSet a).ncard = (S.neighborSet b).ncard)
    (hK : ∀ t, t ≠ v → Nonempty (S.induce ({t}ᶜ : Set V) ≃g K)) (hne : ∃ t, t ≠ v) :
    Nonempty (S.induce ({v}ᶜ : Set V) ≃g K)
theorem one_extension_no_rung2 {W : Type*} (S : SimpleGraph V) (v : V) (K : SimpleGraph W)
    (htie : ∀ t (h : t ≠ v),
      ((S.induce ({t}ᶜ : Set V)).neighborSet ⟨v, fun hv => h hv.symm⟩).ncard
        = ((S.induce ({v}ᶜ : Set V)).neighborSet ⟨t, h⟩).ncard)
    (hK : ∀ t, t ≠ v → Nonempty (S.induce ({t}ᶜ : Set V) ≃g K)) (hne : ∃ t, t ≠ v) :
    Nonempty (S.induce ({v}ᶜ : Set V) ≃g K)
-- MinClass.lean
theorem min_class_card {Ω : Type*} [DecidableEq Ω] (a b : Ω → ℕ) (i j : Ω) (σ : Equiv.Perm Ω)
    (hpos : 1 ≤ a i) (hb : ∀ l, a i ≤ b l)
    (hσ : ∀ l, a (σ l) - (if σ l = i then 1 else 0) = b l - (if l = j then 1 else 0)) :
    σ j = i ∧ ∀ l, a (σ l) = b l
theorem min_class_not_covered {Ω : Type*} [DecidableEq Ω] (A : Set (Equiv.Perm Ω)) (a b : Ω → ℕ)
    (i : Ω) (hpos : 1 ≤ a i) (hb : ∀ l, a i ≤ b l) (hne : ¬ ∃ σ ∈ A, ∀ l, a (σ l) = b l) :
    ¬ ∃ σ ∈ A, ∃ j, ∀ l, a (σ l) - (if σ l = i then 1 else 0) = b l - (if l = j then 1 else 0)
-- Schurian.lean (candidate Props, truth unknown for r ≥ 3)
def SchurianNoRung2 (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (S S' : Finset V),
    S.card = r → S'.card = r →
    (∃ f : {x // x ∈ ((S : Set V)ᶜ)} ≃ {x // x ∈ ((S' : Set V)ᶜ)}, ∀ x,
      ((H.induce ((S' : Set V)ᶜ)).neighborSet (f x)).ncard
        = ((H.induce ((S : Set V)ᶜ)).neighborSet x).ncard) →
    (∀ t, t ∉ S → ∃ φ : H ≃g H, ∀ x ∈ S', ∃ y, (y ∈ S ∨ y = t) ∧ φ y = x) →
    Nonempty (H.induce ((S : Set V)ᶜ) ≃g H.induce ((S' : Set V)ᶜ))
def SchurianNoRung2All : Prop := ∀ r, SchurianNoRung2 r
```

Reading of `one_extension_no_rung2`: `S` is the common extension, `G = S − v`, the re-attachment at
`t` is `S − t` with `v` in the role of `t`. `htie` is the degree tie of that role swap (a mate has
it, by `π t = t` at walk length 2). `hK` is "one target". Conclusion `K ≅ G`. `hne` is needed: on
one vertex there is no `t` and `K` is unconstrained. The free bit `vt` (review of round 81, §3.3)
is inside `S`: the theorem is for every choice of `S`. Not linked in Lean to round 81's
`LinkedNonTame` (that needs the 8600-line base; the bridge is `S.comap (swapEmb v t) ≅
S.induce {v.succAbove t}ᶜ`, not written).

## 2. Task 1: the obstruction and its general form

- [local] If all re-attachments are role swaps in one extension `S` and are isomorphic to one `K`,
  then `K ≅ G`. Steps: tie ⟹ all degrees of `S` equal; then every isomorphism `S − x ≅ S − y`
  extends to an automorphism with `x ↦ y` (`card_iso_extends`); if `v` has a neighbour `a` and a
  non-neighbour `b ≠ v`, the automorphism `a ↦ b` moves `v`; otherwise `S` is complete or empty.
- [derived] Quantitative form: for `S` with all degrees equal, `{t : S − t ≅ K}` is one orbit of
  `Aut S`, and it misses `v` when `K ≇ S − v`. So coverage through one extension is an orbit size.
- General form of what round 81 saw: the statement needs no walk condition beyond the degree and
  no strong regularity.

## 3. Two extensions with card maps from the ambient graph [derived]

Any two re-attachments at `t ≠ t′` using extensions `G + v₁`, `G + v₂` live in `H = G + v₁ + v₂`.
The clean case is when the card isomorphisms are restrictions of automorphisms of `H`.

**Proposition A2.** `H` finite, `Γ = Aut H`, `S = {a, a′}`, `S′ = {b, b′}`, `G = H − S`,
`K = H − S′` with equal degree sequences. If for every `t ∉ S` some `φ ∈ Γ` has
`S′ ⊆ φ(S ∪ {t})`, then `G ≅ K`. (`SchurianNoRung2 2`; not compiled.)

Proof sketch. If some `φ_t` maps `S` onto `S′`, done. Otherwise each `φ_t` maps `t` and one of
`a, a′` onto `S′`; put `T_a = {t : φ_t{a′, t} = S′}`, `T_{a′}` likewise. Compare `Γ`-orbit labels:
`{lab a′, lab t} = lab S′` on `T_a`, `{lab a, lab t} = lab S′` on `T_{a′}`.
1. `lab a ≠ lab a′`, both sets non-empty: `V` is two orbits, `Γ_a = Γ_{a′}` is transitive on each
   orbit minus its point, so each orbit is a clique or a coclique and the cross edges are `∅`, a
   perfect matching `M`, its complement, or everything. `∅`/everything contradict `Γ = Aut H`;
   for `M` and its complement `G` and `K` have different edge counts.
2. `lab a ≠ lab a′`, one set empty: either `Γ` is transitive on `V ∖ S` (then `G` is regular, and a
   regular graph is determined by one card and its degree sequence), or `Γ` maps `S` to `S′`, or
   `H − a` is vertex-transitive with `a` isolated or dominating, where the degree sequence forces
   `K ≅ G` (perfect matching plus a point).
3. `lab a = lab a′`, other vertices in another orbit: `G` is vertex-transitive, as in 2.
4. `Γ` transitive, `H` `k`-regular: edge counts give `e(S) = e(S′)`; pass to the complement to get
   `a ~ a′`. `O′` = orbit of `{b, b′}` consists of edges, and every `t` is `O′`-joined to `a` or
   `a′`, so `{a, a′}` is a dominating edge; the number of vertices of degree `k − 2` then makes
   every pair of `O′` a dominating edge, i.e. at distance ≥ 3 in the complement `H̄`, the same
   distance `D` for all of `O′`. Every `x` within `H̄`-distance 2 of `a` has `{a′, x} ∈ O′`. If `a`,
   `a′` are joined in `H̄`, the first two vertices of a geodesic give `D = L − 1 = L − 2`. If not,
   `Aut` of the component `X` of `a` fixes `a` and is transitive on `X ∖ {a}`, impossible for a
   regular connected `X` with more than one vertex. ∎

Used: degree at the deleted vertex, edge count, number of vertices of each degree. No longer walks.
Graph-specific step: the degree sequence (tournament cards do not give scores; r81 trap list).

## 4. The corank ladder and the restatement test [derived]

- Call the least `r` for which a pair `(G, K)` sits in some `H` as in `SchurianNoRung2 r` its
  *ambient corank*. By Hrushovski's theorem (every finite graph `X` embeds in a finite `H` in which
  all partial isomorphisms of `X` extend to automorphisms; Combinatorica 12 (1992) 411–416; statement
  taken from search summaries of arXiv:2311.07995 and the Crossref record; the paper itself not read)
  applied to `X = G ⊔ K` and the card isomorphisms, every pair with card inclusion has a finite
  corank. So `SchurianNoRung2All` ⟺ "equal degree sequences and every card of `G` a card of `K`
  imply `G ≅ K`". **Its truth is unknown and it may be false**; a failure at any `r` is a rung-2
  pair at the level of degree sequences.
- §2 is corank 1 [local up to the bridge "equal degree sequences give `deg a = deg b`"], §3 is
  corank 2 [derived]. Next: corank 3.
- Restatement test. Restrict a global isomorphism `ψ : G → K` to the cards: nothing makes the
  restrictions extend to `H`, so the trigger of `SchurianNoRung2 r` is not automatic and the
  statement is not `G ≅ K` in disguise. Over all `r` it is the degree-level rung-2 statement, which
  is strictly stronger than what the ladder needs (a no-go for constructions, no consumer on a leaf).
- A reconstruction counterexample would be a pair of corank ≥ 3 (if §3 survives review).

## 5. A family with several extensions and all walk ties

Source: S. Ivanov, *Nonisomorphic graphs can share an arbitrarily large fraction of their
vertex-deleted cards*, arXiv:2608.11930 (12 August 2026). Read through a summarising fetch of the
HTML (abstract, construction, statements of Lemmas 2.1, 3.1, 3.2, Theorems 2.2, 3.3, Corollary
3.4); proofs not read. The paper refutes the Bowler–Brown–Fenner bound `2⌊(n−1)/3⌋` on common
cards (J. Graph Theory 63 (2010) 146–163; known to me only through citing papers) and does not
mention walks or spectra. Everything below was rebuilt and tested by my own scripts.

Construction (`graphs.py`, spec `sel:a₁,…,a_r`): ports `p_i`, pair vertices `q_ij ~ p_i, p_j`,
selector vertices `z_F` (a clique), `z_F ~ q_ij` iff `ij ∈ E(F)`, `F` in the even orbit of a seed
(`P₄` for `r = 4`); port `i` blown up to `a_i` false twins. `S_r(a) ≅ S_r(b)` iff `b = a∘σ`, `σ` even.
`G = S_r(t+1, …, t+r)`, `K` = the same with the first two sizes exchanged.

- **Several extensions.** For `t` in class `i ≥ 2` the re-attachment moves `t` into class `i − 1`:
  it is the role swap in `G` + one twin in class `i − 1`. That is `r − 1` different extensions.
- **Walk ties [derived].** Walks between ports through non-ports give an `r × r` matrix invariant
  under the port action of `Aut`, which is the alternating group, 2-transitive: the matrix is
  `αI + β(J − I)`, invariant under *all* permutations. So port and pair-vertex profiles depend on
  the sizes only; for `z_F` the profile depends on the sizes on the two port orbits of `Stab F`,
  and every odd image of `F` shares these orbits with an even one. Hence `G` and `K` have equal
  profile multisets and equal profiles on classes of equal size: **walks cannot see the parity
  that separates `G` from `K`.**
- **[script]** (`blow.py`, canonical forms; `verify_pair.py` for the first line, VF2, exact walks
  to length 2n):

| `a` / `b` | n | `G ≅ K` | profile multisets | covered with ties |
|---|---|---|---|---|
| (2,3,4,5) / (3,2,4,5) | 26 | no | equal | 12 = classes 2, 3, 4 (both evaluators) |
| (2,3,4,5) / (2,3,5,4) | 26 | no | equal | 12 |
| (3,4,5,6) / (4,3,5,6) | 30 | no | equal | 15 |
| (15,16,17,18) / (16,15,17,18) | 78 | no | equal | **51** = 16 + 17 + 18 |
| (2,…,7) / (3,2,4,…,7), `r = 6` | 102 | no | equal | 25 = classes 2..6 |
| (2,4,6,8) / (4,2,6,8) | 32 | no | equal | 0 (no size coincidence after a deletion) |
| (3,3,4,5) / (3,3,5,4) | 27 | yes | – | – |

- **What stops it.** (a) The minimum class: deleting from it creates no equal sizes, so the card
  keeps the parity. `min_class_card` [local] is the general form for any class action and any
  sizes; the bridge "card isomorphisms of blow-ups act on classes" is the paper's Lemma 3.2, not
  formalised. (b) The 12 (resp. `C_r`) pair and selector vertices: deleting one leaves only even
  port symmetries. Blowing them up does not help (they become classes with no usable coincidence).
  (c) A selector is needed at all [derived, for pairwise different sizes]: with every vertex a
  port the class action would have to contain the alternating group on the vertex set without
  being symmetric, which no automorphism group of a graph is.
- Coverage fraction `→ 1 − 1/r` as `t → ∞` (Theorem 3.3 of the paper for cards; with ties by the
  above). Rung 1 fails for these `G` (minimum class and selector vertices; not computed further).

## 6. Coverage in strongly regular ambients [script]

`amb.py` (canonical forms of all cards of `G = H − S` for every `r`-set `S`, profiles modulo two
primes) + `merge.py`/`perspec.py`; second evaluator `verify_pair.py` on the nine pairs marked ✓.
Lists: McKay's srg(25,12,5,6) (15), srg(26,10,3,4) (10), srg(28,12,6,4) (4), srg(29,14,6,7) (41),
srg(36,14,4,6) (180), srg(40,12,2,4) (28), from users.cecs.anu.edu.au/~bdm/data/ (`rung2/data/`).

| Ambient `H` | `r = 1` | `r = 2` | `r = 3` |
|---|---|---|---|
| srg(25) #0, #2 | 12 of 24 ✓ | 10 of 23 | 9 of 22 |
| srg(26) #0 (orbits 6 + 20) | 20 of 25 ✓ | 16 of 24 ✓ | 12 of 23 |
| srg(28) #0, #1 (Chang; orbits 4 + 24) | 24 of 27 ✓ | 20 of 26 ✓ | 16 of 25 ✓ |
| srg(29), best of 41 | 6 of 28 | 6 of 27 | not run |
| srg(36), best of 180 | 24 of 35 | not run | not run |
| srg(40) #12, #24 (orbits 4 + 36) | **36 of 39** ✓ | not run | not run |
| Shrikhande | – (transitive) | 10 of 14 ✓ | 6 of 13 |
| Paley 29 | – | – (rank 3) | 9 of 26 ✓ |
| trivial group (srg(25) #6, #12 …) | 1 | 1 | 1 |

- **No tied pair at all** for 1 ≤ r ≤ 3 (and r = 4 where run) in: Paley 13, 17, 25; lattice 4×4,
  5×5; triangular T(5), T(6), T(7), T(8); Petersen, Clebsch, Schläfli; 4-cube, Heawood, Pappus,
  Desargues, dodecahedron, Tutte–Coxeter, crowns (`logs/perspec_all.log`): in these ambients walk
  profiles separate all `Aut`-orbits of small sets, so no non-isomorphic `K` has the multiset.
- **Two different ambients never share two cards**: over all pairs `H ≠ H′` with equal parameters
  and r ≤ 3 (r ≤ 2 for srg(29); 25, 26, 28, 29 vertices) the best coverage is ≤ 1
  (`logs/merge_*.log`). Reading [derived]: switching between strongly regular graphs changes at
  least 4 rows (Godsil–McKay sets, intercalate and Pasch trades), so it contributes at most the
  one shared card `H − C`.
- For r = 1 the coverage equals an orbit size of `Aut H` in every run looked at, and for ambients
  with trivial group it is 1 for every r. For r = 2, 3 with non-trivial groups the comparison with
  `Aut H` was not made.
- Coverage falls with `r` in each ambient. Double cone over a bicirculant (`bicone.py`, m = 4..7,
  46 regular members): `S − v` and `S − t` are never tied unless isomorphic.
- By structure [derived]: for r = 1 coverage is the size of the orbit of `b`, at most
  `n − |Orb(a)| + 1`, and `n` is excluded by §2; nothing found bounds the ratio away from 1.
- Comparison. Bowler–Brown–Fenner and Ivanov count common cards as a matching and without ties;
  `c(G, K)` is one-sided and not injective but tied. Ivanov's pairs satisfy both (§5).

## 7. Leaf check [script]

`leafrun.py` = round-44 evaluator on `S − v`, `v` the first fixed vertex of `Aut S`
(`logs/leaf_summary.log`, `logs/leaf_counts.log`): 14 graphs from srg(25), 8 from srg(26), 40 from
srg(29). All 62: `C0` true (diameter 2, complement diameter 2); in `P` (`pure_degree_class`) and in
`D` (`level_half_pure`), also `PP`, `TW`, `PH`; H1 false (walk rank 2); verdict `no` for both
leaves, none undecided. This agrees with the review's derivation (a fixed vertex gives `P`).
The blow-up graphs of §5 are not on rung 1, so they were not screened. **No rung-1 graph on a leaf
is known**; a different rung-1 mechanism would be needed (the one-extension family leads into `P`).

## 8. Traps

- **Tournaments.** `card_iso_extends` recovers the deleted vertex from degrees; a tournament card
  does not give the score. §3 uses the degree sequence in every case.
- **Hypergraphs, infinite graphs.** `Finite V` and `ncard` throughout; nothing claimed.
- **n = 2.** `one_extension_no_rung2` with `S` on three vertices is true and harmless; no claim
  about reconstruction is made anywhere here.
- **Polarity.** High coverage is not evidence for a counterexample; a covered vertex only has a
  non-isomorphic mate. `SchurianNoRung2All` is not known to be true.
- **Not done, by the brief.** No enumeration of small graphs, so whether a rung-2 pair exists on
  few vertices is undecided here.

## 9. Next obligations

1. Review of `OneExt.lean`, `MinClass.lean` (fidelity of `htie` against round 78's `ApexTies`) and
   of the proof of A2 (§3), case 4 first.
2. `SchurianNoRung2 3`, fully typed in `Schurian.lean`: prove or find `H`, `S`, `S′`. In strongly
   regular ambients the best case found is 16 of 25.
3. For the blow-up mechanism: a construction in which the vertices of the smallest classes and
   the selector are themselves covered. `min_class_card` says this cannot come from sizes; it needs
   a second mechanism for single vertices. Typed form of the missing bridge: for a twin-free `Q`
   with sizes `a`, an isomorphism between two blow-ups induces `σ ∈ Aut Q` with `a∘σ = b`.
4. A decision for the coordinator: whether to allow one bounded exhaustive check for rung-2 pairs
   on few vertices (it would settle `SchurianNoRung2All` at the degree level or give the first
   rung-2 pair). Not run here.

## 10. Files

- `lean/Recon/Scratch/r82_rung2/{OneExt,MinClass,Schurian}.lean`
- `notes/sketches/conj_kelly_ulam/r82/rung2/`: `graphs.py` (named graphs), `amb.py`, `merge.py`,
  `perspec.py`, `run_batch.sh` (parallel runs through `borg schedule run`), `verify_pair.py`
  (second evaluator), `blow.py`, `bicone.py`, `leafrun.py`, `data/` (six graph6 lists), `logs/`,
  `*.lean.txt`. The raw per-run records (59 MB) were deleted; `./run_batch.sh <r> <chunks> <specs>`
  rebuilds `out/`, then `python3 merge.py out/<prefix>_*_<r>_c*.jsonl`.

## Addendum (main session): the degree-level statement fails at n = 8 [script]

`rung2/incl.py` lists every pair K ≇ G with equal degree sequences in which every card of G is a card
of K, for 3 ≤ n ≤ 8: none for n ≤ 7; four ordered pairs at n = 8 (two, and their complements),
rechecked by `rung2/incl_verify.py` (VF2 only).
Smallest: G = `Gh_gKc` (two card types, |Aut| = 8), K = `GPq?jC` (asymmetric), degrees 2⁴3⁴.
- "Equal degree sequences and card inclusion imply isomorphism" is therefore contradicted by explicit
  graphs, and with it `SchurianNoRung2All`, given §3's derived equivalence (unreviewed).
- **None of the four is on rung 2:** the walk profiles differ, no card is matched at a profile-equal
  vertex, and G and K are not even cospectral. So there is no rung-2 pair with n ≤ 8.
- Mechanism: G has two vertex orbits, so K only has to contain one card of each type. The matching is
  2-to-8, very far from a bijection. The walk ties exclude exactly this here.

## Corrections after review (main session, `review.md`)

- §3, case 4, a and a′ in different components of the complement: "Aut X is transitive on X∖{a}" does
  not follow. Repair: H is vertex-transitive, so Aut X, extended by the identity, moves a to any x in X;
  then {a,a′} lies in O′ and S maps to S′, a contradiction. The proposition stands [derived].
- §3, case 2, third sub-case: V∖a is a clique or a coclique; "perfect matching plus a point" cannot
  occur. The conclusion is unchanged.
