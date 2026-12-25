# r53 core: red-team review of `kocay` and `twist`

Status words: nothing below is **checked**. Both drafts are local compiler artifacts (Scratch).
The witness is a script result, so it is evidence and not a result. This review is a
development handoff and does not accept anything.

## 0. Reproduction

- Drafts are byte-identical to the archives (`diff` clean). sha256 values: kocay `22ba83e3…963d`,
  twist `eaee1f04…73c4`.
- Recompiled each once, with `cd lean && borg schedule run --label r53rev -- lake env lean <file>`.
  Both exited 0 with no diagnostics.
- My own probes add `#print axioms` and `example`s to verbatim copies of the drafts:
  `review_probe_kocay.lean.txt` and `review_probe_twist.lean.txt` (live copies are in
  `lean/Recon/Scratch/r53_review/`). Both exited 0. Every listed declaration depends only on
  `[propext, Classical.choice, Quot.sound]`.
- The drafts contain 0 `sorry/admit/axiom/native_decide` and no other gate-forbidden token.
  The only exception is 8 `#` characters in kocay's `/-! ## …` doc headings, which the
  handoff already notes.
- kocay imports these dependencies: `L_kelly_hom_count` (incl. the helper `matching`, `Proper`,
  `Onto`, `ontoCongr`), `L_kelly_edge_count` (incl. `ncard_eq_of_iso`) and
  `L_conj_kelly_ulam__disconnected__iso_of_component_counts` (helper `match_fibres`). All three
  files exist on `origin/main` (1799e95), and their ledger status on main is `checked`. twist
  imports only `Mathlib` and `Recon.Basic`.
- No circular use was found. `conj_iff_core_hom` uses `Recon.ReconstructionConjecture` only as
  one side of an `↔`, never as a hypothesis of anything else.

## 1. kocay: verdicts

| Claim | Verdict |
|---|---|
| `S_kocay` (spanning copies of disconnected F) | **Compiles; faithful.** Details below. |
| `connected_spanning_count` | Compiles, faithful. `3 ≤ n` is **necessary**: at n = 2, K₂ has 1 connected spanning subgraph with 1 edge and 2K₁ has 0. |
| `spanning_tree_count` | Compiles, faithful. `3 ≤ n` is necessary for the same reason (1 vs 0). |
| `top_layer_identity` | Compiles. It is a bound-free identity and a correct reformulation. |
| `hom_deficit`, `iso_iff_hom_le` | Compile. `3 ≤ n` is necessary: at n = 2, G = 2K₁, K = K₂ gives hom = 4, \|Aut\| = 2, 4 + 2 ≠ 4. |
| `conj_iff_core_hom` | Compiles. It is an **equivalence with the conjecture**, so `S_core_hom` must never be proposed as a root or child (that would restate the conjecture). |
| `kocay_cover`, `kocay_cover_count` | Compile. In the text, `SimpleGraph.map` takes a plain function (Mathlib `Maps.lean:57`, `map (f : V → W)`), so `(B i).map (f i)` is the image graph of the hom as intended. k = 0 is harmless: the union is ⊥, which is not connected for n ≥ 3, so 0 = 0. |

**Fidelity of `S_kocay`.**
- `H : SimpleGraph (Fin n)`, `H ≤ G` is exactly a spanning subgraph (same vertex set, edge
  subset).
- `Nonempty (H ≃g F)` counts *labelled* subgraphs: distinct edge sets. This is Kocay's s(F, G),
  the number of subgraphs isomorphic to F, not homs and not copies up to Aut. The bridge
  `card_inj_eq_copies_mul` (#inj homs = copies · \|Aut F\|) is exactly this normalisation.
- The set is finite (`Set.toFinite`, in the probe), so `ncard` is the true count.
- Edge cases:
  - F with isolated vertices is not connected and is included.
  - F = ⊥ gives 1 = 1.
  - F with more edges than G gives 0 = 0.
  - F = G for a disconnected G re-derives the checked disconnected class (`reconstructible_of_not_connected`, sanity only).
  - At n = 0, ¬F.Connected holds vacuously and G = K.
  - At n = 1, F is connected, so the statement is vacuous.
  - At n = 2, only F = ⊥ qualifies and the anchor pair gives 1 = 1. My probe compiles this from `anchor_two_vertices_hypomorphic`.
- The `3 ≤ n` in `S_kocay` is **unused**. My probe compiles the bound-free form. Either text is
  true, and the bound-free one is strictly stronger.
- The candidate texts in `statement_probe.lean` are closed by the compiled theorems in the desk
  context: `example : Recon.Statements.S_kocay_spanning_disconnected_count := kocay`, and the
  same holds for connected/tree/top-layer/cover, plus `↔` for core_hom (probe file). So the
  probe texts and the proved statements agree.

**Literature (all UNVERIFIED, primary sources not read):**
- W. L. Kocay, "On reconstructing spanning subgraphs", Ars Combin. 11 (1981) 301–313.
- W. L. Kocay, "Some new methods in reconstruction theory", LNM 952 (1982): Kocay's lemma.
- W. T. Tutte, "All the king's horses", in *Graph Theory and Related Topics* (1979): spanning
  trees, Hamiltonian cycles and the characteristic polynomial are reconstructible.
- Bondy's *Reconstructor's manual* (1991) gives the disconnected-spanning corollary.

The result is a known foundation theorem, which is fine. Its proof route (hom/injective split
plus the checked proper-subset matching) is pure counting, and, as the handoff says, it
transfers to digraphs and hypergraphs. So it cannot by itself touch the core.

**Root recommendation.** Propose only if a consumer is planned, since roots cost human
approval and none of these closes a leaf. If proposed, use program `kelly` and at most these
two texts:

```lean
-- kelly_spanning_disconnected_count  (bound-free; strictly stronger, still true)
∀ n : ℕ, ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K → ∀ F : SimpleGraph (Fin n), ¬ F.Connected → {H : SimpleGraph (Fin n) | H ≤ G ∧ Nonempty (H ≃g F)}.ncard = {H : SimpleGraph (Fin n) | H ≤ K ∧ Nonempty (H ≃g F)}.ncard
-- kelly_spanning_tree_count  (Tutte's corollary; needs 3 ≤ n)
∀ n : ℕ, 3 ≤ n → ∀ G K : SimpleGraph (Fin n), Recon.Hypomorphic G K → {H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree}.ncard = {H : SimpleGraph (Fin n) | H ≤ K ∧ H.IsTree}.ncard
```

The `3 ≤ n` form of the first (the handoff text) is also acceptable.
- `connected_spanning_count` is the natural third text if the Hamiltonian line is pursued.
- `top_layer_identity` and `cover_count` are better kept as helpers inside a consumer's proof
  file.
- **Do not propose `S_core_hom`.**

## 2. twist: verdicts

| Claim | Verdict |
|---|---|
| `tw`/`Mg` = checked encoding | **Confirmed.** The `rfl` example compiles. `tw G τ Q` and `Mg G τ` are definitionally the `let`-bound `twist Q` and `M` of `S_found_matching_twist_normal_form` / `_iso_cut`. `Fin n ≃ Fin n` vs `Equiv.Perm` is the same type. |
| `twist_sym_part`, `twist_anti_part`, `odd_of_D` | Compile; statements read correctly. The hypothesis `Q ⊆ E(M_τ)` is used; it is not vacuous. |
| `blind`, `blind_mat` | **Correctly stated and proved.** `A' = U A U⁻¹` with `U = e + W f`. It needs τ-invariance of `A` only, not of `A'`, and no symmetry, so it is slightly stronger than the docstring. The pointed conclusion is right: at an s-fixed v, the ½(sym)+½(transported anti) entries recombine to `(A^k) v v`. |
| `blind_shift`, `twist_blind`, `twist_pow_sym` | Compile. `J` and `1` satisfy both invariances, so the generalized spectrum and the complements follow. |
| `TutteCharpolyTarget`, `BlindWitnessTarget` | Defs only, **not theorems**. They are correctly labelled. The witness is not in Lean. |

**Witness: re-run and independent check.**
- `python3 -I witness.py` in a fresh dir reproduces `witness.log` byte-identically.
- My own checker (`review_witness_check.py`; sympy `DomainMatrix` over ℤ/ℚ and networkx)
  builds G with the script's `build(0)` but builds K **from the Lean `tw` definition** with
  `Q = {s(0,2), s(0,4)}`. It confirms:
  - τ = x ↦ x xor 1 on 0..17 is an involutive automorphism.
  - H1: the rank over ℚ of {A^k 1, k ≤ n} ∪ degree indicators is 12, which equals the number of
    τ-orbits. All these vectors are τ-symmetric, so their ℝ-span is all τ-symmetric f. That is
    exactly the real H1 of `S_found_matching_twist_iso_cut`. The script's mod-p rank is a valid
    lower bound for this.
  - `Q ⊆ E(M_τ)`, with M computed from the Lean `Mg` formula.
  - Q is not a cut: a brute force over all 2⁹ selections S of representatives agrees with the
    script's ℤ₂ system.
  - G ≇ K. This also follows from the checked `iso_cut`, given H1 and non-cut.
  - Equal charpoly; equal charpoly of the complements; equal charpoly at every identity-aligned
    card and its complement.

**Artifact defect (concrete, minor).** The graph6 strings in `witness.log` and `handoff.md`
are **not in the script's labelling**. `nx.to_graph6_bytes` relabels in node *insertion order*,
and `convert_node_labels_to_integers(ordering="sorted")` keeps that insertion order. Each string
is correct up to isomorphism (verified). But the decoded pair is not the aligned pair (G, G^Q):
τ = x xor 1 is not an automorphism of the decoded G, and the decoded K ≠ tw(decoded G). Anyone
re-checking "aligned cards" or `hσ` from the strings will get wrong answers. Fix: emit graph6
from the adjacency matrix with an explicit identity node order.

**Scope of the conclusion "pure spectral route to ML is dead": overstated.** It is justified
only for spectral data at deletion depth ≤ 2. I computed:

| Data (identity alignment G ↔ K) | Equal on witness? |
|---|---|
| charpoly of G, complement, all A + c·1 + t·J | yes (compiled reason) |
| charpoly of every card G − v and its complement | yes |
| multiset {charpoly(G − v − u)}_u for every v (spectra of each card's cards) | **yes** (new; strengthens the handoff) |
| multiset {charpoly(G − S) : \|S\| = 2} | yes (24 of 210 pairs differ pointwise) |
| multiset {charpoly(G − S) : \|S\| = 3} | **no** (64 polynomials with different multiplicity; 336 of 1330 triples differ pointwise; confirmed with both sympy and the script's Faddeev–LeVerrier) |
| multiset {charpoly(G − S) : \|S\| = 4} | **no** |
| induced-subgraph iso-type counts on 4, 5, 6 vertices | yes |
| degree sequence, edges, triangles | yes |

The multiset of characteristic polynomials of the (n−3)-vertex induced subgraphs is deck data
for every graph (Kelly: induced counts of order < n), and it is spectral. On this witness it
**separates** G from G^Q. So the witness does not show that "spectral data cannot prove ML". It
shows that the spanning spectral layer (Tutte-type data), together with card spectra and
cards-of-cards spectra, is blind. The correct wording is "dead at deletion depth ≤ 2 on the
necklace profile". This is a scope correction, not a refutation of any compiled statement.

**Hamiltonian sketch.**
- The identity `2n·#Ham(G) = Σ_{W⊆V} (−1)^{n−|W|} tr(A[W]^n)` is **correct** for n ≥ 3. A
  closed n-walk whose support is all of V visits each vertex once, so it is a Hamiltonian cycle
  with 2n start/direction choices.
- The deduction "for hypomorphic G, K: 2n(#Ham G − #Ham K) = tr A_G^n − tr A_K^n" is
  **correct**, because the |W| < n terms are Kelly data. Also tr(A^k) for k < n is Kelly data
  and Newton's identities apply in characteristic 0. So, *on hypomorphic pairs*,
  deck ⇒ #Ham ⟺ deck ⇒ charpoly, and "adds nothing beyond charpoly" is right.
- "**…and is blind wherever twist_blind applies**" is an **invalid inference**. The identity
  ties #Ham to traces only when the |W| < n terms agree, that is for hypomorphic pairs.
  twist_blind pairs need not be hypomorphic; the witness is not (0/21 cards match). On the
  witness the depth-3 spectra already differ, so the proper-W trace terms are not controlled.
- This is not refuted numerically: my Held–Karp count (`review_ham.c`, tested on K₅ = 12 and
  K₈ = 2520) gives #Ham = 0 for both G and K.
- The theta remark has the same gap: "spanning-theta difference = hom difference" needs a
  hypomorphic pair. The witness compares hom counts, and those are what it shows equal.

## 3. Value and next obligation

**Progress on a leaf: none.** No frozen leaf is reduced, and no consumer of these lemmas exists.
- kocay is a correct, compiled foundation of known results (Kocay/Tutte layer), plus one
  reformulation that is equivalent to the conjecture.
- twist is a compiled blindness criterion plus a script witness: a well-documented **dead end**
  for depth ≤ 2 spectral arguments on ML. It is worth logging as such, with the scope
  correction above.

**Twist thinker's candidate (N2: card isos cannot preserve the s-fixed/s-moved partition unless
Q is a cut).** It is not yet a formal obligation, and it has no consumer:
- (a) s is not canonical. It is any permutation satisfying `hσ`, and the witness already has
  two (s0, s1) with different fixed sets, so "the partition" is ill-defined.
- (b) On a card the deleted vertex breaks the orbit partition, and the statement does not say
  which orbits count.
- (c) Even if proved, it yields no contradiction without a second lemma forcing card isos to
  preserve that partition. That second lemma is the ML wall ("missing τ-orbit-preserving card
  map", open_core §2) restated.
- (d) It cannot be tested on the witness: there are no card isos there (0/21 aligned cards
  isomorphic).

Not recommended as stated.

**Kocay thinker's candidate (Hamiltonian count via `kocay_cover` with (C_r, K₂^{n−r}) +
unicyclic lemma).**
- The paper argument checks out:
  - A connected union with ≤ n edges and r ≥ 3 is never a tree, since a cycle into a tree
    covers ≤ r/2 edges and r/2 + n − r < n − 1.
  - So the r cycle edges are distinct and form a closed trail in a unicyclic graph, which must
    be its unique cycle.
  - The multiplicity is 2r·(n−r)!·2^{n−r}.
  - `connected_spanning_count` at j = n then isolates U_n = #Ham.
- It would give Tutte's theorems (#Ham and charpoly reconstructible), a genuine foundation that
  is graph-specific in the cycle-type step.
- But by the identity above it is equivalent to charpoly reconstructibility on hypomorphic
  pairs, and charpoly is blind on the necklace witness. So it **adds nothing for ML**. It costs
  a unicyclic structure lemma that Mathlib lacks. Only pursue it as library foundation.

**Most promising next formal obligation (my recommendation).** Neither candidate. The one new
datum from this review is where the witness separates: deletion depth 3, i.e. order-(n−3)
induced data, while depths ≤ 2 and induced orders ≤ 6 are blind.
- The useful formal step is the compiled *depth extension* of `blind`. State in Lean, against
  `tw`/`Mg`/`Dg`, which deleted sets S (as a function of the s-fixed sets) satisfy
  `charpoly((tw G τ Q) − S) = charpoly(G − S)`. From `blind`'s pointed form: every S whose
  vertices are all fixed by a single admissible s.
- A pair or triple not fixed by any single s is then the exact location any ML proof must use.
  This gives a typed target for a by-cases reduction of the necklace profile, instead of more
  spectral moments.
- This is a suggestion, not a reduction. Its downstream use is unverified, and it rests on one
  witness, so it is evidence only.

## Files

- `notes/sketches/r53_core/review_probe_kocay.lean.txt`: verbatim kocay plus candidate texts plus
  `example`s plus axioms. It compiles.
- `notes/sketches/r53_core/review_probe_twist.lean.txt`: verbatim twist plus `#check` plus axioms.
  It compiles.
- `notes/sketches/r53_core/review_witness_check.py`: the independent checker, with K built from the
  Lean `tw`, plus the graph6 labelling test.
- `notes/sketches/r53_core/review_witness_depth3.py`: depth-3 multiset difference using the script's
  own charpoly.
- `notes/sketches/r53_core/review_ham.c`: Held–Karp Hamiltonian count.
- To reproduce the Python checks: copy `witness.py` without its last line `main()` to
  `wit_build.py` in the scratch dir named in the scripts, then run with `python3 -I`.
