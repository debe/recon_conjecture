# Round 88, line PINNED: does H1 force a pinned card map at a blind moved hole?

Thinker handoff. Nothing here is checked. Labels: **[local]** = `lake env lean` exit 0, no placeholder,
axioms `propext, Classical.choice, Quot.sound`; **[script]** = explicit object or sampled design family,
logs in `r88/pinned/`; **[derived]** = paper argument, unreviewed. No gate, desk, git or borg action; no
tracked file edited; `r88/mostblind*` only read.

Setting: `τ` an involution in `Aut G ∩ Aut K`, `K = G^Q` a local twist, `u` a moved hole, widow
`a = τu`, `f : K − u → G − u` a card map, `b = f(a)`, `c = f⁻¹(a)`. Pinned: `b = a`.

## 0. Answer in one paragraph

The question splits into three statements with three different outcomes.
(i) "Every card map at a moved hole is pinned" is contradicted under H1 by an explicit 9-vertex D2H1
graph (`unpinned_n9.txt`, `K ≅ G`, hole pair with matching neighbours, one pinned and one unpinned
non-twin card map) [script, two separate checks]. (ii) "Some card map is pinned" without a hypothesis on
the pair is contradicted by MOSTBLIND's `tc_witness` (their result); the dichotomy compiled here says
exactly why that mechanism needs a pair with no matching neighbour. (iii) "Some card map is pinned when
the hole pair has a matching neighbour" (O4 of `pinned_pair_sep` in its live form) is **not settled**:
no proof, and no exotic hole in five design families [script]. What compiles is the unpinned completion
of round 84's `one_card_tear`: **a card map that commutes with `τ` wherever it can gives `K ≅ G`, or
else it is the M2 mechanism (widow to a fixed vertex, `c` fixed, no matching neighbour)**. The route
proposed in the task (walk block inversion + orbit separation along the iterates of the widow) cannot
decide (iii): H1 does not make the widow walk-named in its card (§4).

## 1. Lean artifacts [local]

`lean/Recon/Scratch/r88_pinned/ChainTear.lean` (archive `r88/pinned/ChainTear.lean.txt`), imports
`Mathlib` only, any `Fintype` vertex type, proof compile:

```
cd lean && lake env lean Recon/Scratch/r88_pinned/ChainTear.lean      # exit 0, no warning
#   chain_core, chain_shape, chain_tear_iso, unpinned_tear, fixed_image_c, comm_dichotomy, match_tear :
#   [propext, Classical.choice, Quot.sound]
```

Common hypotheses `(H)`: `hτ : ∀ v, τ (τ v) = v`, `hG`, `hK` (`τ` preserves `G`, `K`),
`hLT : LocalTwist G K τ` (verbatim r84/r87 shape), `hu : τ u ≠ u`, `f : Equiv.Perm V`, `hfu : f u = u`,
`hf : ∀ x y, x ≠ u → y ≠ u → (G.Adj (f x) (f y) ↔ K.Adj x y)`. Write `c := f.symm (τ u)` and
`Comm := ∀ z, z ≠ u → z ≠ τ u → z ≠ c → z ≠ τ c → f (τ z) = τ (f z)`.

| Declaration | Statement | Role |
|---|---|---|
| `chain_core` | explicit points `a = τ u`, `f a = b`, `f c = a`, `f (τ c) = τ b`, `Comm` ⟹ `∀ x y, G.Adj (swap a b (f x)) (swap a b (f y)) ↔ K.Adj x y` | the isomorphism is `swap a b ∘ f`; pinned case included |
| `chain_shape` | `τ (f (τ u)) ≠ f (τ u)`, `Comm` ⟹ `f (τ c) = τ (f (τ u))` | the chain has length 1 (C2.8: m = 1) as soon as the widow image is moved |
| `chain_tear_iso` | `(H)`, `f (τ c) = τ (f (τ u))`, `Comm` ⟹ `Nonempty (K ≃g G)` | |
| `unpinned_tear` | `(H)`, `¬ Nonempty (K ≃g G)`, `τ (f (τ u)) ≠ f (τ u)` ⟹ `∃ z, z ≠ u ∧ z ≠ τ u ∧ z ≠ c ∧ z ≠ τ c ∧ f (τ z) ≠ τ (f z)` | tear off the chain, moved widow image |
| `fixed_image_c` | `τ (f (τ u)) = f (τ u)`, `Comm` ⟹ `τ c = c` | counts `τ`-fixed points |
| `comm_dichotomy` | `(H)`, `Comm` ⟹ `Nonempty (K ≃g G) ∨ (τ (f (τ u)) = f (τ u) ∧ τ c = c ∧ ∀ j, j ≠ u → j ≠ τ u → (G.Adj (τ u) j ↔ G.Adj (τ u) (τ j)))` | **main statement** |
| `match_tear` | `(H)`, `¬ Nonempty (K ≃g G)`, `j ≠ u`, `j ≠ τ u`, `¬ (G.Adj (τ u) j ↔ G.Adj (τ u) (τ j))` ⟹ `∃ z, z ≠ u ∧ z ≠ τ u ∧ z ≠ c ∧ z ≠ τ c ∧ f (τ z) ≠ τ (f z)` | **leaf form**: any card map, pinned or not |

No H1, no deck. Proof idea of `chain_core`: transporting through `f`, `τ`, `f` gives that `a` and `b`
have the same neighbours off `{u, a, b, τb}`; the one remaining neighbour `τb` is settled by a degree
count at the widow (`deg_K a = deg_G a` for a twist, `K(a,u) = G(a,u)`); then `swap a b ∘ f` is pinned and
commutes with `τ` off the pair, and the second half of r84 `one_card_c22` applies.

Relation to earlier compiled work. r84 `one_card_tear` (hypothesis `MatchBlock`) asserts a tear at some
`z ∉ {u, τu}`. For an unpinned map that is empty: `z = c` is a tear for free (`τ f(c) = u` is not a
value of `f`). `match_tear` has the same hypotheses and excludes `c, τc`; for a pinned map (`c = τu`) it
is `one_card_tear`. In the language of `pinned_pair_sep` C2.8 (θ = τfτf⁻¹): `Comm` says θ is the
identity wherever it is not forced to move, so the compiled statement is "m = 1 and θ_W = 1 ⟹ K ≅ G or
M2", which addresses the second half of O7 for chain length 1, without H1. The notebook had "θ_W = 1 ⟹
twin type" and C1.11 "twin type ⟹ a pinned map exists"; I did not find the conclusion `K ≅ G` or the
exact exception there.

Statement probe `lean/Recon/Scratch/r88_pinned/PinCandidate.lean` (archive
`r88/pinned/PinCandidate.lean.txt`; imports `Mathlib`, `Recon.Basic`; exit 0): candidate `def`s
`PinAtMatch`, `PinAtMatchDeck`, `ExoticDead` (truth unknown) and the one-line consumers `deck_of_one`,
`exoticDead_of_pin`. Statement compile only for the candidates.

Script test of `chain_core` (`thmA_test.py`, class systems of equivariant-off-chain maps, 1248 sampled
twists, 263 with `K ≠ G` as labelled graphs): `swap a b ∘ f` is an isomorphism in all [script].

## 2. The three variants

**(i) All card maps pinned: contradicted [script].** `r88/pinned/unpinned_n9.txt`: n = 9, pairs
(1,3), (2,4), (5,6), (7,8), fixed 0; 17 edges; both diameters 2; H1 exact (rank 5 = 5 orbits); Q = {5-7}
is a cut, so `K ≅ G`. Hole 6, widow 5: exactly two card maps `K − 6 → G − 6`; one pinned, one with
`5 ↦ 7 ↦ 8 ↦ 5` and `1 ↦ 4 ↦ 2 ↦ 1` (widow image moved, `a`, `b` not twins in `G − u`, tears at
1, 2, 3, 4). The hole pair has matching neighbours (pairs of 1 and of 7). Checks: `cert_check.py`
(direct verification of the stored permutation, no library; `unpinned_n9_cert.log`), `tc_chain.py`
(networkx; `unpinned_n9_chain.log`), and MOSTBLIND's `check_mb.py` run read-only (own
individualise-and-refine, exact fractions; `unpinned_n9_check_mb.log`). Consequence: any leaf lemma must
be about the existence of a pinned map, never about all card maps; and the card `G − u` of an H1 graph
can have an automorphism moving the widow.

**(ii) Some card map pinned, no hypothesis on the pair: contradicted by `tc_witness` (MOSTBLIND).**
Chain structure on their witnesses, by my own loader (`tc_chain.py`, logs `tc_chain_tc_witness.log`,
`tc_chain_d5tc_witness.log`) [script]: at each of the 8 blind holes of `tc_witness` (and the 4 M2 holes
of `d5tc_witness`) every card map seen (64 resp. 8 per hole) has `b = c =` the `τ`-fixed slot vertex,
**0 tears off the chain**, and the hole pair has no matching neighbour. This is the second branch of
`comm_dichotomy` verbatim: on the witnesses [script] neither "widow image moved" in `unpinned_tear` nor
"matching neighbour" in `match_tear` can be dropped, and by the dichotomy [local] M2 is the only way a
card map commuting with `τ` off its chain can exist when `K ≇ G`. At the 4 pinned holes of
`d5tc_witness` (matching neighbours present) every card map has 9 tears off the chain, as `match_tear`
requires. The chain argument does use the matching neighbour: it enters only in the branch "widow image
`τ`-fixed", exactly where `tc_witness` lives.

**(iii) Some card map pinned, matching neighbour present: open.** Candidate `PinAtMatch`
(`PinCandidate.lean`). No proof. No exotic hole (H1, matching neighbour, every card map unpinned,
`K ≇ G`) in the design families of §5. This is O2/O4 of `pinned_pair_sep`; nothing here excludes the
exotic kernel beyond `match_tear`.

## 3. What one card gives and what the deck adds

One card `f : K − u → G − u` (no H1) [derived unless marked]:
1. `deg_{G−u}(b) = deg_{G−u}(a)`; `G − {u, b} ≅ K − {u, a}`; if `Q ⊆ star(i)`, `a` and `b` are
   removal-similar in the card `G − u`, hence walk twins there (r71 `pseudo_walks` [local]).
2. θ = τfτf⁻¹ : `G − {u, b} → G − {a, τb}` (C1.12, C2.8, paper).
3. `comm_dichotomy`, `match_tear` [local]: with `K ≇ G` and a matching neighbour, θ moves a point
   outside `{u, a, b, f(τc)}`.
4. Closed walks: `c^{G−u}(b) = c^{K−u}(a)`, and `c^{K−u}(a) = c^{G−u}(a)` iff the signed tie
   `d_K(a) = d_G(a)` holds (from `c = 2sd/(s+d)`, `s` common to `G` and `K`).

The full deck adds exactly the signed tie at every vertex (round 56, a leaf conjunct), hence item 4
becomes "`b` is a closed-walk twin of the widow in the card" (r71 `widow_twin` [local], already known).
It adds no statement that names the widow among its walk twins.

## 4. Why the walk-chain route does not decide (iii) [derived + script]

For `y ≠ u`: `W_G(y) − W_G(f⁻¹y) = t · W_G(u) · (R_C ν)(y)`, `C = G − u`,
`ν = 1_{N_G(u)} − 1_{f N_K(u)}`. H1 separates `τ`-orbits of `G` by walk vectors and degree classes of
`G`; the card map preserves walk vectors of the card. The difference is the correction term above, which
is not zero for an unpinned map and is not constrained by H1: in `unpinned_n9` the widow 5 and its image
7 are similar in the card `G − 6` (an automorphism of the card maps one to the other), so every card
invariant, walks included, agrees on them, under exact H1. So no argument that uses only walk numbers of
the card and orbit separation in `G` can force `f(a) = a`; iterating `a, f(a), f²(a), …` produces the
chain of C1.12 and its Toeplitz/Hankel frame (C2.8), not a contradiction. Order ≥ n information would
have to enter through how `f` meets `τ` (the tears), and that is exactly what is not available.

## 5. Design families searched for an exotic hole [script]

Each family prescribes `(τ, f, u)`, forms the classes of edge slots forced by "`G` is `τ`-symmetric,
`K − u = f⁻¹(G − u)`, `K` is `τ`-symmetric", samples 0/1 on the classes, keeps genuine twists, tests H1
(rank mod 2⁶¹ − 1) and `K ≅ G` (networkx). No enumeration of graphs. Tools: `rot3.py`, `gensys.py`.

| Family | `f` | H1 twists seen | `K ≇ G` among them |
|---|---|---|---|
| 3-cycle rotational (`rot3.py`, `rot3_hits.py`): `f = g ∪ (a b τb)`, `g` in a 2-generated group with `τ` | groups of order 12 … 240, n ≤ 16 | 5400 | 0 |
| same, restricted to non-bridge twisted block (`rot3_noniso.py`, 8898 group designs) | | 0 (H1 defect ≥ 1 always) | n/a |
| `c = τb` class systems (`ctb.py`, ≈ 148 000 systems) | `p = e∘τ`, `e ∈ Aut(X_i − b)` | 0 on non-bridge blocks (defect ≥ 1) | n/a |
| pure cyclic Kocay design (`cyc.py`, L = 5 … 13) | rotation, `τ` reflection | 5297 | 0 |
| two strands (`strands.py`, 172 designs), variant S is `Comm` | | 0 (260 twists, all H1 defect ≥ 1) | n/a |
| widow to a fixed vertex with tears (`bfix.py`, 2179 designs) | `(a b)` or `(a b c)` × lines, inverted 3-cycles, … | 11277 (all with `(a b)`) | 0 |

Obstruction seen in the rotational family [derived]: the walk span on `W = V ∖ {u, a, b, τb}` lies in
the `Γ`-invariants plus two vectors (`Γ = ⟨g, τ⟩`), so H1 needs every irreducible `π` of `Γ` in `ℂ[W]`
to have `π^τ` spanned by the two attachment vectors. Regular `A₄` orbits fail (defect ≥ 2 per orbit),
`A₄` on 4 points passes and has a hidden `S₄` symmetry making the twisted block a bridge; `S₄`, `A₅`
fail on higher-dimensional constituents. With a dihedral `Γ` or a commuting-odd `g`, `τA = A` and the
block is a bridge. In defect-1 cases the invisible vector is a `τ`-invariant eigenvector `e_p − e_q` on
two quotient-twin pairs (`lowlook.py`). This is a statement about designs, not about all counterexamples.

Chain length 2 with θ = id off the chain pairs (`m2test.py`, 118 sampled twists, none with H1): `K ≅ G`
in all. So the m = 1 statement may extend; not attempted in Lean (the map is no longer a transposition;
`c_k ↦ c_{m−k}`, `τc_k ↦ τc_{m+1−k}` needs the Hankel symmetry `h(j) = h(2m+1−j)`, which the degree
count gives only for m = 1).

## 6. If a pin were available (task item 2): what it would give

Honest reading. A pinned map at every blind moved hole gives r87 `pinned_tie` (walk ties at the widow:
already leaf conjuncts, round 56) and puts each such pair in case (P) of C1.11, i.e. in the O1 kernel
(odd `κ ∈ Aut(G − P_i)` with `τκτ = κ⁻¹`, `κA = A △ P_J`). It does not by itself give anything on the
leaf beyond round 56 and `pinned_pair_sep`; O1, O5, O6 keep their statements. Because (iii) was not
reached, O1/O5/O6 were not attacked "with the pin for free". What this round adds on the leaf is
independent of the pin: at every blind moved hole with a matching neighbour, **every** card map (not
only pinned ones) tears off its chain (`match_tear`).

## 7. Restatement check, tournament filter, consumers

| Lemma | Restatement check | Tournament filter | Consumer on the leaf |
|---|---|---|---|
| `comm_dichotomy`, `match_tear` | hypothesis is one card map of prescribed shape, conclusion is the global isomorphism; a global isomorphism restricted to the card is pinned up to `τ` under H1, so the lemma is not a restatement of `K ≅ G`. It is a kill lemma: it removes a shape of card map and transports nothing | uses `A = Aᵀ` only for bookkeeping; the same shape statement would be expected for digraphs. It claims no reconstruction, so it does not conflict with Stockmeyer; by the same token it carries no order ≥ n information (the commuting hypothesis is the order-n input and is assumed) | `CycleBlindDead` (r84/r85): replaces `one_card_tear` at every blind hole of the cycle, now for unpinned maps too; C2.8/O7 for m = 1 |
| `unpinned_n9` witness | n/a | n/a | contradicts the variant "all card maps pinned" [script]; D2H1 satisfied, `K ≅ G` (not a leaf member) |
| `PinAtMatch` (candidate) | under H1 a global isomorphism gives a pinned map (`orbitwise_of_iso`, MOSTBLIND [local]), so on `K ≅ G` the candidate holds [derived]; on `K ≇ G` the one-card form is not implied by the leaf being empty (blind at one hole is weaker than hypomorphic), while the deck form `PinAtMatchDeck` is implied by the conjecture [derived] | H1 and matching blocks, as every r84–r87 statement | O1 kernel only; does not close the leaf |

Excluded by the round-88 brief: none of the compiled lemmas outputs a signed closed-walk tie, and none
depends on a unique shortest odd cycle.

## 8. Next missing lemmas (fully quantified)

1. `Recon.Scratch.R88PinCandidate.PinAtMatch` (typed, truth unknown): for `H1 G τ`, `τ ∈ Aut K`,
   `LocalTwist G K τ`, `MatchBlock G τ u j`, `Nonempty (card K u ≃g card G u)`:
   `∃ f, CardMap K G u f ∧ f (τ u) = τ u`. Equivalent on the leaf to "no exotic hole at a pair with a
   matching neighbour" (`ExoticDead`). A counterexample needs a card map with a tear off its chain
   (`match_tear`) and, in the rotational family, a group passing the multiplicity test of §5 on a
   non-bridge block.
2. Chain length m ≥ 2 (not typed): for a card map whose θ = τfτf⁻¹ fixes every vertex outside the
   pairs of its chain `a = c_0, …, c_m = b`, is `K ≅ G` or the pair without matching neighbour? Script:
   yes on 118 twists with m = 2 (no H1 instance among them).
3. Widow image `τ`-fixed with a matching neighbour (not typed): in `bfix.py` only the hole block `(a b)`
   (so `c = b`) produced H1 twists, all with `K ≅ G`; `(a b c)` with `b ≠ c` fixed produced none. No
   argument.

## 9. Files

`lean/Recon/Scratch/r88_pinned/ChainTear.lean`, `PinCandidate.lean` (archives in `r88/pinned/*.lean.txt`).
`r88/pinned/`: witness `unpinned_n9.txt` with `unpinned_n9_cert.log`, `unpinned_n9_check_mb.log`,
`unpinned_n9_chain.log`; `unpinned_inst.py`, `cert_check.py`, `tc_chain.py` (+ `tc_chain_*.log`);
`thmA_test.py` (+ log); `m2test.py` (+ logs); design tools `rot3.py`, `gensys.py`, `strands.py`,
`bfix.py`, `ctb.py`, `cyc.py`, `rot3_hits.py`, `rot3_noniso.py`, `rot3_cr.py`, `lowlook.py`,
`hitlook.py`, `a4design.py`, `a4stat.py`, `a4look.py` and their logs. Script runs were capped at 60 to
110 seconds (the brief asked for about a minute; several sweeps used the full cap). Runs were started as
plain background jobs, not through `borg schedule`.


## Correction after review (r88/review.md)
"Walk and orbit-separation data cannot decide" the existence of a pinned map does not follow from `unpinned_n9`:
there the widow and its image are similar in the card, which itself yields a pinned map. The example contradicts only
"every card map is pinned". A real obstruction needs f(a) walk-equal but not similar to the widow; none is known.
The new part of `match_tear` (unpinned map, matching neighbour, K not isomorphic to G) has no recorded instance.
