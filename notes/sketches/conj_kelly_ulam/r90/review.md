# Round 90 review: walk corank two, and round 89

Red team, 2026-12-30. Nothing here is checked. **[local]** = compiles in Scratch, standard axioms; **[script]** = files in
`review/`; **[derived]** = paper argument of this review. No gate, desk, git or borg action.

## Verdict

- No false theorem and no unfaithful definition found. `corankTwo_of_residual` is a correct reduction; alignment is right.
- **Main finding: I know no graph of the type that matters (p, q >= 2) that the checked steps miss.** Every corank-two graph
  on 6, 7 and 8 vertices, every witness of `close/` and every sampled bi-switch graph with p, q >= 2 is in the checked
  class `walk_rigid_apex` (WR). Both noH1 leaves carry the conjunct "not WR", so none of these graphs is in a leaf.
- `iso_of_not_two_two` is **vacuous whenever p >= 3 or q >= 3**, for every size of the other side: `sizes_le_two` [local].
- `TwoTwoCardMaps`: I could not break it. The argument is complete on paper, and "2 <= p" is not needed.
- Not ready to submit: `ResidualTwoTwo` is open, and the files are not gate-shaped.
- Round 89: five statements in the notes are stronger than what compiles; one of them is wrong as argued (section 4).

## 1. Definitions and theorems

| Item | Finding |
|---|---|
| `CorankTwo` | faithful: the rank of span{A^k 1 : k >= 0} over Q is exactly n - 2. Coranks 0 and 1 are not included; they are in the checked `walk_degree_corank_one` (DWC1) |
| `BiSwitch` | faithful. Entries 0, 1, -1, disjoint supports, G has the -1 pairs, K the +1 pairs; the diagonal is harmless. It does not say that a, b are non-zero; `biSwitch_ne` gets that from K != G |
| `WalkOrth`, `IsCardMap` | faithful. `IsCardMap` fixes the hole, so it is for aligned pairs only |
| `CorankTwoReconstructible` | `ClassReconstructible CorankTwo`; H is arbitrary. Faithful |
| `ResidualTwoTwo` | faithful, for all a, b. It is **equivalent** to the target, not weaker (identity alignment gives the converse). By `residual_iff` it is a non-existence statement |
| alignment | right: K := H.comap sigma, so K is isomorphic to H through sigma, and card K x to card H (sigma x). K = G is a separate case |
| `corankTwo_of_residual` | the residual is an explicit hypothesis; no circular import |

**Vacuity.** The hypotheses of `iso_of_not_two_two` can hold for p = q = 1: P4 (`Ck`) and 65 more graphs on 5 to 7 vertices
[script, `inst.log`]. That case is `iso_of_size_one`, which uses no card. For p >= 3 or q >= 3 they never hold:

```lean
theorem sizes_le_two {n : ℕ} (G K : SimpleGraph (Fin n)) (a b : Fin n → ℤ) (hc : CorankTwo n G)
    (hg : ∀ x, Nonempty (Recon.card G x ≃g Recon.card K x))
    (hs : BiSwitch G K a b) (hne : K ≠ G) (ha : WalkOrth G (fun v => (a v : ℚ)))
    (hb : WalkOrth G (fun v => (b v : ℚ))) :
    {v | a v = 1}.ncard ≤ 2 ∧ {v | b v = 1}.ncard ≤ 2
```

`lean/Recon/Scratch/r90_corank/review/Vacuity.lean` [local], archive `review/Vacuity.lean.txt`. Reason: the card map f becomes an
isomorphism that moves B, so e_v - e_f(v) would lie in span(a, b). `card_disagree` had this for p >= 2 only. The honest
English is: "an aligned hypomorphic K != G has no switched class of size 3 or more". The sentence "G ≅ K unless p = q = 2.
One agreeing card suffices" in `rounds/90.md` hides that for q >= 3 an agreeing A-card does not exist. I found no
instance for sizes (1, 2) either.

**Coverage by checked steps** (`cover.py`, encoded from the two `statement_lean` texts. Ranks are mod 2^61 - 1: "WR by full rank" is
exact over Q; "not WR" comes with an integer delta that satisfies all relations mod p).

| Corank-two graphs | number | in DWC1 | in WR | in neither |
|---|---|---|---|---|
| n = 3, 4, 5, all | 2, 5, 13 | 0, 0, 0 | 2, 4, 11 | 0, 1, 2 (`Ck`; `Dh_`, `Dlc`) |
| n = 6, 7, all | 40, 246 | 4, 44 | **all** | 0 |
| n = 8: all one-vertex extensions of all 7-vertex graphs, with repetitions | 32470 | 11742 | 32366 | **0** |
| witnesses A1, A4, AB of `close/` | 24 | 0 | **24** | 0 |
| random bi-switch, (p, q) = (2,2), (2,3), (3,3), n = 11 to 24 | 352 | 330 | **352** | 0 |
| the r89 `nonvac.py` family (3,3), (4,3) | 33 | 30 | **33** | 0 |
| local search for few WR vertices, bi-switch p, q >= 2, n = 11 to 17 | 184 runs | | | none; at least 4 WR vertices stay |
| local search, any corank-two graph, n = 9, 10 | | | | 15 found |

- The class is **not contained** in DWC1 and WR together: 15 graphs found on 9 and 10 vertices are outside both. All have an
  automorphism group of order 2, hence are not of type p, q >= 2.
- DWC1 asks for corank <= 1 after the degree-class indicators are added. A corank-two graph is outside it exactly when the
  walk null space sums to zero on every degree class.
- The family of the (3,3,12) instance that r89 `noh1.md` offers as "meets the leaf's metric clause" is in WR in 16 of 16
  corank-two samples. Such an instance is not a leaf member.
- These are samples plus n <= 8. They do not show that p, q >= 2 implies WR.

**A use for WR in the residual [derived; tested on 32020 hub vertices, no violation].** Let r be in the hub. If the walk null
space of G - r is only span(a, b), then WR holds at r. Reason: delta = alpha a + beta b must be >= 0 off N(r) and <= 0 on
N(r). If alpha != 0, then N(r) contains all of one of A+, A- and nothing of the other, but r has equally many neighbours in
both. The same for beta. So, with the checked WR step: **in the residual every hub card has walk corank at least 3.** The first
15-vertex witness fails this at four hub vertices. Direct candidate, truth unknown: "p = q = 2 and corank 2 imply WR at some
vertex". It would close the residual with a checked import and no card maps.

**Literature.** By row 6b of `novelty_open_core_lemmas.md`, `normal_form` is Zhu–Yue, arXiv:2609.36895v2, Thm 1.1 (reciprocal WQH
switch, unrefereed). Section 3 of the diam2 `walk_degenerate/t3.md` already has the reflection form A' = RAR and "|X| = 2 implies
K ≅ G". `close.md` cites neither and should. The card-map step, the extension by weight and `sizes_le_two` are not in those
records; whether they are known elsewhere is UNVERIFIED (repo notes only, no new search).

## 2. `TwoTwoCardMaps`: the attack failed

Let P be the card map, q = 2. The symmetric commutant gives for all i, j:
2([P²i = j] - [i = j]) = b(Pi) b(P⁻¹j) - b(i) b(j).

1. If P²i != i: j = i forces b(i) != 0 and b(Pi) != 0; j = P²i forces b(P²i) = -b(i). So P² = 1 off B.
2. If some i in B has P²i = i, the identity in j gives b∘P = ±b, which contradicts step 1 at any point moved by P². So
   P² = 1 everywhere. The sign + is excluded as for q >= 3 (sum of a over V - x). The sign - gives an isomorphism that
   moves B, excluded as in section 1.
3. Otherwise P² has no fixed point on B, P keeps B and |B| = 4: a 4-cycle whose square flips b.
4. c = -b∘P has sum 0 on B+ and on B-. The card matrix T commutes with C, so T c = -2 (a'∘P) + delta c. At v in A - x the left side
   is 0, because v sees exactly B+ or exactly B-. So a(Pv) = 0; and b(Pv) = 0 because P keeps B.

Every step is available at x in A. Not needed: agreement of the other cards, and **2 <= p** (p = 1 is covered by the argument of
section 1). The statement omits 3 <= n; harmless. Test: all 84 card maps at A- and B-holes of the 24 witness graphs have the
shape [script, `shape.log`]. The later items of `close.md` section 3 have gaps, which that file names itself.

## 3. What a submission would need

- **Child or root.** A child is possible. First child: `ClassReconstructible CorankTwo` with the definition written out. Second
  child: the leaf body and not CorankTwo. The R-file is `split_corankTwo`. Children need no approval; a reduction has 2 to 4
  children and the leaf must be frozen. The two noH1 leaves need separate child ids and L-files. As a root it needs two
  fidelity passes and human approval; that is better only as a stand-alone result.
- **Not now.** With the residual open the child would be an open step. By section 1 it removes from the leaf only corank-two
  graphs outside WR, and I know none with p, q >= 2. I would not split a leaf on it.
- **Provable in full today** [derived]: the smaller class "corank two, and G has no walk-orthogonal bi-switch pattern with p = q = 2".
- **Statement text.** `walkSpan` and `CorankTwo` live in Scratch and cannot be named in a statement. `walkSpan` uses `by classical`;
  use the elementary form of the DWC1 statement, or an explicit decidability instance.
- **Gate rules hit** (read from the rule list; the gate was not run):
  - imports of `Recon.Scratch.*` in `NormalForm` and `Close`: merge into one file. The import of the checked DWC1 file is allowed.
  - `#print axioms`: `CorankTwo` 237-240, `NormalForm` 803-807, `Close` 346-352.
  - `section tie` … `end tie`, `NormalForm` 95-143: use a namespace.
  - the word "class" in comments: `CorankTwo` 40; `Close` 105, 131, 139, 334.
  - helpers must sit in `Recon.Checked.L_<id>`, and the last theorem must have the prescribed one-line form.
  - No forbidden tactic, option, attribute or declaration kind in the helpers.

## 4. Round 89: notes against Lean

| Place | Claim in the note | What compiles |
|---|---|---|
| `design.md` §4 | "2^(n−1) for all n is equivalent to 2^n: take disjoint copies" [derived] | **Wrong as argued.** With K not isomorphic to G, a card map of the union would have to map an untouched copy of G onto a copy of K. Also no disconnected graph is in such a pair (checked `conj_kelly_ulam__disconnected`). It works only if the group already contains an isomorphism G → K |
| `design.md` §2 | "the minimum class is not the obstruction" [local] | `zero_class_covers` gives covered ports only. It does not say that the two graphs are non-isomorphic, and it holds for N1 = N2 = N3 |
| `system.md` §1 table, last row | "every odd loop … has a hole with a pinned card map" | also needs: every pair of the loop has a matching neighbour in the loop, K is τ-symmetric, m < n. §3 of the note states the first |
| `recut.md` §1 | `padding_embeds` "generalises `framed_reconstructible`" | no. The first concludes that G embeds in Q, the second gives an isomorphism for framed H1 graphs. Neither implies the other |
| `recut.md` §1 | "no pattern of blocks hides the choice" | `erasure_no_amplify` assumes that the map permutes the blocks, that it matches all labels but one, and equal label counts. A card map that breaks blocks is not covered |

As claimed: `local_kelly`, `local_kelly_self` (for set functions transported by the maps; for invariants other than the edge parity
the transport is immediate but not compiled), `parity_trap`, `port_bound` (the note states its hypotheses), `port_edges_bound`,
`twoGroupDead_of_holExp`. `HolExp` is presented as open, which is right.

**The n = 12 rank** was recomputed with separate code (`trees12.py`): 235 of 235 at n = 11 and **550 of 551 at n = 12**. The filed vector
satisfies all 2724 relations. The mod-p rank bounds the rational rank from below and the integer vector bounds it from
above, so 550 is exact. `LayerRigid 12 11` is contradicted by script only; the Lean file says so too.

## Files

`review/`: `cover.py`, `ext8.py`, `climb.py`, `climb22.py`, `inst.py`, `shape.py`, `trees12.py`, logs beside them; `Vacuity.lean.txt`.
From `lean/`: `lake env lean Recon/Scratch/r90_corank/review/Vacuity.lean`, exit 0 (needs the NormalForm olean).
