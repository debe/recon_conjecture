# Round 42 handoff: the clauses are free in all four frozen leaves

Status: **nothing checked, nothing submitted, no gate command, no desk write, no git.**
Everything below is a local compiler artifact in `lean/Recon/Scratch/` (archived here as
`.lean.txt`). No proof of any leaf, no proof of any negated twin. A local compile is not a
checked result.

Notation. `<P>` = `conj_kelly_ulam__connected_dominating_or_diam2`, `<C>` =
`no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate`.

| Short | Step id |
|---|---|
| D-noH1 | `<P>__diam2_impure__<C>__no_h1` |
| D-cyc | `<P>__diam2_impure__<C>__h1_cyclic__no_rigid_connected__r` (round 41) |
| E-noH1 | `<P>__dominating_edge_impure__<C>__no_h1` |
| E-cyc | `<P>__dominating_edge_impure__<C>__h1_cyclic__no_rgd_conn` |

`H1 G τ` is the text of the H1 conjunct of the leaves (τ an involutive automorphism, every
integer vector orthogonal to all walk vectors and summing to zero on every degree class is
τ-antisymmetric). The generator asserts that this text is identical in all four leaves.

## Verdict

**In all three remaining leaves every negated clause is free, exactly as in round 41.** Each
negated conjunct is, character for character, the class of a step with ledger status checked
and no extra hypothesis, so a non-reconstructible graph satisfies it. The two connectivity
conjuncts are free too. What remains in each leaf is one metric condition and the sign of
the H1 condition, and each of those is free once two leaves are taken together:

| Leaf | Minimal plain class `PMin` (compiled: `S_leaf ↔ ClassReconstructible PMin`) |
|---|---|
| D-noH1 | both diameters ≤ 2 (in G and in Gᶜ), and **no** integral-H1 involution |
| D-cyc | both diameters ≤ 2, and **some** integral-H1 involution (round 41's `D2H1` without connectivity) |
| E-noH1 | G has a dominating edge, and **no** integral-H1 involution |
| E-cyc | G has a dominating edge, and **some** integral-H1 involution |

The form the task asked for, `Plain` = `G.Connected ∧ Gᶜ.Connected ∧ metric ∧ (¬)∃ τ, H1 G τ`,
is compiled as well (`statement_iff_plain`); `PMin` drops the two connectivity conjuncts
(`statement_iff_min`).

How the four relate (all compiled, `r42_relate.lean`):

- `diam2_branch_iff`: `S_DnoH1 ∧ S_Dcyc ↔ ClassReconstructible (both diameters ≤ 2)`.
- `domedge_branch_iff`: `S_EnoH1 ∧ S_Ecyc ↔ ClassReconstructible (dominating edge)`.
- `noh1_pair_iff`: `S_DnoH1 ∧ S_EnoH1 ↔ ClassReconstructible (fun n G => ¬ ∃ τ, H1 G τ)`.
- `h1_pair_iff`: `S_Dcyc ∧ S_Ecyc ↔ ClassReconstructible (fun n G => ∃ τ, H1 G τ)`.
- `four_iff_parent`: the four together `↔ S_<P>`.
- `four_iff_conjecture`: the four together `↔ Recon.ReconstructionConjecture`.

In plain English: the open core is the reconstruction conjecture itself, cut along two
predicates (an integral-H1 involution exists or not; both diameters ≤ 2 or a dominating
edge). Neither cut removes anything: the chain of twelve to seventeen negated clauses adds no
restriction to any leaf. Read the other way round, a hypothetical counterexample may be
assumed to satisfy every negated clause (`lbody_of_not_reconstructible`), in whichever leaf
it lies.

## What is NOT free, and why

1. **The metric conjunct of a single leaf** (`∀ u v, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2` in
   the D leaves; `∃ u v, G.Adj u v ∧ ∀ x, x = u ∨ x = v ∨ G.Adj x u ∨ G.Adj x v` in the E
   leaves). Its negation is not a checked class: a graph failing "both diameters ≤ 2" has a
   dominating edge in G or in Gᶜ, which is the open E branch. Kept in `PMin`. It becomes free
   for a D/E pair with the same H1 sign (`branch_merge`, using complement invariance of H1).
2. **The sign of the H1 condition** (`¬ ∃ τ, H1 G τ` in the noH1 leaves, `∃ τ, H1 G τ` in
   the cyc leaves). The other sign is the sibling leaf, which is frozen, not checked. Kept in
   `PMin`. It becomes free for a noH1/cyc pair with the same metric conjunct.
3. Nothing else. No sibling needed a hypothesis that a non-reconstructible graph may lack:
   every checked sibling class is stated without the metric or connectivity conjuncts.

## Files (all exit code 0; outputs and sha256 in `compile.log`)

Command: `cd lean && lake env lean Recon/Scratch/<leaf>/<file>.lean`. Entire proofs compile, not
only statements. No `sorry`. Axioms of every printed theorem: `propext, Classical.choice,
Quot.sound`. Not gate-shaped (docstrings, `#print`, `abbrev`/`def`). Namespace
`Recon.Scratch.R42`, one sub-namespace per leaf (`DnoH1`, `Dcyc`, `EnoH1`, `Ecyc`).

| Scratch file | Archive | Lines | Content |
|---|---|---|---|
| `<D-noH1>/r42_free.lean` | `r42_free_DnoH1.lean.txt` | 131 | `LBody` (verbatim, `lbody_faithful` by `rfl`), `Plain`, `PMin`, `lbody_of_not_reconstructible`, `plain_of_lbody`, `statement_iff_plain`, `statement_iff_min`, `neg_statement_iff` |
| `<E-noH1>/r42_free.lean` | `r42_free_EnoH1.lean.txt` | 131 | the same for E-noH1 |
| `<E-cyc>/r42_free.lean` | `r42_free_Ecyc.lean.txt` | 135 | the same for E-cyc |
| `<D-noH1>/r42_relate.lean` | `r42_relate.lean.txt` | 697 | all four leaves (D-cyc regenerated, agrees with round 41) + `h1_compl`, `h1_compl_iff`, `branch_merge` + the six relation theorems |
| `<D-noH1>/r42_compl_probe.lean` | `r42_compl_probe.lean.txt` | 170 | the complement part alone (imports Mathlib, `Recon.Basic`, the root reduction) |
| `<E-cyc>/r42_cardmap.lean` | `r42_cardmap.lean.txt` | 1664 | round 41's `r41_cardmap.lean` verbatim + the relate file + `class_iff_cardOrbitwise`, `ecyc_iff_cardOrbitwise`, `h1_pair_iff_cardOrbitwise` |

Generator and logs: `parse.py.txt`, `gen42.py.txt`, `tail_compl.lean.txt`, `mk_cardmap.py.txt`,
`mk_compl_probe.py.txt`, `check_status.py.txt`, `compile.log`, `imports_status.log`. The
generator parses each frozen statement into its conjunct tree and matches every negated
conjunct against the class bodies of steps with ledger status checked by string equality;
Lean then re-checks every match (`exact fun h => hnr (L_sibling n hn G h)`).

Key signatures (per leaf namespace):

```lean
theorem lbody_of_not_reconstructible (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (h : Plain n G) (hnr : ¬ Recon.Reconstructible G) : LBody n G
theorem statement_iff_plain : Recon.Statements.S_<leaf> ↔ Recon.ClassReconstructible Plain
theorem statement_iff_min   : Recon.Statements.S_<leaf> ↔ Recon.ClassReconstructible PMin
theorem neg_statement_iff   : ¬ Recon.Statements.S_<leaf> ↔
    ∃ n : ℕ, 3 ≤ n ∧ ∃ G : SimpleGraph (Fin n), PMin n G ∧ ¬ Recon.Reconstructible G
```

New general lemmas (in `r42_relate.lean`, Mathlib-only proofs except `branch_merge`):

```lean
theorem h1_compl (G : SimpleGraph (Fin n)) (τ : Fin n ≃ Fin n) (h : H1 G τ) : H1 Gᶜ τ
theorem h1_compl_iff (G : SimpleGraph (Fin n)) :
    (∃ τ : Fin n ≃ Fin n, H1 Gᶜ τ) ↔ ∃ τ : Fin n ≃ Fin n, H1 G τ
theorem branch_merge (Q : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    (hQ : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Q n G → Q n Gᶜ)
    (hd : Recon.ClassReconstructible (fun n G => (∀ u v : Fin n, G.edist u v ≤ 2 ∧ Gᶜ.edist u v ≤ 2) ∧ Q n G))
    (he : Recon.ClassReconstructible (fun n G => (∃ u v : Fin n, G.Adj u v ∧ ∀ x : Fin n, x = u ∨ x = v ∨ G.Adj x u ∨ G.Adj x v) ∧ Q n G)) :
    Recon.ClassReconstructible Q
```

`h1_compl` is the one piece of new mathematics: the walk vectors of Gᶜ are integer
combinations of those of G (A' = J − I − A and J·v is a multiple of the all-ones vector), and
degree classes of Gᶜ are those of G. `branch_merge` is the case split of the checked root
reduction, reused through its helpers `dominating_compl` and `recon_of_compl`.

## Imports and their ledger status

33 `Recon.Checked` imports across the six files, each verified with `python3 tools/desk.py
status <id>` (`imports_status.log`): 32 steps with status checked, and the reduction
`R_conj_kelly_ulam_r1` with reduction status checked (its step is `reduced`). Used per leaf:

- D-noH1 (12 free clauses): `<P>__pure_degree_class`, `<P>__unique_copy_gluing`, and under
  `<P>__diam2_impure`: `level_half_pure`, `two_card_narrow`, `pointed_pair_asymmetric`,
  `pointed_pair_symmetric`, `unique_switch`, `pointed_triple_window`, `slice_determined`,
  `aligned_switch_kelly4`, `walk_degree_corank_one`, `walk_rigid_apex`.
- E-noH1 (12): the same twelve, the last ten under `<P>__dominating_edge_impure`.
- E-cyc (14): those twelve plus `<P>__dominating_edge_impure__<C>__h1_forest` (the "every
  H1 involution has a cyclic matching graph" conjunct) and `…__h1_cyclic__rigid_conn`.
- Connectivity: `conj_kelly_ulam__disconnected` and `R_conj_kelly_ulam_r1.recon_of_compl`.
- `r42_cardmap.lean` additionally: `found_matching_twist_normal_form`,
  `found_matching_twist_iso_cut` and the D-side `__g`, `__q`, `__p`, `h1_rigid_connected`,
  `h1_forest` (through round 41's file).

The ten D/E sibling pairs have identical class bodies, so either twin discharges the clause;
each leaf uses the twin of its own branch.

## Port of the round-41 blocker to E-cyc (compiled, `r42_cardmap.lean`)

Round 41's `recon_of_cardOrbitwiseOn` and `cardOrbitwiseOn_of_recon` are generic in the class.
Hence, for any class `C` whose members have an integral-H1 involution,
`ClassReconstructible C ↔ CardOrbitwiseOn C` (`class_iff_cardOrbitwise`), and

- `ecyc_iff_cardOrbitwise : S_Ecyc ↔ CardOrbitwiseOn Ecyc.PMin`;
- `h1_pair_iff_cardOrbitwise : S_Dcyc ∧ S_Ecyc ↔ CardOrbitwiseOn (fun n G => ∃ τ, H1 G τ)`.

So the ML wall of rounds 16–27 and 41 (one τ-orbit-preserving card map per card-aligned
matching twist) is the exact blocker of both H1 leaves, with no metric hypothesis at all.

## Unclear points (recorded, not resolved)

1. **"Checked on main".** Status was read from the local ledger with `desk.py status` on
   branch `debe/round-42-free`; no git command was run (per the task). The session's initial
   git status showed no modification under `ledger/` or `lean/Recon/Checked/`.
2. **Overlap.** The D and E plain classes are not disjoint (a graph can have a dominating
   edge and both diameters ≤ 2). Harmless for the equivalences; not examined further.
3. **Emptiness.** Whether any of the four `PMin` classes is empty, or contains only
   reconstructible graphs for a structural reason, was not examined (no enumeration, per the
   task). `τ = id` satisfies H1 exactly when walk vectors and degree indicators have full
   rank, so "some H1 involution" includes those graphs (hand remark, not compiled).
4. **What the equivalences do not say.** They do not make the checked class theorems
   useless: each one is a real restriction on a counterexample. They say that no leaf is
   easier than the reconstruction conjecture on its plain class, and that a contradiction
   among the clauses of a leaf is exactly as hard as that leaf.
5. **`four_iff_conjecture`, direction →,** was already available from the kernel-checked
   reduction chain; the compiled proof here goes through `four_iff_parent` and
   `R_conj_kelly_ulam_r1`. The new content is the per-leaf plain form and the pair forms.
6. **E-cyc was never reduced** into `g/q/p/r` like D-cyc. By this round that reduction would
   change nothing: the D-side `g`, `q`, `p` classes carry no metric conjunct and apply to E
   graphs verbatim, and the remainder would again be equivalent to `S_Ecyc`.

## Next obligation

No smaller lemma is produced by this round. The exact open statements, in plain form:

```lean
Recon.ClassReconstructible (fun n G => ∃ τ : Fin n ≃ Fin n, H1 G τ)     -- = S_Dcyc ∧ S_Ecyc
Recon.ClassReconstructible (fun n G => ¬ ∃ τ : Fin n ≃ Fin n, H1 G τ)   -- = S_DnoH1 ∧ S_EnoH1
```

For the first, the blocker is `CardOrbitwiseOn (fun n G => ∃ τ, H1 G τ)` (round 41, section 4).
For the second there is no formal blocker narrower than the statement; rounds 28–38 on
D-noH1 produced none that survived. Whether to keep four ledger leaves or to state these two
plain classes instead is a decision for the human; the compiled equivalences above are what
such a restatement would rest on, and they are local artifacts until gate-checked.
