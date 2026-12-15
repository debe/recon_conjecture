# Round 31: bounded B1 source-and-formal-bridge pass

Status: ideas/audit phase only; no deep sitting, gate operation, or checked result.
Start: 2026-12-15 12:51 UTC. Research ceiling: 13:51 UTC (60 minutes, not a spending cap).
Parent holder: `debe/r31-b1-bridges`; parent alone owns lease heartbeats and shipping.
Branch: `debe/round-31-b1-bridges`, from round-30 HEAD `d9fe6d1`.
Main: `75a371a`. Round-30 archival PR #75 is green but unmerged at start.
Borg unavailable; no collective announcement was possible. Remote lease acquired.
Pre-existing edits to CLAUDE.md and docs/lean-first.md, and untracked .omp/, are untouched.

## Exact target and intended consumer

Frozen leaf: `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`. Read its actual statement, not only its title.
The local B1 formulation is `Recon.R30LatinDescent.ExtensionAtMinNonIso C`:

```lean
∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), C n G → ¬ Nonempty (G ≃g H) →
  ∀ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
    x ≠ y → GlobalMinAll e x y → Extends e x y
```

`Dfin e x y` is the set of source vertices where the filled maps `extE (e x)` and
`extE (e y)` disagree. `GlobalMinAll` minimizes pairwise relative support over all
alignments, all actual families, and all distinct hole pairs. `GlobalMin` minimizes
only within the given alignment. Keep these quantifiers distinct.

```lean
Extends e x y := ∀ z, z ∈ Dfin e x y →
  ∃ f : Recon.card G z ≃g Recon.card H (σ z),
    ∀ a, a ∉ Dfin e x y → extE f a = extE (e x) a
```

The local theorem `extensionAtMinNonIso_iff` makes B1 equivalent to the class statement,
not a smaller reduction. `coherent_min_iso` uses the local Latin closing lemma to remove
an earlier induction hypothesis. These are development artifacts, NOT checked dependencies.

Read these exact inputs (archive paths are tracked; working Scratch counterparts exist):
- `notes/rounds/30.md` (including corrections at the end).
- `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_latin/latin_descent.lean.txt` (definitions around 452, 494, 515,
  898, 905, 1199, 1224, 1292; consumer at 1297).
- `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_fullcard_build/source.lean.txt` (`targetRel_support_ge_three`,
  `targetRel`, source-vs-target conventions, transposition exclusion).
- `notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_descent_review/review.md` and `r30_latin_review/review.md`.
  The Latin review's claim that support two remains open is corrected in round 30.
- `notes/literature/r30_fullcard/source.md`.
- `notes/literature/options_logic_topology.md`, section E1.

## Available formal base

Checked on origin/main: the pointed-pair-symmetric module and its `extE`, `extE_a`,
`extE_adj`, `deg_extE`, `deg_T0` API; the ordinary Kelly edge/degree results.
Read the actual declarations before using them. Mathlib/Lean pin: v4.36.0.
All round-30 Scratch declarations, even those placed in a `Recon.Checked` namespace,
are LOCAL ONLY. The pending PR archives text, not gate submissions. Copy required
local definitions/proofs into your own disjoint Scratch file when practical, or label
any development-only Scratch import explicitly. Do not treat namespace spelling as status.

## Stopping and acceptance

This is source audit plus a first formal probe, not an attempt to close B1 in 30 minutes.
Deliver one exact, fully quantified first Lean obligation with intended downstream use,
citations/page numbers and a reproduced compile log. State separately: definition/statement
elaboration, complete local theorem, gate submission, checked result. A typed Prop is not a proof.
If no useful bridge survives, report the exact missing premise and do not manufacture a target.
No bare restatement of B1, extra marker-preservation assumption, infinite support ladder, or
unjustified move of a unique card map counts as a new mechanism.

Explain whether a surviving proposal uses a residual-class hypothesis or is a general
reconstruction attack. Identify what uses finite simple UNDIRECTED graphs; do not make
claims that silently extend to known-failure settings. No graph enumeration or random
sampling; at most one explicit hand control if needed. No new worker, borg, git writes,
desk mutation, gate call, commit, push or shipping. Read-only lease checks are permitted;
stop on lease loss. Parent manages heartbeats. Preserve all other agents' files.

Sources must be read, or labelled UNVERIFIED. Downloaded PDFs/OCR belong in ignored local
run storage, not git. Reports and source archives belong in notes; Lean probes in Scratch.
