# Round 32: whole-family collision count toward B1

User authorized one 90-minute attempt: direct Sol build (up to 15 minutes),
one Astra/max forcing sitting (up to 55), independent Sol review (up to 20).
Research window: 2026-12-15 16:23--17:53 UTC. Stop early at a useful substantive
handoff, a concrete flaw, two failed formal attempts, or the ceiling. No second sitting.
Main: `959c462`; branch `debe/round-32-collision`. Holder `debe/r32-collision`.
Borg unavailable; remote lease acquired at 16:24 for 120 minutes. Parent alone
handles heartbeats, desk/gate state, git, and shipping. Pre-existing manual edits
and .omp/ are untouched. Readiness passes; no protection settings changed.

## Fixed target

Frozen step `conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1`. Read its ACTUAL Lean statement; the residual predicate C is
on G, not H. No changing its hypotheses. The local B1 formulation, from
`Recon.R30LatinDescent.ExtensionAtMinNonIso`, is:

```lean
∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n), C n G → ¬ Nonempty (G ≃g H) →
  ∀ (σ : Equiv.Perm (Fin n)) (e : ∀ t, Recon.card G t ≃g Recon.card H (σ t)) (x y : Fin n),
    x ≠ y → GlobalMinAll e x y → Extends e x y
```

GlobalMinAll minimizes relative support over ALL alignments, ALL actual families,
and ALL distinct hole pairs. GlobalMin fixes the alignment but still quantifies
all actual families/pairs. Dfin is the source disagreement of p_x,p_y, where
p_z := extE (e z). The desired conclusion is

```lean
∀ z, z ∈ Dfin e x y → ∃ f : Recon.card G z ≃g Recon.card H (σ z),
  ∀ a, a ∉ Dfin e x y → extE f a = extE (e x) a
```

The locally compiled B1 equivalence is a restatement of the class statement,
not a reduction. Its existing consumer is globalMin_extends_iso via coherent_min_iso
and the local Latin lemma. No round-30 or round-31 Scratch theorem is checked,
even though archives are merged. Do not silently use them as checked dependencies.

## Inputs

- notes/rounds/30.md (corrected final handoffs), 31.md.
- notes/literature/r31_b1/README.md and triage.md (stop the two direct source transfers).
- notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_latin/latin.lean.txt, especially latin_two_degree,
  latin_deg_le and latin_two_degree_sigma_iso, lines 44--174 and 228--350.
- notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_latin/latin_descent.lean.txt (Dfin, MinPair, Coherent,
  GlobalMin, Extends, GlobalMinAll, ExtensionAtMinNonIso, exact consumers).
- notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_fullcard_build/source.lean.txt (support>=3 local lemma).
- notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__no_half_pure_no_two_card__no_pointed_pair_no_switch__no_triple_window__phantom_and_mate__walk_degenerate__no_h1/r30_astra1_review/review.md: the old polynomial projection
  lost actual maps and did not exclude cancellation. Do not repeat that mistake.

Checked on main: the pointed-pair-symmetric module and its generic extE, extE_a,
extE_adj, deg_extE, deg_T0, isoOn helpers. Its class theorem is NOT being assumed
applicable to this leaf. Mathlib/Lean pin v4.36.0.

## Selected mechanism and first build obligation

For the actual family define integer edge indicators b_G(a,b) and
M(a,b) := sum_z [p_z(a)=b]. Keep the maps and hole labels; M is not an arbitrary
matrix. Joint images from the SAME map must remain available, not replaced by
one-point marginals or independently chosen matrix entries.

For y != a, the first candidate exact count to check and build is

 sum_t M(t,σ y) b_G(t,a) - sum_b M(a,b) b_H(σ y,b)
 = b_G(y,a) - b_H(σ y,p_y(a))
   + b_G(p_a^-1(σ y),a) - b_H(σ y,σ a).

This is the actual-map double count: f_z=b_G(p_z^-1(σ y),a),
g_z=b_H(σ y,p_z(a)); f_z=g_z for z outside {y,a}. It is not a forcing result.
Define the explicit non-Latin correction

 E(y,a) := sum_t (M(t,σ y)-1) b_G(t,a)
          - sum_b (M(a,b)-1) b_H(σ y,b).

For n>=3 the left side of the first formula becomes deg_G(a)-deg_G(y)+E(y,a).
Retain its boundary-adjacency form, not merely a simplification to degree data.
The degree defect for each a!=z is the checked identity
 b_G(z,a)-b_H(σ z,p_z(a)) = deg_G(a)-deg_H(p_z(a)).
All displayed formulas are build obligations/candidate derivations, not accepted
facts in this brief. Correct an orientation or sign error explicitly if found.

The Astra task is to extract an UNAVOIDABLE compatibility consequence from these
exact corrections plus actual full-card constraints and global minimality, toward
the fixed B1 target. A bare transport/conservation identity is scaffolding only.
No assumed Latin/balancing weights, degree range, rigidity, marker preservation,
labelled-subset hypomorphy, favourable permutation cycle, or legal map change.
Rigid pairwise-distinct decks can have unique maps: any proposed change must really
exist. The source holes need not lie in Dfin. Do not grow a support-size ladder.

## Evidence and bounds

No graph enumeration, random sampling, no-witness tables, or new literature sweep.
At most one explicit hand control may test a new lemma, never reconstruction itself.
Keep hypotheses fixed; a mathematical failure is an acceptable outcome. A complete
useful proof or concrete flaw triggers review, not more paper claims. Distinguish
statement elaboration, full local proof, gate submission, checked status. Literature
facts are cited or UNVERIFIED. Identify any actual use of the no_h1 residual
hypotheses; otherwise call the approach general, not a class-specific simplification.

Each worker writes only its supplied disjoint Scratch and notes paths, archives
its exact final source, and records compile commands, output, hashes and axioms.
No spawning, detaching, borg, git writes, desk mutation, gate call, proposing or
approving. Read-only lease checks permitted; stop on lease loss. Parent owns shipping.

## Resume after quota interruption: 2026-12-18

The original Astra process exited 1 with `stopped_usage_limit` after roughly
90 seconds on December 15. It left only the copied builder baseline and the
statement-only `AnchorAtMin`; no new proof or completed mathematical attempt.
No work continued during the gap. The user explicitly requested continuation.

On December 18 the parent refreshed main (unchanged at `959c462`), read the now
available borg inbox, announced the resumed scope, and reacquired
`debe/r32-collision` at 16:31 UTC for 90 minutes. No competing holder existed.
Readiness passes. No old worker or Lean child remained running. The saved source
was reproduced unchanged (exit 0; SHA-256
`c384ea01158169569a6eaa5d63c49aaf23bed6293523e50cb800e1a304261730`).

Continue the same unfinished sitting, not a second line or a fresh 90-minute
allocation: remaining Astra work allowance 48 minutes, process cap 53, then
up to 20 minutes independent Sol review. Resumed research ceiling 17:46 UTC
on December 18. Earlier wall-clock deadlines are historical, not a claim of
unattended work. Outputs for continuation are distinct `r32_astra_resume*`
Scratch files and the `r32_astra_resume/` archive; quota-stop files stay intact.

## Second quota stop and final unused allowance: December 18 evening

The resumed Astra process ran from 16:32:37 to about 16:46:12 UTC, then exited
1 with `stopped_usage_limit`, without a handoff. No work continued until the
user's next explicit continuation request (21:18 UTC). No old process remained.
Main is still `959c462`; readiness passes and borg coordination is available.

Parent preserved the latest unarchived source as
`r32_parent/second-stop.lean.txt` (hash
`2e8d2227cbd2e2b09be3ff2fb879f723ab4292c761bb80bebb54ac0779a2da62`)
and compiled it unchanged. It fails at `rowOfPerm` with an unresolved
`DecidableEq` metavariable; see `second-stop-compile.log`. It contains a draft
actual-map cut/reachability interface and conditional realignment helpers, but
no proof of the required anchor, reachability, or completion statement.

The user emphasized continuing the hard-core target. Same unfinished sitting,
not a new line: final process cap 36 minutes for Astra (31 minutes work), then
at most 18 minutes independent Sol review. Research ceiling 22:16 UTC. Earlier
wall-clock windows are historical; the active allowance is not reset. No
automatic additional deep retry. Fresh outputs use `r32_astra_continue*`.
