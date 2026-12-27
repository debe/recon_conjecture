#!/usr/bin/env bash
# Round 73, line NOH1: reassemble the Scratch draft, compile it, print the axiom report.
# Run from the repository root.  Nothing here is a gate check.
set -euo pipefail
NL=$(ls -d lean/Recon/Scratch/*__diam2_impure__*__walk_degenerate__no_h1)
NN=$(ls -d notes/sketches/*__diam2_impure__*__walk_degenerate__no_h1)
RL=$(ls -d lean/Recon/Scratch/*__diam2_impure__*__no_rigid_connected__r)
D=$NN/r73_noh1
TMP=${TMPDIR:-/tmp}/r73noh1_build
mkdir -p "$TMP/ax"
# 1. draft = header (imports) + r72_kocay.lean without its three import lines + the round 73 part
( cat "$D/header.lean.txt"; tail -n +4 "$RL/r72_kocay.lean"; cat "$D/part_r73_additions.lean.txt" ) \
  > "$NL/r73_noh1.lean"
# 2. compile (expected: exit 0, 0 errors, 24 warnings, all inherited, all above line 5468)
( cd lean && lake env lean "Recon/Scratch/$(basename "$NL")/r73_noh1.lean" ) > "$TMP/compile.log" 2>&1 \
  && echo "compile exit 0" || echo "compile FAILED"
grep -c warning "$TMP/compile.log" || true
# 3. axiom report for the 33 new declarations (temporary copy outside the repository)
( cat "$NL/r73_noh1.lean"; echo
  for nm in $(cat "$D/names.txt"); do echo "#print axioms Recon.Scratch.R73N.$nm"; done
) > "$TMP/ax/r73_noh1_axioms.lean"
( cd lean && lake env lean --root="$TMP/ax" "$TMP/ax/r73_noh1_axioms.lean" ) > "$TMP/axioms.log" 2>&1 || true
grep "depends on axioms" "$TMP/axioms.log" | grep -v "propext, Classical.choice, Quot.sound\]" || true
grep -c sorryAx "$TMP/axioms.log" || true
