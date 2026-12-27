#!/usr/bin/env bash
# Round 72, line KOCAY: reassemble the Scratch draft, compile it, print the axiom report.
# Run from the repository root.  Nothing here is a gate check.
set -euo pipefail
RL=$(ls -d lean/Recon/Scratch/*__no_rigid_connected__r)
RN=$(ls -d notes/sketches/*__no_rigid_connected__r)
D=$RN/r72/kocay
TMP=${TMPDIR:-/tmp}/r72kocay_build
mkdir -p "$TMP"
# 1. draft = r71_odd.lean (verbatim) + the round 72 part
cat "$RL/r71_odd.lean" "$D/part_r72_additions.lean.txt" > "$RL/r72_kocay.lean"
# 2. compile (expected: exit 0, 0 errors, 24 warnings, all inherited from r71_odd.lean)
( cd lean && lake env lean "Recon/Scratch/$(basename "$RL")/r72_kocay.lean" ) > "$TMP/compile.log" 2>&1 \
  && echo "compile exit 0" || echo "compile FAILED"
grep -c warning "$TMP/compile.log" || true
# 3. axiom report for the 47 new declarations (temporary copy outside the repository)
( cat "$RL/r72_kocay.lean"; echo
  for nm in $(cat "$D/names.txt"); do echo "#print axioms Recon.Scratch.R72K.$nm"; done
) > "$TMP/r72_kocay_axioms.lean"
( cd lean && lake env lean --root="$TMP" "$TMP/r72_kocay_axioms.lean" ) > "$TMP/axioms.log" 2>&1 || true
grep "depends on axioms" "$TMP/axioms.log" | grep -v "propext, Classical.choice, Quot.sound\]" || true
grep -c sorryAx "$TMP/axioms.log" || true
