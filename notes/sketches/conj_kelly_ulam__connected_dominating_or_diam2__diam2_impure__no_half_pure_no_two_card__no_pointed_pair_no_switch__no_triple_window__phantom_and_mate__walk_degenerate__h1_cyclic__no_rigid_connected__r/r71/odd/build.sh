#!/bin/bash
# Reassemble r71_odd.lean = r70_moved.lean + the round 71 additions, compile, and re-run the
# axiom report.  Run from anywhere; writes only to Scratch and to this directory.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
REPO=$(cd "$HERE/../../../../.." && pwd)
R=$(basename "$(cd "$HERE/../.." && pwd)")
SD=$REPO/lean/Recon/Scratch/$R
cat "$SD/r70_moved.lean" "$HERE/part_r71_additions.lean.txt" > "$SD/r71_odd.lean"
cd "$REPO/lean"
lake env lean "Recon/Scratch/$R/r71_odd.lean" > "$HERE/compile.raw.log" 2>&1 || true
echo "errors: $(grep -c 'error' "$HERE/compile.raw.log" || true)"
cat "$SD/r71_odd.lean" "$HERE/axioms_tail.txt" > "$SD/r71_odd_axioms.lean"
lake env lean "Recon/Scratch/$R/r71_odd_axioms.lean" 2>&1 | grep -A3 "depends on axioms\|does not depend" > "$HERE/axioms.raw.log" || true
rm -f "$SD/r71_odd_axioms.lean"
grep -o "depends on axioms: \[[^]]*\]\|does not depend on any axioms" "$HERE/axioms.raw.log" | sort | uniq -c
