#!/usr/bin/env python3
"""Rebuild the round-86 RINGCLOSE Scratch files.

  base.lean      = round-85 budget.lean with the hypotheses `0 < e`, `0 < f` (connector lengths)
                   removed from every ring statement, and `twin_slot` reproved for connectors of any length.
  ringclose.lean = base.lean + ringclose_delta.lean.txt (single self-contained file)

Usage: python3 assemble_ringclose.py [OUTDIR]     (default lean/Recon/Scratch/r86_ringclose)
Needs lean/Recon/Scratch/r85_extremal/budget.lean (r85/extremal/assemble_budget.py).
"""
import pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent
root = here.parents[4]
out = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else root / "lean/Recon/Scratch/r86_ringclose"
out.mkdir(parents=True, exist_ok=True)
t = (root / "lean/Recon/Scratch/r85_extremal/budget.lean").read_text()
t = "\n".join(l for l in t.splitlines() if not l.startswith("#print axioms")) + "\n"

def sub(a, b, count=None):
    global t
    k = t.count(a)
    assert k and (count is None or k == count), (a, k)
    t = t.replace(a, b)
    print(f"{k:3d} x {a[:70]!r}")

# 1. twin_slot for connectors of any length
i = t.index("/-- Explicit placement on a winding whose two cut points")
j = t.index("/-- The four edge sets are pairwise distinct")
t = t[:i] + (here / "twin_slot.lean.txt").read_text() + "\n" + t[j:]
sub("(pA true) (pC true) _ hE hF (hLow", "(pA true) (pC true) _ (hLow")
# 2. drop the positivity hypotheses
sub("e f => 0 < e → 0 < f →", "e f =>")
sub("hexh hE hF", "hexh")
sub("hexh (by omega) (by omega)", "hexh")
sub("hexh hpos.1 hpos.2", "hexh")
assert "0 < e → 0 < f" not in t
(out / "base.lean").write_text(t)
d = here / "ringclose_delta.lean.txt"
if d.exists():
    (out / "ringclose.lean").write_text(t + "\n" + d.read_text())
