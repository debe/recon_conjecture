"""Rebuild lean/Recon/Scratch/r84_twin/b2_consumer.lean (Scratch is gitignored).

b2_consumer.lean = round-27 draft (deep/b2_ring_r27d1/source.lean, axiom reports dropped)
                 + body of la.lean + b2_consumer_delta.lean.txt.
Run from the repository root:  python3 notes/sketches/conj_kelly_ulam/r84/twin/assemble_b2_consumer.py
"""
import glob
here = "notes/sketches/conj_kelly_ulam/r84/twin/"
src = open(glob.glob("notes/sketches/conj_kelly_ulam__connected_dominating_or_diam2__diam2_impure__*"
                     "__phantom_and_mate__walk_degenerate/deep/b2_ring_r27d1/source.lean")[0]).read()
la = open(here + "la.lean").read()
delta = open(here + "b2_consumer_delta.lean.txt").read()
base = "\n".join(l for l in src.split("\n") if not l.startswith("#print axioms"))
la_body = la[la.index("namespace Recon.Scratch.R84Twin"):la.index("#print axioms")]
hdr = """/-! Round 84, line TWIN.  This file = (1) the round-27 draft `b2_ring_r27d1/source.lean`
(sha256 c197b2d2..., verbatim except that its axiom reports are dropped), (2) the body of
`r84_twin/la.lean`, (3) new: `B2Ring.b2_closes_ring`.  Compiler artifact only. -/
"""
lines = base.split("\n")
k = max(j for j, l in enumerate(lines) if l.startswith("import "))
out = "\n".join(lines[:k + 1]) + "\n\n" + hdr + "\n".join(lines[k + 1:]) + "\n\n" + la_body + "\n\n" + delta
open("lean/Recon/Scratch/r84_twin/b2_consumer.lean", "w").write(out)
print("written", len(out.split("\n")), "lines")
