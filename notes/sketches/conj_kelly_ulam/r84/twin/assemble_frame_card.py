"""Rebuild lean/Recon/Scratch/r84_twin/frame_card.lean (Scratch is gitignored).

frame_card.lean = MARKING's r84/marking/Frame.lean.txt (verbatim, its axiom reports dropped)
                + frame_card_delta.lean.txt.
Run from the repository root:  python3 notes/sketches/conj_kelly_ulam/r84/twin/assemble_frame_card.py
"""
base = open("notes/sketches/conj_kelly_ulam/r84/marking/Frame.lean.txt").read()
delta = open("notes/sketches/conj_kelly_ulam/r84/twin/frame_card_delta.lean.txt").read()
base = "\n".join(l for l in base.split("\n") if not l.startswith("#print axioms")).rstrip() + "\n\n"
open("lean/Recon/Scratch/r84_twin/frame_card.lean", "w").write(base + delta)
print("written", len((base + delta).split("\n")), "lines")
