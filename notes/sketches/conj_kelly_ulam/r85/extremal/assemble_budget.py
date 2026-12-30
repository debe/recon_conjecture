#!/usr/bin/env python3
"""Rebuild the three round-85 EXTREMAL Scratch files from the archived parts.

  lean/Recon/Scratch/r85_extremal/glue.lean    = glue.lean (standalone: Mathlib + Recon.Basic)
  lean/Recon/Scratch/r85_extremal/bridge.lean  = glue.lean + bridge_part (standalone)
  lean/Recon/Scratch/r85_extremal/budget.lean  = round-84 b2_consumer.lean (axiom reports dropped)
                                                 + glue body + bridge_part + budget_delta + final_delta

Usage: python3 assemble_budget.py      (no arguments)
Compile: cd lean && lake env lean Recon/Scratch/r85_extremal/<file>.lean
"""
import pathlib
root = pathlib.Path(__file__).resolve().parents[5]
here = pathlib.Path(__file__).resolve().parent
out = root / "lean/Recon/Scratch/r85_extremal"
out.mkdir(parents=True, exist_ok=True)

def strip(text, imports=False):
    return "\n".join(l for l in text.splitlines()
                     if not l.startswith("#print axioms") and not (imports and l.startswith("import ")))

glue = (here / "glue.lean").read_text()
bridge = (here / "bridge_part.lean.txt").read_text()
(out / "glue.lean").write_text(glue)
(out / "bridge.lean").write_text(strip(glue) + "\n" + bridge +
                                 "\n#print axioms Recon.Scratch.R85Bridge.glue_walk_raw\n")
base = strip((root / "lean/Recon/Scratch/r84_twin/b2_consumer.lean").read_text())
parts = [base, strip(glue, imports=True), bridge,
         (here / "budget_delta.lean.txt").read_text(), (here / "final_delta.lean.txt").read_text()]
(out / "budget.lean").write_text("\n".join(parts) + "\n")
for f in ("glue.lean", "bridge.lean", "budget.lean"):
    print("wrote", out / f, len((out / f).read_text().splitlines()), "lines")
