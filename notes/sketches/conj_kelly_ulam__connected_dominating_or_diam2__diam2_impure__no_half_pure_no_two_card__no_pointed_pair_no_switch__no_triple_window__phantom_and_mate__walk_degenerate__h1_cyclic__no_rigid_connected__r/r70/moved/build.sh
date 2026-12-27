#!/bin/bash
# Reassemble r70_moved.lean = r69_arena.lean (verbatim) + part_r70_additions.lean.txt and compile.
# Run from the repository root.  Scratch artifact only; nothing here is checked.
set -e
R=$(basename $(ls -d notes/sketches/*__no_rigid_connected__r))
D=notes/sketches/$R/r70/moved
cat lean/Recon/Scratch/$R/r69_arena.lean $D/part_r70_additions.lean.txt > lean/Recon/Scratch/$R/r70_moved.lean
cd lean
lake env lean Recon/Scratch/$R/r70_moved.lean
