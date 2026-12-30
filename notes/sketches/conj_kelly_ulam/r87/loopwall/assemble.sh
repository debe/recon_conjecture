#!/bin/sh
# Wall.lean = Tie.lean + wall_delta.lean.txt (Scratch modules cannot import each other).
R=/home/db/repositories/recon_conjecture
cat $R/lean/Recon/Scratch/r87_loopwall/Tie.lean $R/notes/sketches/conj_kelly_ulam/r87/loopwall/wall_delta.lean.txt > $R/lean/Recon/Scratch/r87_loopwall/Wall.lean
# Flow.lean = r85 Split.lean + flow_delta.lean.txt
cat $R/lean/Recon/Scratch/r85_blindloop/Split.lean $R/notes/sketches/conj_kelly_ulam/r87/loopwall/flow_delta.lean.txt > $R/lean/Recon/Scratch/r87_loopwall/Flow.lean
