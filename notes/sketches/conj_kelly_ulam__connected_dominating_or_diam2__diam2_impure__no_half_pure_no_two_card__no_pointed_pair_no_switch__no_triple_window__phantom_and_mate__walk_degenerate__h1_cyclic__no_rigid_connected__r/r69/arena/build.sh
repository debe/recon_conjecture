#!/bin/bash
# assemble r69_arena.lean = Base + part3 (+ optional extra parts) and compile
S=/tmp/claude-1000/s/425738153279/scratchpad/r69arena
cd /home/db/repositories/recon_conjecture/lean
R=$(ls -d Recon/Scratch/*__no_rigid_connected__r)
cat $S/Base.lean $S/part3.lean $S/part4.lean 2>/dev/null > $R/r69_arena.lean
lake env lean $R/r69_arena.lean 2>&1 | sed 's#Recon/Scratch/[^ ]*r69_arena.lean#r69_arena.lean#' > $S/compile.out
grep -c "error" $S/compile.out
grep -A25 "error" $S/compile.out | head -${1:-120}
