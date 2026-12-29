#!/bin/bash
# R83 S4: forest 8+8 (all maps preserve both 8-point orbits), cube split on the top portrait bit
# (tree 0) of the holes 1..7; every cube capped at 60 s, 16 at a time through borg schedule run.
PY=$1
for i in $(seq 0 127); do printf "%07d\n" "$(echo "obase=2;$i" | bc)"; done | \
  xargs -P 16 -I{} sh -c "borg schedule run --label r83-c33-{} --cpu 1 -- timeout 60 $PY s1_sat_forest.py 3,3 --cube {} 2>/dev/null | grep -E 'SAT|UNSAT' | head -1 | sed 's/vars.*->/->/' ; true" > s4_cubes33.log 2>&1
echo "cubes answered: $(grep -c -E 'SAT' s4_cubes33.log) of 128; SAT: $(grep -c -E -- '-> SAT' s4_cubes33.log); UNSAT: $(grep -c -E -- '-> UNSAT' s4_cubes33.log)" >> s4_cubes33.log
