#!/bin/bash
# R83 S2: which 4-sets of holes (containing 0) can be simultaneously defective on 8 leaves
PY=$1
for a in 1 2 3 4 5 6 7; do for b in 1 2 3 4 5 6 7; do for c in 1 2 3 4 5 6 7; do
  if [ $a -lt $b ] && [ $b -lt $c ]; then
    r=$($PY s1_sat_forest.py 3 --defset 0,$a,$b,$c | head -1 | grep -o "SAT\|UNSAT" | head -1)
    echo "0,$a,$b,$c $r"
  fi
done; done; done
