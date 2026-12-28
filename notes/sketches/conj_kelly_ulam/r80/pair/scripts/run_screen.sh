#!/bin/sh
# usage: run_screen.sh  (from the repository root)
S=notes/sketches/conj_kelly_ulam/r80/pair/scripts
for p in pair id4 bip k3s2 k3c3 k3s3 k4free k4rev k4v4 k4c4 k4s4 pairpt; do
  python3 $S/gauged_general.py $p 6 3
done
python3 $S/gauged_general.py bip 7 7
python3 $S/gauged_general.py k3s3 7 7
python3 $S/gauged_general.py pair 7 7
