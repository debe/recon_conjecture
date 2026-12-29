#!/bin/bash
# R83: reproducible batch of the SAT probes (s1_sat_forest.py).  Every run capped at 60 s,
# 16 at a time through `borg schedule run`.  usage: ./run_s1.sh PYTHON  > s1_results.log
PY=$1
cat <<'LIST' | xargs -P 16 -I{} sh -c "r=\$(borg schedule run --label r83-s1 --cpu 1 -- timeout 60 $PY s1_sat_forest.py {} 2>/dev/null | grep -E 'SAT' | head -1 | sed 's/nobij False nonorm False cube .. //; s/vars [0-9]* clauses [0-9]* //'); if [ -z \"\$r\" ]; then echo 'TIMEOUT60 args: {}'; else echo \"\$r\"; fi"
1,0
2
2,0
2,1
2,1,0
3
3,0
3,1
3,1,0
3,2
3,2,0
3,2,1
2,2
2,2,2
2,2,2,2
3,3
4
1,0 --tournament
2,0 --tournament
3,0 --tournament
4,0 --tournament
3 --nobij
3,0 --tournament --deg
3,0 --tournament --pin
3,0 --tournament --xdeg
3 --graphs 2
3 --graphs 3
3,1 --graphs 2
2,2 --holes 1
2,3 --holes 1
3,2 --holes 1
2,1 --defects 0
2,1 --defects 1
3,1 --defects 0
3,1 --defects 1
3,2 --defects 0
3,2 --defects 1
2,2 --defects 0
2,2,1 --defects 0
2 --mindef 2
2 --mindef 3
3 --mindef 4
3 --mindef 5
2,2 --mindef 4
2,2 --mindef 5
3,1 --mindef 6
4 --mindef 8
4 --mindef 9
4 --defset 0,1,2,3
4 --defset 0,1,2,3,4,5,6,7
2,2 --ea
2,2,2 --ea
2,2,2,2 --ea
2,2,2,2,2 --ea
3,2 --ea
3,3 --ea
3,3,1 --ea
3,3,2,2 --ea
3,3,3,2 --ea
3,3,3,3 --ea
4,3 --ea
4,4 --ea
LIST
