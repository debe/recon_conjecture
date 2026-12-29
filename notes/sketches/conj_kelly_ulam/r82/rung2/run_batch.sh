#!/bin/bash
# usage: run_batch.sh <r> <chunks> <spec> [<spec> ...]   one borg-scheduled run per (spec, chunk), in parallel
cd "$(dirname "$0")"
r=$1; m=$2; shift; shift
logs=""
for s in "$@"; do
  tag=$(echo "$s" | tr ':,~' '__c')
  for i in $(seq 0 $((m-1))); do
    borg schedule run --label "r82rung2-$tag-$r-$i" -- timeout 110 python3 amb.py "$s" "$r" "out/${tag}_${r}_c$i.jsonl" chunk $i $m > "logs/amb_${tag}_${r}_c$i.log" 2>&1 &
    logs="$logs logs/amb_${tag}_${r}_c$i.log"
  done
done
wait
grep -L "classes written" $logs | sed 's/^/NOT FINISHED: /'
grep -h "classes written" $logs | awk '{s+=$(NF-2)} END {print NR " runs finished, classes written in total: " s}'
