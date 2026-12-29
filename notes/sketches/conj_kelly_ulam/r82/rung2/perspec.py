#!/usr/bin/env python3
"""Per ambient graph: number of classes of G = H - S and the best coverage of a tied pair.
usage: perspec.py <r> <prefix> ..."""
import sys, json, glob, collections, subprocess, os
r = sys.argv[1]
for pre in sys.argv[2:]:
    files = sorted(glob.glob(f"out/{pre}_{r}_c*.jsonl"))
    recs = {}
    for fn in files:
        for line in open(fn):
            x = json.loads(line); recs.setdefault(x['gkey'], x)
    groups = collections.defaultdict(list)
    for x in recs.values():
        groups[x['pkey']].append(x)
    best = (0, None)
    for g in groups.values():
        index = collections.defaultdict(set)
        for j, K in enumerate(g):
            for c in K['cards']:
                index[tuple(c)].add(j)
        for i, G in enumerate(g):
            cnt = collections.Counter()
            for c in G['cards']:
                for j in index[tuple(c)]:
                    if j != i: cnt[j] += 1
            for j, c in cnt.items():
                if c > best[0]: best = (c, (G['S'], g[j]['S']))
    n = len(next(iter(recs.values()))['cards'])
    tied = sum(1 for g in groups.values() if len(g) > 1)
    print(f"{pre} r={r}: n={n} classes={len(recs)} profile groups={len(groups)} (with >=2 classes: {tied}) best coverage={best[0]} of {n} {best[1] if best[1] else ''}")
