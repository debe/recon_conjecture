#!/usr/bin/env python3
"""Coverage c(G, K) = number of vertices t of G such that some card K - s is isomorphic to G - t
with profile(K, s) = profile(G, t), over all ordered pairs of non-isomorphic G, K with equal
profile multisets, from amb.py records.  Rung 2 = coverage n.  Pairs with coverage 0 are not
listed.  usage: merge.py <out files...>"""
import sys, json, collections
TOP = 6
recs = {}
for fn in sys.argv[1:]:
    for line in open(fn):
        r = json.loads(line)
        recs.setdefault(r['gkey'], r)
groups = collections.defaultdict(list)
for r in recs.values():
    groups[(len(r['cards']), r['pkey'])].append(r)
print(f"classes {len(recs)}; profile groups {len(groups)}; groups with >= 2 classes {sum(1 for g in groups.values() if len(g) > 1)}")
best = []
hist = collections.Counter()
for (n, pk), g in groups.items():
    if len(g) < 2:
        continue
    index = collections.defaultdict(set)
    for j, K in enumerate(g):
        for c in K['cards']:
            index[tuple(c)].add(j)
    for i, G in enumerate(g):
        cnt = collections.Counter()
        for c in G['cards']:
            for j in index[tuple(c)]:
                if j != i:
                    cnt[j] += 1
        for j, c in cnt.items():
            hist[(n, c)] += 1
            if c >= 2:
                K = g[j]
                best.append((c / n, c, n, G['spec'], G['S'], K['spec'], K['S'], G['deg'][0], G['deg'][-1]))
best.sort(reverse=True)
byn = collections.defaultdict(list)
for (n, c), k in hist.items():
    byn[n].append((c, k))
for n in sorted(byn):
    print(f"n={n}: ordered tied pairs by coverage (coverage: count):", sorted(byn[n], reverse=True)[:8])
cross = [b for b in best if b[3] != b[5]]
print("  best pair with two DIFFERENT ambient graphs (coverage >= 2):", ("coverage %d of %d  G=%s-%s  K=%s-%s" % (cross[0][1], cross[0][2], cross[0][3], cross[0][4], cross[0][5], cross[0][6])) if cross else "none")
for b in best[:TOP]:
    print("  coverage %d of %d  G=%s-%s  K=%s-%s  degrees %d..%d%s" % (b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8],
          "   <== RUNG 2 CANDIDATE" if b[1] == b[2] else ""))
if not best:
    print("  no tied pair of non-isomorphic classes with coverage >= 2")
