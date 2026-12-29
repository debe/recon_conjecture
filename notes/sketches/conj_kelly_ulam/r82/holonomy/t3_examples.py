# T3. Explicit examples behind the T2 histogram for the block-2 group S2 wr S3 on 6 points
# (blocks {0,1},{2,3},{4,5}): graphs with 4 capable holes, their defective card maps.
import itertools, sys
N = 6
blocks = [(0,1),(2,3),(4,5)]
blk = {v: i for i, b in enumerate(blocks) for v in b}
A = [p for p in itertools.permutations(range(N))
     if all(blk[p[b[0]]] == blk[p[b[1]]] for b in blocks)]
pairs = list(itertools.combinations(range(N), 2))
def img(p, E): return frozenset(tuple(sorted((p[u], p[v]))) for (u, v) in E)
def star(y): return frozenset(q for q in pairs if y in q)
seen = 0
for bits in range(1 << len(pairs)):
    E = frozenset(q for i, q in enumerate(pairs) if bits >> i & 1)
    R = {}
    for p in A:
        d = img(p, E) ^ E
        if not d: continue
        for y in range(N):
            if d <= star(y):
                z = p.index(y)
                R.setdefault(z, []).append((p, y, sorted(d)))
                break
    if len(R) == 4 and 0 in R and 1 in R:
        seen += 1
        if seen <= 3:
            print('graph edges:', sorted(E))
            for z in sorted(R):
                for (p, y, d) in R[z][:2]:
                    print('  hole', z, '-> target', y, 'map', p, 'changed pairs', d)
print('graphs with 4 capable holes including both 0 and 1:', seen)
