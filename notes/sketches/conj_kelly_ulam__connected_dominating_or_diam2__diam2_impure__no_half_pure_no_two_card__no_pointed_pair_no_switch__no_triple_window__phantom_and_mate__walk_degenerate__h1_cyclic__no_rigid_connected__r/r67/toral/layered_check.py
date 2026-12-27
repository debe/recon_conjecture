#!/usr/bin/env python3
"""Literal check of the hypotheses of the compiled `layered_entry` on the toral block T_{2k}
(matrix level, exact integers), and the 4-cycle span of the two sporadic McKee-Smyth supports.

T_{2k}: as in toral_whub.py.  Hub h = v_0, d = cyclic distance of the layer from layer 0,
d(w_0) = 2; A = all vertices of layers t with 1 <= min(t, k-t) and 2*min(t, k-t) < k
(for even k the antipodal layer k/2 is exceptional); p1/p2(b) = the twins of the previous layer.
Weights g: random positive integers separating every twin pair.

Supports of the sporadic blocks (UNVERIFIED against the paper's figures; derived: a signed
4-regular bipartite graph on 7+7 with A^2 = 4I is a weighing matrix W(7,4), whose support is the
2-(7,4,2) biplane; S_16 is a signed 4-cube): only the F_2-rank of the 4-cycles is computed.
"""
import itertools, random
from toral_whub import t2k, mul, cw, rank2

def check(k):
    n, B = t2k(k)
    layer = lambda x: x // 2
    h = 0
    def d(x):
        if x == 0: return 0
        if x == 1: return 2
        L = layer(x); return min(L, k - L)
    A = [x for x in range(n) if layer(x) != 0 and 2 * d(x) < k]
    def preds(b):
        L = layer(b); t = min(L, k - L)
        prev = (L - 1) % k if L == t else (L + 1) % k
        return 2 * prev, 2 * prev + 1
    g = [random.randint(1, 9) for _ in range(n)]
    for i in range(k):
        while g[2 * i] == g[2 * i + 1]:
            g[2 * i + 1] = random.randint(1, 9)
    B2 = mul(B, B)
    ok = d(h) == 0
    ok &= all(d(y) <= d(x) + 1 for x in range(n) for y in range(n) if B[x][y])           # hlip
    ok &= all(B2[a][b] == 0 for a in range(n) for b in range(n) if d(b) == d(a) + 2)     # hsq
    ok &= all(d(b) >= 1 for b in A)                                                      # hA0
    ok &= all(B[h][b] != 0 for b in A if d(b) == 1)                                      # hbase
    for b in A:
        if d(b) >= 2:
            p1, p2 = preds(b)
            ok &= p1 in A and p1 != p2 and d(p1) + 1 == d(b) and B[p1][b] != 0 and g[p1] != g[p2]
            ok &= all(c in (p1, p2) for c in range(n) if B[c][b] and d(c) + 1 == d(b))
    concl = True
    cache = {}
    for b in A:
        m = d(b) - 1
        if m not in cache:
            cache[m] = cw(B, [g] * m)
        concl &= cache[m][h][b] != 0
    exc = [x for x in range(n) if x not in A]
    return ok, concl, len(A), exc

def four_span(n, edges):
    adj = {a: set() for a in range(n)}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    E = sorted({(min(a, b), max(a, b)) for a, b in edges}); eid = {e: i for i, e in enumerate(E)}
    ev = lambda a, b: 1 << eid[(min(a, b), max(a, b))]
    four = []
    for a in range(n):
        for b, c in itertools.combinations(sorted(adj[a]), 2):
            for dd in adj[b] & adj[c]:
                if dd != a:
                    four.append(ev(a, b) ^ ev(b, dd) ^ ev(dd, c) ^ ev(c, a))
    return len(E) - n + 1, rank2(four)

random.seed(67)
for k in range(5, 12):
    ok, concl, nA, exc = check(k)
    print(f"T_{2*k}: layered_entry hypotheses hold={ok} conclusion (nonzero on A)={concl} |A|={nA} exceptional={exc}")
# biplane 2-(7,4,2): complements of the Fano lines {i, i+1, i+3} mod 7
lines = [{(i) % 7, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
blocks = [set(range(7)) - L for L in lines]
edges = [(p, 7 + j) for j, bl in enumerate(blocks) for p in bl]
print("S_14 support (biplane incidence, UNVERIFIED identification): cycle dim, 4-cycle span =", four_span(14, edges))
edges = [(x, x ^ (1 << i)) for x in range(16) for i in range(4) if x < x ^ (1 << i)]
print("S_16 support (4-cube): cycle dim, 4-cycle span =", four_span(16, edges))
