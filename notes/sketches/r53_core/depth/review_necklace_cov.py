# Independent check of the general-l covering sketch (OrbUnc d = 0 for d < l, OrbUnc l = 4^l transversals)
import itertools, random, sys
import networkx as nx
from collections import Counter, deque

def build(L, seed=0, nfix=3):
    pairs = {}; idx = 0
    for v in range(L):
        for nm in ("A", "R", "Rp"):
            pairs[(nm, v)] = idx; idx += 1
    NP = idx
    rnd = random.Random(seed)
    n = 2 * NP + nfix
    adj = [[0] * n for _ in range(n)]
    def add(a, b): adj[a][b] = adj[b][a] = 1
    medges = []
    for v in range(L):
        A, R, Rp, A1 = pairs[("A", v)], pairs[("R", v)], pairs[("Rp", v)], pairs[("A", (v + 1) % L)]
        for (p, q, sign) in ((A, R, +1), (R, A1, +1), (Rp, A1, +1), (A, Rp, -1)):
            medges.append((min(p, q), max(p, q)))
            if sign > 0: add(2 * p, 2 * q); add(2 * p + 1, 2 * q + 1)
            else:        add(2 * p, 2 * q + 1); add(2 * p + 1, 2 * q)
    mset = set(medges)
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in mset and rnd.random() < 0.3:
                for a in (2*p, 2*p+1):
                    for b in (2*q, 2*q+1): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < 0.4:
                for a in (2*p, 2*p+1): add(a, f)
        for g in range(2 * NP, f):
            if rnd.random() < 0.5: add(f, g)
    return n, NP, adj, mset, pairs

def run(L, dmax):
    n, NP, adj, mset, pairs = build(L)
    T = lambda x: x ^ 1 if x < 2 * NP else x
    rep = lambda x: min(x, T(x))
    A0, R0, Rp0 = pairs[("A", 0)], pairs[("R", 0)], pairs[("Rp", 0)]
    Q = {frozenset((2*A0, 2*R0)), frozenset((2*A0, 2*Rp0))}
    D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
    N = lambda x, y: adj[x][y] - adj[x][T(y)]
    sgn = [[(-1 if D(x, y) else 1) * N(x, y) for y in range(n)] for x in range(n)]
    Mg = nx.Graph(); Mg.add_nodes_from(range(NP)); Mg.add_edges_from(mset)
    adm = []
    for m in nx.isomorphism.GraphMatcher(Mg, Mg).isomorphisms_iter():
        sb = [m[p] for p in range(NP)]
        # solve bits by BFS from orbit 0 with both choices
        for b0 in (0, 1):
            bits = [None]*NP; bits[0] = b0; dq = deque([0]); ok = True
            while dq and ok:
                p = dq.popleft()
                for q in Mg[p]:
                    # need a(s(2p), s(2q)) == sgn(2p, 2q)
                    want = sgn[2*p][2*q]
                    for bq in (0, 1):
                        sx = 2*sb[p] + bits[p]; sy = 2*sb[q] + bq
                        if N(sx, sy) == want: break
                    else: ok = False; break
                    if bits[q] is None: bits[q] = bq; dq.append(q)
                    elif bits[q] != bq: ok = False; break
            if not ok or None in bits: continue
            s = [2*sb[x//2] + ((x & 1) ^ bits[x//2]) for x in range(2*NP)] + list(range(2*NP, n))
            if all(sgn[x][y] == N(s[x], s[y]) for x in range(n) for y in range(n)) and \
               all(s[T(x)] == T(s[x]) for x in range(n)):
                adm.append(tuple(s))
    adm = sorted(set(adm))
    layer = lambda v: {2*pairs[("R", v)], 2*pairs[("R", v)]+1, 2*pairs[("Rp", v)], 2*pairs[("Rp", v)]+1}
    def orbgood(S, s): return all(s[x] == x or s[x] == T(x) or (T(x) in S and s[x] in S) for x in S)
    print(f"L={L} n={n} |Adm(id on Fix)|={len(adm)}")
    for d in range(0, dmax+1):
        cnt = 0; ok_struct = True
        for c in itertools.combinations(range(n), d):
            S = frozenset(c)
            unc = not any(orbgood(S, s) for s in adm)
            pred = all(1 <= len(S & layer(v)) <= 3 for v in range(L))
            cnt += unc
            if unc != pred: ok_struct = False
        print(f"  d={d}: |OrbUnc|={cnt}  OrbUnc == {{S: every layer met properly}}: {ok_struct}")

if __name__ == "__main__":
  for L, dm in ((3, 4), (4, 4), (5, 5)):
    run(L, dm)
