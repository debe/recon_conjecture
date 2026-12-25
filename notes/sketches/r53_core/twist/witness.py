#!/usr/bin/env python3
"""Round 53, line twist_spectrum: ONE explicit structural witness (no enumeration table).

Decorated CFI necklace (t5 Prop N1 family), l = 3 gadgets, with a decoration chosen so that
real walk-and-degree H1 holds.  Checks, by exact integer arithmetic:
  * tau is an involutive automorphism; M_tau (definition of the checked statements) is the necklace;
  * H1: walk vectors and degree indicators span all tau-symmetric functions;
  * Q = {A0R0, A0R'0} is a set of M-edges and is NOT a cut of M;
  * the hypotheses of the compiled `twist_blind` hold entrywise for the gadget swaps s0, s1;
  * hence (and re-checked numerically): charpoly(K) = charpoly(G), charpoly of complements,
    and charpoly(K - v) = charpoly(G - v) for EVERY vertex v;
  * yet G and K = G^Q are not isomorphic.
The decoration is found by a seeded random draw (the draw only chooses the tau-symmetric part).
"""
import itertools, random, sys
import networkx as nx

L = 3
pairs = {}
idx = 0
for v in range(L):
    for nm in ("A", "R", "Rp"):
        pairs[(nm, v)] = idx; idx += 1
NP = idx                      # 9 doubleton orbits: vertices 2p, 2p+1
def vs(p): return (2 * p, 2 * p + 1)

def build(seed, nfix=3):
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
    # tau-symmetric decoration: complete blocks, fixed-point attachments, edges inside F
    for p in range(NP):
        for q in range(p + 1, NP):
            if (p, q) not in mset and rnd.random() < 0.3:
                for a in vs(p):
                    for b in vs(q): add(a, b)
    for f in range(2 * NP, n):
        for p in range(NP):
            if rnd.random() < 0.4:
                for a in vs(p): add(a, f)
        for g in range(2 * NP, f):
            if rnd.random() < 0.5: add(f, g)
    return n, adj, mset

def tau(x, n): return x ^ 1 if x < 2 * NP else x

def rank_mod(rows, p=2_147_483_647):
    rows = [list(r) for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        rows[rk] = [(x * inv) % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                fct = rows[i][c]
                rows[i] = [(x - fct * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def h1(n, adj):
    """rank of span{A^k 1, degree indicators}; H1 iff it equals the number of tau-orbits
    (all these vectors are tau-symmetric; full rank mod p implies full rank over Q)."""
    vecs = []; w = [1] * n
    for _ in range(n):
        vecs.append(w[:]); w = [sum(adj[x][y] * w[y] for y in range(n)) for x in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): vecs.append([1 if deg[x] == d else 0 for x in range(n)])
    return rank_mod(vecs), NP + (n - 2 * NP)

def charpoly(M):
    """Faddeev-LeVerrier over the integers (exact)."""
    n = len(M); c = [1]; B = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AB = [[sum(M[i][l] * B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AB[i][i] for i in range(n)); ck = -tr // k; assert -tr % k == 0
        c.append(ck)
        B = [[AB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return tuple(c)

def minor(M, v): return [[M[i][j] for j in range(len(M)) if j != v] for i in range(len(M)) if i != v]
def compl(M): return [[int(i != j) - M[i][j] for j in range(len(M))] for i in range(len(M))]

def main():
    for seed in range(1000):
        n, adj, mset = build(seed)
        r, need = h1(n, adj)
        if r == need: break
    else:
        sys.exit("no H1 decoration found")
    print(f"seed {seed}: n = {n}, tau-orbits = {need}, rank(walk + degree) = {r}  => H1 holds")
    T = lambda x: tau(x, n)
    assert all(adj[T(x)][T(y)] == adj[x][y] for x in range(n) for y in range(n)), "tau automorphism"
    # M_tau from the definition in the checked statements, on representatives 2p
    M = set()
    for p in range(NP):
        for q in range(p + 1, NP):
            if adj[2 * p][2 * q] != adj[2 * p][2 * q + 1]: M.add((p, q))
    assert M == mset, "M_tau is the necklace"
    A0, R0, Rp0 = pairs[("A", 0)], pairs[("R", 0)], pairs[("Rp", 0)]
    Q = {(min(A0, R0), max(A0, R0)), (min(A0, Rp0), max(A0, Rp0))}
    assert Q <= M
    # Q is a cut iff the Z2 system c(p)+c(q) = [pq in Q] on M-edges is solvable
    col = {0: 0}; stack = [0]; is_cut = True
    while stack:
        p = stack.pop()
        for (a, b) in M:
            if p in (a, b):
                q = b if a == p else a; want = col[p] ^ ((a, b) in Q)
                if q not in col: col[q] = want; stack.append(q)
                elif col[q] != want: is_cut = False
    assert len(col) == NP
    print("Q is a cut of M_tau:", is_cut); assert not is_cut
    rep = lambda x: min(x, T(x))
    def D(x, y):
        a, b = rep(x) // 2, rep(y) // 2
        return x < 2 * NP and y < 2 * NP and (min(a, b), max(a, b)) in Q
    K = [[(1 - adj[x][y]) if D(x, y) else adj[x][y] for y in range(n)] for x in range(n)]
    # matrix form of the twist (compiled as twist_sym_part / twist_anti_part)
    N = lambda B, x, y: B[x][y] - B[x][T(y)]
    assert all(K[x][y] + K[x][T(y)] == adj[x][y] + adj[x][T(y)] for x in range(n) for y in range(n))
    assert all(N(K, x, y) == (-1 if D(x, y) else 1) * N(adj, x, y) for x in range(n) for y in range(n))
    # gadget swaps: s0 = swap R0 <-> R'0; s1 = swap R1 <-> R'1 composed with tau on the pairs
    # A0, A2, R1, R'1, R2, R'2 (the side of the cut avoiding R0, R'0)
    def swap(v, switch):
        R, Rp = pairs[("R", v)], pairs[("Rp", v)]
        def s(x):
            if x >= 2 * NP: return x
            p, b = divmod(x, 2)
            q = Rp if p == R else R if p == Rp else p
            return 2 * q + (b ^ (p in switch))
        return s
    s0 = swap(0, set())
    s1 = swap(1, {pairs[k] for k in (("A", 0), ("A", 2), ("R", 1), ("Rp", 1), ("R", 2), ("Rp", 2))})
    for name, s in (("s0", s0), ("s1", s1)):
        assert sorted(s(x) for x in range(n)) == list(range(n))
        assert all(s(T(x)) == T(s(x)) for x in range(n))
        ok = all((-1 if D(x, y) else 1) * N(adj, x, y) == N(adj, s(x), s(y))
                 for x in range(n) for y in range(n))
        aut = all(adj[s(x)][s(y)] == adj[x][y] for x in range(n) for y in range(n))
        print(f"{name}: hypothesis h_sigma of twist_blind holds: {ok}; "
              f"s is an automorphism of G: {aut}; fixed vertices: {sum(s(x) == x for x in range(n))}")
        assert ok
    assert all(s0(x) == x or s1(x) == x for x in range(n)), "every vertex fixed by s0 or s1"
    print("every vertex is fixed by s0 or s1")
    # numerical re-check of the conclusions
    print("charpoly(K) == charpoly(G):", charpoly(K) == charpoly(adj))
    print("charpoly(compl K) == charpoly(compl G):", charpoly(compl(K)) == charpoly(compl(adj)))
    print("charpoly(K - v) == charpoly(G - v) for all v:",
          all(charpoly(minor(K, v)) == charpoly(minor(adj, v)) for v in range(n)))
    print("charpoly(compl(K - v)) == charpoly(compl(G - v)) for all v:",
          all(charpoly(compl(minor(K, v))) == charpoly(compl(minor(adj, v))) for v in range(n)))
    g = nx.from_edgelist([(x, y) for x in range(n) for y in range(x) if adj[x][y]]); g.add_nodes_from(range(n))
    k = nx.from_edgelist([(x, y) for x in range(n) for y in range(x) if K[x][y]]); k.add_nodes_from(range(n))
    print("G isomorphic to K:", nx.is_isomorphic(g, k))
    bad = [v for v in range(n)
           if not nx.is_isomorphic(g.subgraph([u for u in range(n) if u != v]),
                                   k.subgraph([u for u in range(n) if u != v]))]
    print("aligned cards G - v, K - v non-isomorphic at", len(bad), "of", n, "vertices")
    cg = [g.subgraph([u for u in range(n) if u != v]) for v in range(n)]
    ck = [k.subgraph([u for u in range(n) if u != v]) for v in range(n)]
    matched = 0
    for c in cg:
        j = next((j for j, d in enumerate(ck) if d is not None and nx.is_isomorphic(c, d)), None)
        if j is not None: ck[j] = None; matched += 1
    print("cards of G matched to isomorphic cards of K (deck comparison):", matched, "of", n,
          "=> hypomorphic:", matched == n)
    # beyond the spectral layer: theta homomorphism counts
    #   hom(Theta_{a,b,c}, X) = sum_{u,v} (A^a)_{uv} (A^b)_{uv} (A^c)_{uv}
    # couple the symmetric part (where H1 lives) with the antisymmetric part (where Q lives).
    def powers(M, m):
        out = [[[int(i == j) for j in range(n)] for i in range(n)]]
        for _ in range(m):
            P = out[-1]
            out.append([[sum(P[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)])
        return out
    PG, PK = powers(adj, 12), powers(K, 12)
    th = lambda P, a, b, c: sum(P[a][u][v] * P[b][u][v] * P[c][u][v] for u in range(n) for v in range(n))
    diff = [(a + b + c - 1, a, b, c) for a in range(1, 13) for b in range(a, 13) for c in range(b, 13)
            if th(PG, a, b, c) != th(PK, a, b, c)]
    print("closed-walk traces tr(A^k) equal for k <= 12:",
          all(sum(PG[k][u][u] for u in range(n)) == sum(PK[k][u][u] for u in range(n)) for k in range(13)))
    print("smallest theta (order, a, b, c) with hom(Theta, G) != hom(Theta, K):", min(diff) if diff else None)
    print("theta counts compared for 1 <= a <= b <= c <= 12 (orders up to 35 > n):", "all equal" if not diff else "differ")
    # entrywise: is every antisymmetric walk kernel of K a fixed sign pattern times that of G?
    NG = lambda P, k, u, v: P[k][u][v] - P[k][u][T(v)]
    sgn_ok = all(abs(NG(PK, k, u, v)) == abs(NG(PG, k, u, v)) for k in range(13) for u in range(n) for v in range(n))
    pat = {}
    consistent = True
    for kk in range(13):
        for u in range(n):
            for v in range(n):
                a_, b_ = NG(PG, kk, u, v), NG(PK, kk, u, v)
                if a_ != 0:
                    sg = 1 if a_ == b_ else -1
                    consistent &= pat.setdefault((u, v), sg) == sg
    print("|N_k(K)| == |N_k(G)| entrywise for k <= 12:", sgn_ok, "; sign pattern independent of k:", consistent)
    # a deeper series-parallel pattern: two thetas glued in series,
    #   sum_{u,v,w} (A^a o A^b)_{uv} (A^c o A^d)_{vw}  (o = entrywise product)
    def sp(P, a, b, c, d):
        X = [[P[a][u][v] * P[b][u][v] for v in range(n)] for u in range(n)]
        Y = [[P[c][u][v] * P[d][u][v] for v in range(n)] for u in range(n)]
        return sum(X[u][v] * Y[v][w] for u in range(n) for v in range(n) for w in range(n))
    d2 = [(a + b + c + d - 1, a, b, c, d) for a in range(1, 5) for b in range(a, 5) for c in range(1, 5) for d in range(c, 5)
          if sp(PG, a, b, c, d) != sp(PK, a, b, c, d)]
    print("series of two digons-of-paths (a,b),(c,d) <= 4: smallest (order, a, b, c, d) with different hom count:", min(d2) if d2 else None)
    print("graph6 G:", nx.to_graph6_bytes(nx.convert_node_labels_to_integers(g, ordering="sorted"), header=False).decode().strip())
    print("graph6 K:", nx.to_graph6_bytes(nx.convert_node_labels_to_integers(k, ordering="sorted"), header=False).decode().strip())

main()
