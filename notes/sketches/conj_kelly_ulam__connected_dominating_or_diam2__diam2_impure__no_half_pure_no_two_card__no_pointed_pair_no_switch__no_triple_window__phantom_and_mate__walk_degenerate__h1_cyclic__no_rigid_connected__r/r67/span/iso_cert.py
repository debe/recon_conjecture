#!/usr/bin/env python3
"""Round 67, line SPAN: isolation certificates (`IsoCert` of r67_span.lean) on ONE explicit graph.

usage: iso_cert.py <graph6> <npairs> [maxtree] [maxall]
(maxall: also use ALL connected rooted patterns on <= maxall vertices as tests; these are `Usable`
only for an admissible pair with  maxall + s0 <= n, which the script does not check)
tau = (0 1)(2 3)...(2*npairs-2 2*npairs-1), other vertices fixed.  Exact integers.
For every chordless cycle Z of the matching graph MG the script searches tree-test lists
L_0, ..., L_{|Z|-1} (one per position) of least total cost  sum tcost(L_t)  such that the only
closed sequence of nonzero signed weight on which no test value is attained is Z itself, and
compares with the range of `IsoCert`:  |Z| + sum tcost(L_t) < n.
A script fact about one graph; not a result.
"""
import sys, itertools
import networkx as nx

def rooted_trees(k, memo={}):
    """rooted trees on k vertices as sorted tuples of child subtrees"""
    if k in memo: return memo[k]
    if k == 1: memo[1] = [()]; return memo[1]
    out = set()
    def parts(m, mx):
        if m == 0: yield (); return
        for a in range(min(m, mx), 0, -1):
            for rest in parts(m - a, a): yield (a,) + rest
    for p in parts(k - 1, k - 1):
        for combo in itertools.product(*[rooted_trees(a) for a in p]):
            out.add(tuple(sorted(combo)))
    memo[k] = sorted(out); return memo[k]

def rh(T, adj, n, memo):
    if T in memo: return memo[T]
    v = [1] * n
    for c in T:
        hc = rh(c, adj, n, memo)
        v = [v[x] * sum(hc[y] for y in adj[x]) for x in range(n)]
    memo[T] = v; return v

def size(T): return 1 + sum(size(c) for c in T)

def main():
    g6, npairs = sys.argv[1], int(sys.argv[2]); maxtree = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    maxall = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    G = nx.from_graph6_bytes(g6.encode()); n = G.number_of_nodes()
    adj = [sorted(G[x]) for x in range(n)]
    tau = [x ^ 1 if x < 2 * npairs else x for x in range(n)]
    assert all(G.has_edge(tau[a], tau[b]) for a, b in G.edges()), "tau is not an automorphism"
    reps = [x for x in range(n) if x < tau[x]]
    c = {(a, b): int(G.has_edge(a, b)) - int(G.has_edge(a, tau[b])) for a in reps for b in reps}
    MG = nx.Graph(); MG.add_nodes_from(reps)
    MG.add_edges_from((a, b) for a in reps for b in reps if a < b and c[(a, b)] != 0)
    loops = [a for a in reps if c[(a, a)] != 0]
    memo = {}
    tests = []  # (cost, killed set of reps, value-at-rep dict)
    for k in range(2, maxtree + 1):
        for T in rooted_trees(k):
            h = rh(T, adj, n, memo)
            for val in sorted(set(h[u] for u in reps)):
                tests.append((k - 1, frozenset(u for u in reps if h[u] == val), T, val))
    if maxall:
        from networkx.generators.atlas import graph_atlas_g
        seen = set()
        for F in graph_atlas_g():
            k = F.number_of_nodes()
            if k < 2 or k > maxall or not nx.is_connected(F): continue
            fe = list(F.edges())
            for root in F.nodes():
                order = [root] + [v for v in F.nodes() if v != root]
                h = []
                for x in range(n):
                    cnt = 0
                    for img in itertools.product(range(n), repeat=k - 1):
                        m = dict(zip(order, (x,) + img))
                        if all(m[b] in G[m[a]] for a, b in fe): cnt += 1
                    h.append(cnt)
                key = (k, tuple(h))
                if key in seen: continue
                seen.add(key)
                for val in sorted(set(h[u] for u in reps)):
                    tests.append((k - 1, frozenset(u for u in reps if h[u] == val), ('atlas', k, root), val))
    print(f"all patterns <= {maxall} vertices; " if maxall else "", end="")
    print(f"n={n} pairs={len(reps)} MG edges={sorted(MG.edges())} loops(j~tau j)={loops} trees<= {maxtree} vertices, tests={len(tests)}")
    full = frozenset(reps)
    def options(v, cap):
        best = {full: 0}
        changed = True
        while changed:
            changed = False
            for (cst, kill, T, val) in tests:
                if v in kill: continue
                for S, c0 in list(best.items()):
                    S2 = S - kill; c2 = c0 + cst
                    if S2 != S and c2 <= cap and best.get(S2, 10**9) > c2:
                        best[S2] = c2; changed = True
        items = sorted(best.items(), key=lambda kv: (kv[1], len(kv[0])))
        par = []
        for S, c0 in items:
            if not any(S2 <= S and c2 <= c0 for S2, c2 in par): par.append((S, c0))
        return par
    nz = {(a, b) for (a, b), val in c.items() if val != 0}
    def count_closed(As):
        # number of closed sequences y_t in As[t] with c(y_t, y_{t+1}) != 0 cyclically
        tot = 0
        for y0 in As[0]:
            vec = {y0: 1}
            for t in range(1, len(As)):
                nv = {}
                for u, m in vec.items():
                    for w in As[t]:
                        if (u, w) in nz: nv[w] = nv.get(w, 0) + m
                vec = nv
            tot += sum(m for u, m in vec.items() if (u, y0) in nz)
        return tot
    for Z in [z for z in nx.chordless_cycles(MG) if len(z) >= 3]:
        L = len(Z); cap = n - L - 1
        opts = [options(v, cap) for v in Z]
        best = [None, cap + 1]
        def dfs(t, cost, As):
            if cost >= best[1]: return
            if t == L:
                if count_closed(As) == 1: best[0], best[1] = list(As), cost
                return
            for S, c0 in opts[t]:
                if cost + c0 < best[1]: dfs(t + 1, cost + c0, As + [S])
        dfs(0, 0, [])
        if best[0] is None:
            print(f"cycle {Z} (length {L}): no certificate with test cost <= {cap}  (range |Z| + cost < n = {n})")
        else:
            print(f"cycle {Z} (length {L}): least test cost {best[1]} <= cap {cap}: IsoCert in range; allowed sets {[sorted(S) for S in best[0]]}")

main()
