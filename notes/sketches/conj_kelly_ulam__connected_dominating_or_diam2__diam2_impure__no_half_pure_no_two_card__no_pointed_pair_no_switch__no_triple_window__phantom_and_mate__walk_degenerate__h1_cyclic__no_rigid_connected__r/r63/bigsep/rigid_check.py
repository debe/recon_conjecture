#!/usr/bin/env python3
"""Rooted orbit-rigidity of an induced subgraph (the G-only side condition of `cut_of_ties` /
`BigSepClass` in r63_bigsep.lean).

For G with involutive automorphism tau and a vertex set U (|U| = k, U meets every tau-pair) with
root x in U: enumerate ALL maps phi : U -> V(G) that are induced embeddings of G[U] into G with
phi(x) = x (exactly the maps of the same type as the inclusion: same kernel, same pulled-back
adjacency).  RIGID iff every such phi has phi(u) in {u, tau u} for all u.

Also (option --twist): for a non-cut Q, count the rooted induced embeddings of G[U] into G^Q
(the theorem says: if G[U] is rigid in G and the rooted counts tie, this number equals the number
for G and all of them are orbit preserving, which is impossible for a non-cut Q).

Usage: rigid_check.py <g6 string or file> <s0> [--pairs a-b,c-d,...] [--seeds N] [--twistall]
One explicit graph per run; exact enumeration (backtracking)."""
import sys, random, itertools, time
import networkx as nx

def load(arg):
    try:
        s = open(arg).read().strip()
    except (FileNotFoundError, OSError):
        s = arg
    return nx.from_graph6_bytes(s.encode())

def embeddings(n, adjP, order, adjT, root_img, limit=None):
    """all injective phi on `order` (list of pattern vertices, order[0] = root) with
    adjT[phi u][phi v] == adjP[u][v] for all u != v, phi(order[0]) = root_img."""
    k = len(order)
    phi = {}
    used = [False] * n
    out = []
    degP = {u: sum(1 for v in order if v != u and adjP[u][v]) for u in order}
    degT = [sum(adjT[y]) for y in range(n)]
    def rec(i):
        if limit is not None and len(out) >= limit:
            return
        if i == k:
            out.append(dict(phi)); return
        u = order[i]
        prev = order[:i]
        for y in ([root_img] if i == 0 else range(n)):
            if used[y] or degT[y] < degP[u]:
                continue
            if all(adjT[y][phi[v]] == adjP[u][v] for v in prev):
                phi[u] = y; used[y] = True
                rec(i + 1)
                used[y] = False; del phi[u]
    rec(0)
    return out

def bfs_order(U, adj, root):
    """order with many back-constraints early: greedy by number of already placed neighbours."""
    order = [root]; rest = set(U) - {root}
    while rest:
        best = max(rest, key=lambda v: (sum(1 for w in order if adj[v][w]), sum(adj[v])))
        order.append(best); rest.remove(best)
    return order

def main():
    G = load(sys.argv[1]); s0 = int(sys.argv[2])
    n = G.number_of_nodes()
    tau = list(range(n))
    args = sys.argv[3:]
    seeds = 3; twistall = False
    if "--pairs" in args:
        for pr in args[args.index("--pairs") + 1].split(","):
            a, b = map(int, pr.split("-")); tau[a] = b; tau[b] = a
    else:
        npair = int(args[args.index("--npairs") + 1]) if "--npairs" in args else 8
        for i in range(npair):
            tau[2 * i] = 2 * i + 1; tau[2 * i + 1] = 2 * i
    if "--seeds" in args: seeds = int(args[args.index("--seeds") + 1])
    if "--twistall" in args: twistall = True
    adj = [[False] * n for _ in range(n)]
    for a, b in G.edges(): adj[a][b] = adj[b][a] = True
    assert all(tau[tau[v]] == v for v in range(n))
    assert all(adj[tau[x]][tau[y]] == adj[x][y] for x in range(n) for y in range(n)), "tau not an automorphism"
    reps = [v for v in range(n) if v < tau[v]]
    fixed = [v for v in range(n) if tau[v] == v]
    p = len(reps)
    medges = [(a, b) for a, b in itertools.combinations(reps, 2) if adj[a][b] != adj[a][tau[b]]]
    k = n - 2 * s0
    print(f"n={n} p={p} fixed={len(fixed)} s0={s0} k=n-2*s0={k} |E(MG)|={len(medges)}"
          f" diam={nx.diameter(G)} codiam={nx.diameter(nx.complement(G))}")
    if k < p:
        print("NO ROOM: k < p, no U meeting every pair fits"); return
    def twist(Q):
        Qs = set(Q); rep = [min(v, tau[v]) for v in range(n)]
        B = [row[:] for row in adj]
        for x in range(n):
            for y in range(n):
                a, b = rep[x], rep[y]
                if a != b and ((a, b) in Qs or (b, a) in Qs):
                    B[x][y] = not adj[x][y]
        return B
    def is_cut(Q):
        Qs = set(Q) | {(b, a) for a, b in Q}
        col = {}
        g = {a: [] for a in reps}
        for a, b in medges: g[a].append(b); g[b].append(a)
        for r in reps:
            if r in col: continue
            col[r] = 0; st = [r]
            while st:
                a = st.pop()
                for b in g[a]:
                    c = col[a] ^ (1 if (a, b) in Qs else 0)
                    if b not in col: col[b] = c; st.append(b)
                    elif col[b] != c: return False
        return True
    found = None
    for seed in range(seeds):
        rng = random.Random(seed)
        extra = [v for v in range(n) if v not in reps]
        rng.shuffle(extra)
        U = sorted(reps + extra[:k - p])
        nrig = 0; t0 = time.time()
        for x in U:
            order = bfs_order(U, adj, x)
            embs = embeddings(n, adj, order, adj, x)
            bad = [e for e in embs if any(e[u] not in (u, tau[u]) for u in U)]
            if not bad:
                nrig += 1
                if found is None: found = (U, x, len(embs))
        print(f"seed {seed}: U={U}: rigid roots {nrig}/{len(U)}  ({time.time()-t0:.1f}s)")
    if found is None:
        print("VERDICT: no rooted orbit-rigid (U, x) found among the tried U"); return
    U, x, ne = found
    print(f"VERDICT: rooted orbit-rigid: U={U}, root x={x}, #rooted induced embeddings into G = {ne}")
    # twists: count rooted induced embeddings of G[U] into G^Q
    order = bfs_order(U, adj, x)
    tests = []
    if twistall:
        tests = [[e] for e in medges] + [medges]
    else:
        tests = [[medges[0]], medges]
    seen = 0
    for Q in tests:
        cut = is_cut(Q)
        B = twist(Q)
        embs = embeddings(n, adj, order, B, x)
        pres = sum(1 for e in embs if all(e[u] in (u, tau[u]) for u in U))
        seen += 1
        if seen <= 6 or (not cut and len(embs) > 0):
            print(f"  Q={'E(MG)' if len(Q)==len(medges) and len(Q)>1 else Q}: cut={cut}  #rooted induced embeddings of G[U] into G^Q = {len(embs)} (orbit preserving: {pres})")
    print(f"  twists tested: {seen}")

main()
