#!/usr/bin/env python3
"""Round 64, line LOCAL: ONE explicit graph per run (scripts only; nothing here is a result).

For a graph G with involutive automorphism tau (pairs (2i, 2i+1), i < npairs; the rest fixed) and a
spanning cost s0 (script value of earlier rounds), at J = [] and k = n - 2*s0:

 (a) metric clauses, integral H1 in rank form, MG cyclic (pmlib.Prof, the literal Lean encodings);
 (b) a cycle C of MG (first element of a cycle basis, or --cycle a,b,c,...), W = its representatives;
 (c) for `--seeds` random U (|U| = k, U meets EVERY tau-pair, so that the kappa of the leaf's
     odd-order clauses cannot be restricted to U) and every root x in U: ALL rooted induced
     self-embeddings phi of G[U] into G with phi(x) = x (exact backtracking) and
       RigidOn(W): every phi keeps the tau-orbit of every vertex of U over C      (r64 `RigidOn`)
       COUNT(W):  sum_{u in A} #{phi : phi(u) not in orbit(u)} < #{phi}            (r64 `loc_of_ties_count`)
     with A = one vertex of U per pair of C;
 (d) ONE explicit almost-automorphism (r64 `AlmostAut`): U, root x, phi, the moved vertex over C;
     re-verified independently of the enumeration;
 (e) the leaf's `no_two_card` clause on this graph: number of ordered pairs (u, v) for which the
     clause BODY holds (G - {u, v} has a unique copy and every automorphism g has an h preserving
     N(v) with g.h preserving N(u)).  The leaf needs 0; `leaf_two_card_nonrigid` then gives a
     second copy or an N(u)-moving automorphism of every pair-card.

Usage: local_check.py <g6 string or file> <s0> [--npairs P] [--seeds N] [--cycle a,b,...] [--twocard]"""
import sys, os, random, itertools, time
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pmlib import Prof

def load(arg):
    try:
        s = open(arg).read().strip()
    except (FileNotFoundError, OSError):
        s = arg
    return nx.from_graph6_bytes(s.encode())

def embeddings(n, adjP, order, adjT, root_img):
    """all injective phi on `order` with adjT[phi u][phi v] == adjP[u][v]; phi(order[0]) = root_img
    (root_img None: unrooted)."""
    k = len(order); phi = {}; used = [False] * n; out = []
    def rec(i):
        if i == k:
            out.append(dict(phi)); return
        u = order[i]; prev = order[:i]
        for y in ([root_img] if (i == 0 and root_img is not None) else range(n)):
            if used[y]:
                continue
            if all(adjT[y][phi[v]] == adjP[u][v] for v in prev):
                phi[u] = y; used[y] = True
                rec(i + 1)
                used[y] = False; del phi[u]
    rec(0)
    return out

def greedy_order(U, adj, root):
    order = [root]; rest = set(U) - {root}
    while rest:
        best = max(rest, key=lambda v: (sum(1 for w in order if adj[v][w]), sum(adj[v])))
        order.append(best); rest.remove(best)
    return order

def main():
    G = load(sys.argv[1]); s0 = int(sys.argv[2]); args = sys.argv[3:]
    n = G.number_of_nodes()
    npair = int(args[args.index("--npairs") + 1]) if "--npairs" in args else 8
    seeds = int(args[args.index("--seeds") + 1]) if "--seeds" in args else 20
    tau = list(range(n))
    for i in range(npair):
        tau[2 * i] = 2 * i + 1; tau[2 * i + 1] = 2 * i
    adj = [[False] * n for _ in range(n)]
    for a, b in G.edges(): adj[a][b] = adj[b][a] = True
    A01 = [[1 if adj[x][y] else 0 for y in range(n)] for x in range(n)]
    P = Prof(n, A01, tau)   # asserts tau involutive automorphism
    cyc = nx.cycle_basis(P.MG)
    print(f"(a) n={n} p={P.p} fixed={len(P.fixed)} metric(conn, coconn, diam, codiam)={P.metric()} "
          f"H1(rank form)={P.H1} rankW={P.rankW} orbits={P.orbits} |E(MG)|={len(P.medges)} "
          f"cycle-basis lengths={sorted(len(c) for c in cyc)}")
    assert P.H1 and P.metric() == (True, True, 2, 2) and cyc
    if "--cycle" in args:
        C = [int(t) for t in args[args.index("--cycle") + 1].split(",")]
    else:
        C = cyc[0]
    assert all(P.MG.has_edge(C[i], C[(i + 1) % len(C)]) for i in range(len(C))) and len(set(C)) == len(C) >= 3
    k = n - 2 * s0
    print(f"(b) cycle C of MG (representatives): {C}; s0={s0}; k=n-2*s0={k}; "
          f"cheap criterion |C|*s0+1 <= n: {len(C)*s0+1 <= n}")
    reps = P.reps
    assert k >= len(reps), "no room for U meeting every pair"
    orb = lambda v: (v, tau[v])
    tot = rig = cnt = 0; witness = None; allrig_U = 0; anyrig = None
    for seed in range(seeds):
        rng = random.Random(seed)
        base = [rng.choice([a, tau[a]]) for a in reps]          # one vertex of every pair
        extra = [v for v in range(n) if v not in base]; rng.shuffle(extra)
        U = sorted(base + extra[:k - len(base)])
        Aset = []
        for a in C:
            Aset.append(a if a in U else tau[a])
        overC = [u for u in U if min(u, tau[u]) in C]
        r_here = 0
        for x in U:
            embs = embeddings(n, adj, greedy_order(U, adj, x), adj, x)
            N = len(embs)
            moved = [e for e in embs if any(e[u] not in orb(u) for u in overC)]
            M = sum(sum(1 for e in embs if e[u] not in orb(u)) for u in Aset)
            tot += 1
            if not moved:
                rig += 1; r_here += 1
                if anyrig is None: anyrig = (U, x, N)
            if M < N: cnt += 1
            if moved and witness is None:
                e = moved[0]; u = next(u for u in overC if e[u] not in orb(u))
                witness = (U, x, e, u, N, len(moved), M)
        if r_here == len(U): allrig_U += 1
    print(f"(c) {seeds} random U (meeting every pair), all roots: data={tot}  RigidOn(W)={rig}  "
          f"COUNT(W)={cnt}  (U rigid at every root: {allrig_U}/{seeds})")
    if anyrig:
        print(f"    first rigid datum on C: U={anyrig[0]} root={anyrig[1]} #realisations={anyrig[2]}")
    if witness:
        U, x, e, u, N, nm, M = witness
        # independent re-verification
        assert e[x] == x and len(set(e.values())) == len(U)
        assert all(adj[e[a]][e[b]] == adj[a][b] for a in U for b in U if a != b)
        assert tau[u] != u and min(u, tau[u]) in C and e[u] not in (u, tau[u])
        S = sorted(set(range(n)) - set(U)); S2 = sorted(set(range(n)) - set(e.values()))
        print(f"(d) explicit almost-automorphism: U=V-S, S={S} (|S|={len(S)}=2*s0), root x={x},")
        print(f"    phi={[(a, e[a]) for a in U if e[a] != a]} (identity elsewhere), image = V-S' with S'={S2},")
        print(f"    moved vertex over C: {u} -> {e[u]} (orbit {orb(u)}); this datum: #realisations={N}, "
              f"non-keeping={nm}, incidences M={M}; verified: induced embedding, root fixed")
    else:
        print("(d) no almost-automorphism found among the tried data")
    if "--twocard" in args:
        t0 = time.time(); body = 0; second = 0; nontriv = 0; keyed = {}
        for u in range(n):
            for v in range(n):
                if u == v: continue
                X = [w for w in range(n) if w not in (u, v)]
                if (min(u, v), max(u, v)) not in keyed:
                    keyed[(min(u, v), max(u, v))] = embeddings(n, adj, greedy_order(X, adj, X[0]), adj, None)
                embs = keyed[(min(u, v), max(u, v))]
                Xs = set(X)
                auts = [e for e in embs if set(e.values()) == Xs]
                unique = len(auts) == len(embs)
                # body: unique and for all g exists h: h preserves N(v), g.h preserves N(u)
                presv = [h for h in auts if all(adj[v][h[w]] == adj[v][w] for w in X)]
                ok = unique and all(any(all(adj[u][g[h[w]]] == adj[u][w] for w in X) for h in presv) for g in auts)
                body += ok
                if u < v:
                    second += (not unique); nontriv += (len(auts) > 1)
        print(f"(e) no_two_card: ordered pairs (u,v) with the clause BODY true: {body} of {n*(n-1)} "
              f"(leaf needs 0); unordered pairs with a second copy: {second}, with |Aut(G-u-v)|>1: {nontriv} "
              f"of {n*(n-1)//2}  ({time.time()-t0:.0f}s)")

main()
