#!/usr/bin/env python3
"""Independent re-check (pure Python, networkx only for parsing; no C, no pmlib) of the exhaustive
enumeration on the n = 14 witness: all U = transversals of the 6 pairs (the whole range k <= n - 2 s0 = 6),
all roots; realisations by plain backtracking over injective maps; Lean definitions `RealIn` (J = []) and
`Keep` literally.  Prints the totals to compare with datum_enum, and the best datum.
Usage: indep_check.py <g6> <npairs> <kmax>"""
import sys, itertools
import networkx as nx
G = nx.from_graph6_bytes(sys.argv[1].encode()); n = G.number_of_nodes(); npairs = int(sys.argv[2]); kmax = int(sys.argv[3])
tau = [x ^ 1 if x < 2 * npairs else x for x in range(n)]
adj = [[G.has_edge(a, b) for b in range(n)] for a in range(n)]
assert all(adj[tau[a]][tau[b]] == adj[a][b] for a in range(n) for b in range(n))
reps = [a for a in range(n) if a < tau[a]]
mg = [(a, b) for a in reps for b in reps if a < b and adj[a][b] != adj[a][tau[b]]]
print("MG edges", mg)
W = reps                      # the cycle is Hamiltonian on the pairs
def reals(U, x):
    order = [x] + [u for u in U if u != x]; out = []
    def rec(i, phi):
        if i == len(order): out.append(dict(phi)); return
        u = order[i]
        for y in ([x] if i == 0 else range(n)):
            if y in phi.values(): continue
            if all(adj[y][phi[v]] == adj[u][v] for v in order[:i]):
                phi[u] = y; rec(i + 1, phi); del phi[u]
    rec(0, {}); return out
tot_d = tot_r = tot_i = good = rigid = 0; best = None
others = [v for v in range(n) if tau[v] == v]
for choice in itertools.product(*[[(a,), (tau[a],), (a, tau[a])] for a in W]):
    base = [v for c in choice for v in c]
    for e in range(0, kmax - len(base) + 1):
        for ex in itertools.combinations(others, e):
            U = sorted(base + list(ex))
            for x in U:
                R = reals(U, x); N = len(R)
                inc = sum(min(sum(1 for phi in R if phi[u] not in (u, tau[u])) for u in c) for c in choice)
                tot_d += 1; tot_r += N; tot_i += inc
                good += inc < N; rigid += inc == 0
                if best is None or inc - N < best[0]: best = (inc - N, U, x, N, inc)
print(f"data {tot_d} rigid {rigid} count {good}; realisations {tot_r}, incidences (best transversal) {tot_i}")
print(f"closest datum: U={best[1]} root={best[2]} realisations={best[3]} incidences={best[4]} (needs incidences < realisations)")
