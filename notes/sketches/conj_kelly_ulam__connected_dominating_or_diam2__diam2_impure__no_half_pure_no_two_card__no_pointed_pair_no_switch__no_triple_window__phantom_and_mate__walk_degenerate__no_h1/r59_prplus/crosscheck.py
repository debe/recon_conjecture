"""Self-test of calib.prplus against the literal Lean binders (brute force over all H that agree
with G off z and all permutations tau).  A test of the script, not evidence about any conjecture."""
import itertools, sys
import networkx as nx
sys.dont_write_bytecode = True
sys.path.insert(0, "/home/db/repositories/recon_conjecture/tools/search")
from small_graphs import all_graphs
import calib


def literal(G):
    V = list(G.nodes()); n = len(V)
    dG = dict(G.degree())
    tgt_bad, src_bad = set(), set()
    for z in V:
        others = [x for x in V if x != z]
        for k in range(n):
            for A in itertools.combinations(others, k):
                H = calib.rewire(G, z, A)
                if nx.is_isomorphic(G, H):
                    continue
                dH = dict(H.degree())
                for perm in itertools.permutations(others):
                    tau = dict(zip(others, perm)); tau[z] = z
                    if not all(dH[tau[u]] == dG[u] for u in V):
                        continue
                    for s in others:
                        r = tau[s]
                        if nx.is_isomorphic(G.subgraph([x for x in V if x != s]),
                                            H.subgraph([x for x in V if x != r])):
                            tgt_bad.add((s, z)); src_bad.add((r, z))
    pairs = [(a, z) for a in V for z in V if a != z]
    return [p for p in pairs if p not in tgt_bad], [p for p in pairs if p not in src_bad]


tot = nbad = 0
for n in range(3, int(sys.argv[1]) + 1):
    for G in all_graphs(n):
        t1, s1, nb = calib.prplus(G)
        t2, s2 = literal(G)
        assert sorted(t1) == sorted(t2) and sorted(s1) == sorted(s2), nx.to_graph6_bytes(G)
        tot += 1; nbad += (nb > 0)
print("calib.prplus agrees with the literal binders on", tot, "graphs;", nbad, "of them have a bad triple")
