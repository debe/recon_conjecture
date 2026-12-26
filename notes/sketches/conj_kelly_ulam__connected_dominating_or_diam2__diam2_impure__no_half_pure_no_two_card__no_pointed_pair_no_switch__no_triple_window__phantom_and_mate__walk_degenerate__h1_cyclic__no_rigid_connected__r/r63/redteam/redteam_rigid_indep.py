#!/usr/bin/env python3
"""Independent re-check of the r63 rooted orbit-rigidity datum (Lean `hrig` with J = [] in
`cut_of_ties` / `BigSepClass`), by a different method than r63/bigsep/rigid_check.py:
networkx VF2 (GraphMatcher, induced subgraph isomorphisms), root fixed by a node label.

Lean condition checked (J = []): for every phi : U -> V(G) with phi(root) = root, injective
(same kernel as the inclusion), and G.Adj(phi u, phi v) <-> G.Adj(u, v) for all u, v in U:
every u in U with tau u != u has phi u in {u, tau u}.  (Fixed vertices are NOT constrained,
exactly as in Lean; rigid_check.py checks the stronger version.)

Also checks hcov (U meets every tau-pair) and the size k + 2*s0 <= n.
Usage: redteam_rigid_indep.py <g6file> <npairs> <s0> <root> <U comma list>"""
import sys, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

g6, npairs, s0, root = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
U = [int(x) for x in sys.argv[5].split(",")]
G = nx.from_graph6_bytes(open(g6).read().strip().encode())
n = G.number_of_nodes()
tau = list(range(n))
for i in range(npairs):
    tau[2 * i], tau[2 * i + 1] = 2 * i + 1, 2 * i
assert all(G.has_edge(tau[a], tau[b]) for a, b in G.edges()), "tau not an automorphism"
reps = [a for a in range(n) if a < tau[a]]
hcov = all(a in U or tau[a] in U for a in reps)
k = len(U)
print(f"n={n} p={len(reps)} k={k} s0={s0} size k+2s0<=n: {k + 2 * s0 <= n}  hcov: {hcov}  root={root}")
P = G.subgraph(U).copy()
T = G.copy()
for v in P: P.nodes[v]["r"] = (v == root)
for v in T: T.nodes[v]["r"] = (v == root)
# GraphMatcher(G1, G2).subgraph_isomorphisms_iter(): induced subgraphs of G1 isomorphic to G2,
# mapping G1-node -> G2-node.  So G1 = T (target), G2 = P (pattern); invert.
gm = GraphMatcher(T, P, node_match=lambda a, b: a["r"] == b["r"])
tot = bad = 0
for m in gm.subgraph_isomorphisms_iter():
    phi = {u: t for t, u in m.items()}
    tot += 1
    if any(tau[u] != u and phi[u] not in (u, tau[u]) for u in U):
        bad += 1
        if bad <= 3:
            print("  non-orbit-preserving:", {u: phi[u] for u in U if phi[u] not in (u, tau[u])})
print(f"rooted induced embeddings: {tot}, non-orbit-preserving (Lean sense): {bad}  ->"
      f" {'RIGID' if bad == 0 else 'NOT RIGID'}")
