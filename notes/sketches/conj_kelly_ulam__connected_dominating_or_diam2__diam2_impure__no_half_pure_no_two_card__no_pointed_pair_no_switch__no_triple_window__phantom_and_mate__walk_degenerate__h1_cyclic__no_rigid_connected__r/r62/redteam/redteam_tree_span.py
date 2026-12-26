#!/usr/bin/env python3
"""Tree-spanning cost t_T: least t such that rooted-tree hom-count vectors (trees on <= t vertices)
span the tau-invariant vectors (rank on orbit representatives = number of orbits), mod a prime.
Rank mod p <= rational rank, and rational rank <= #orbits, so rank mod p = #orbits certifies TreeSpan t;
rank mod p < #orbits only suggests failure (checked with two primes).
Usage: tree_span.py <g6file> [tmax]"""
import sys
import numpy as np
import networkx as nx

G = nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode())
tmax = int(sys.argv[2]) if len(sys.argv) > 2 else 14
n = G.number_of_nodes()
tau = [x ^ 1 if x < 16 else x for x in range(n)]
if len(sys.argv) > 3:
    tau = list(range(n))
    for pr in sys.argv[3].split(","):
        a, b = map(int, pr.split("-")); tau[a] = b; tau[b] = a
orb = sorted({min(x, tau[x]) for x in range(n)})
A = nx.to_numpy_array(G, nodelist=range(n), dtype=np.int64)

def rooted_trees(maxn):
    """trees[k] = list of canonical rooted trees on k vertices (tuple of child trees, sorted)."""
    trees = {1: [()]}
    for k in range(2, maxn + 1):
        out = set()
        # a rooted tree on k vertices = root + multiset of subtrees with sizes summing to k-1
        def parts(rem, maxsize, maxidx):
            if rem == 0:
                yield ()
                return
            for s in range(min(rem, maxsize), 0, -1):
                lst = trees[s]
                top = maxidx if s == maxsize else len(lst) - 1
                for i in range(top, -1, -1):
                    for rest in parts(rem - s, s, i):
                        yield ((s, i),) + rest
        for p in parts(k - 1, k - 1, len(trees[k - 1]) - 1 if k - 1 in trees else 0):
            out.add(p)
        trees[k] = sorted(out)
    return trees

for P in (2147483647, 2147483629):
    trees = rooted_trees(tmax)
    vec = {}
    basis = {}   # pivot col -> row (orbit coords), reduced
    def insert(v):
        v = v.copy()
        for c in range(len(orb)):
            if v[c] == 0: continue
            if c in basis:
                v = (v - v[c] * basis[c]) % P
            else:
                inv = pow(int(v[c]), P - 2, P)
                v = (v * inv) % P
                basis[c] = v
                return True
        return False
    out = []
    for k in range(1, tmax + 1):
        for i, t in enumerate(trees[k]):
            h = np.ones(n, dtype=np.int64)
            for (s, j) in t:
                h = (h * ((A @ vec[(s, j)]) % P)) % P
            vec[(k, i)] = h
            insert(h[orb] % P)
        out.append((k, len(trees[k]), len(basis)))
        if len(basis) == len(orb):
            break
    print("prime", P, "orbits", len(orb), "(size, #rooted trees, cumulative rank):", out,
          "=> t_T =", out[-1][0] if len(basis) == len(orb) else f"> {tmax}")
