#!/usr/bin/env python3
"""Round 88 MOSTBLIND: design helper (scripts only; nothing here is a result).

A design is: n, tau, twist Q (set of pair-rep blocks), designed matching blocks (with one forced edge),
all other pair-pair blocks forced to be non-matchings, and designed card maps (hole u, permutation f
with f[u] = u, meaning K.Adj(x, y) <-> G.Adj(f x, f y) for x, y != u).  Uses the union-find System of
r85/blindloop/bl.py.  A seeded draw colours the free edge classes; it is kept when H1 (rank mod p) and
the degree window hold.  Every witness is re-checked by check_mb.py (separately written)."""
import sys, os, random, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'r85', 'blindloop'))
from bl import System
P = 1000003

def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0
    if not rows: return 0
    for c in range(len(rows[0])):
        p = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if p is None: continue
        rows[rk], rows[p] = rows[p], rows[rk]; iv = pow(rows[rk][c], P - 2, P)
        for i in range(rk + 1, len(rows)):
            if rows[i][c] % P:
                f = rows[i][c] * iv % P
                rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def h1_defect(n, tau, adj):
    orbs = sorted({min(v, tau[v]) for v in range(n)})
    rows = []; w = [1] * n
    for _ in range(len(orbs) + 1):
        rows.append([w[o] % P for o in orbs])
        w = [sum(w[q] for q in range(n) if adj[p][q]) % P for p in range(n)]
    deg = [sum(r) for r in adj]
    for d in set(deg): rows.append([int(deg[o] == d) for o in orbs])
    return len(orbs) - rank_mod(rows)

class Design:
    def __init__(s, names, pairs, Q):
        """names: list of vertex names; pairs: list of (x, tau x) names; Q: list of (name, name) blocks."""
        s.names = list(names); s.ix = {v: i for i, v in enumerate(s.names)}; s.n = len(names)
        s.tau = list(range(s.n))
        for x, y in pairs:
            s.tau[s.ix[x]], s.tau[s.ix[y]] = s.ix[y], s.ix[x]
        s.rep = [min(v, s.tau[v]) for v in range(s.n)]
        s.Q = [tuple(sorted((s.rep[s.ix[x]], s.rep[s.ix[y]]))) for x, y in Q]
        s.S = System(s.n, s.tau, Q=s.Q, names=s.names)
        s.fixed = {}; s.match = set()
    def perm(s, swaps=(), cycles=()):
        p = list(range(s.n))
        for x, y in swaps: p[s.ix[x]], p[s.ix[y]] = s.ix[y], s.ix[x]
        for c in cycles:
            for i, v in enumerate(c): p[s.ix[v]] = s.ix[c[(i + 1) % len(c)]]
        assert sorted(p) == list(range(s.n)); return p
    def comp(s, *ps):
        """comp(p1, p2, ...)[v] = p1[p2[...[v]]]"""
        out = list(range(s.n))
        for p in reversed(ps): out = [p[v] for v in out]
        return out
    def switch(s, pairnames):
        """pi_X: swap inside the pairs of the named vertices"""
        p = list(range(s.n))
        for x in pairnames:
            i = s.ix[x]; p[i], p[s.tau[i]] = s.tau[i], i
        return p
    def edge(s, x, y, val=1):
        s.fixed[(s.ix[x], s.ix[y])] = val
    def matching(s, x, y):
        """block of x, y is the matching containing the edge x y"""
        i, j = s.ix[x], s.ix[y]
        s.S.matching(i, j); s.fixed[(i, j)] = 1; s.match.add(frozenset((s.rep[i], s.rep[j])))
    def close_nonmatching(s):
        reps = [v for v in range(s.n) if v < s.tau[v]]
        for i, j in itertools.combinations(reps, 2):
            if frozenset((i, j)) not in s.match:
                s.S.eq((i, j), (i, s.tau[j]))
    def hole(s, u, f):
        s.S.hole(s.ix[u], f)
    def conj(s, f):
        t = s.tau; return [t[f[t[v]]] for v in range(s.n)]
    def search(s, seeds, out=None, window=True, verbose=True):
        if verbose: print('consistent:', s.S.ok, ' n =', s.n, ' free classes =', len(s.S.classes()))
        if not s.S.ok: return None
        best = None
        for seed in range(seeds):
            rng = random.Random(seed)
            E = s.S.colour(rng, fixed=s.fixed)
            if E is None:
                print('forced edges inconsistent'); return None
            adj = [[int(frozenset((x, y)) in E) for y in range(s.n)] for x in range(s.n)]
            deg = [sum(r) for r in adj]
            d = h1_defect(s.n, s.tau, adj)
            if best is None or d < best[0]: best = (d, seed)
            if d == 0 and (not window or (min(deg) >= 2 and max(deg) <= s.n - 3)):
                txt = (f"n {s.n}\ntau {' '.join(map(str, s.tau))}\n"
                       f"Q {' '.join(f'{a}-{b}' for a, b in s.Q)}\n"
                       f"names {' '.join(s.names)}\n"
                       f"edges {' '.join(f'{x}-{y}' for x in range(s.n) for y in range(x + 1, s.n) if adj[x][y])}\n")
                if verbose: print('H1 (mod p) and degree window at seed', seed)
                if out: open(out, 'w').write(txt); print('written', out)
                return txt
        if verbose: print('no H1 draw; least defect', best)
        return None
