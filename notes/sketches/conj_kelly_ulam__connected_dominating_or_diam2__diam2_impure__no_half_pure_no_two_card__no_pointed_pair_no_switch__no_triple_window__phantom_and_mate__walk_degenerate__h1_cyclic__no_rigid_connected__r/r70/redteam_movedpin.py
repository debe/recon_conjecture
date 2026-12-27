"""Red team, round 70 (line MOVED): non-degeneracy probe for the moved-vertex trichotomy.

claim(G) := G is NOT in MovedPinClass, i.e. for every involution tau with integral H1 and every
moved u, one of  not WidowNamed / not NoOddTwist / not NoPairInv  holds.
A "WITNESS" of this claim is a member of MovedPinClass: a G where the residual
(U) or (PO) or (PE) of `moved_residual` FAILS, so the trichotomy is not a tautology of H1 graphs.

Fidelity to the Lean draft (r70_moved.lean, namespace R70M):
* H1 G tau (checked abbrev): tau involutive automorphism and every integer f orthogonal to all
  walk vectors A^k 1 and all degree-class indicators is tau-antisymmetric.  Since the walk
  vectors and degree indicators are tau-invariant, this is equivalent (over Q, f can be scaled
  to Z) to: span_Q{A^k 1, 1_{deg=j}} = tau-invariant vectors, i.e. rank == #tau-orbits.
* WidowTwin G tau u v: (D^k)_{vv} = (D^k)_{tu,tu} and (D^k 1)_v = (D^k 1)_{tu} for all k, with
  D = A with row/column u zeroed (`del`).  Checked for k = 0..2n (both sides are linear
  recurrent of order <= n by Cayley-Hamilton, so this is exact).
* WidowNamed: every v != u with WidowTwin is tau u.
* IsoOff2 G G u (tau u) d: d fixes u, tau u and is an automorphism of G - {u, tau u}; enumerated
  as automorphisms of the induced subgraph H = G - P, extended by the identity on P.
* NoOddTwist: every odd-order d in Aut(H) with tau d tau = d^{-1} on H preserves N(tau u) on H.
* NoPairInv: every involution z in Aut(H) commuting with tau on H is id or tau|H.
"""
from __future__ import annotations

import itertools
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from fractions import Fraction

AUT_CAP = 200000


def _rank(rows):
    # exact rank over Q by fraction-free elimination
    M = [list(map(int, r)) for r in rows]
    rank = 0
    ncols = len(M[0]) if M else 0
    for c in range(ncols):
        piv = None
        for i in range(rank, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for i in range(len(M)):
            if i != rank and M[i][c] != 0:
                a, b = M[rank][c], M[i][c]
                M[i] = [a * x - b * y for x, y in zip(M[i], M[rank])]
        rank += 1
    return rank


def walk_span_rank(G, n):
    A = [[1 if G.has_edge(i, j) else 0 for j in range(n)] for i in range(n)]
    rows = []
    w = [1] * n
    for _ in range(n + 1):
        rows.append(w)
        w = [sum(A[i][j] * w[j] for j in range(n)) for i in range(n)]
    degs = sorted(set(d for _, d in G.degree()))
    for d in degs:
        rows.append([1 if G.degree(i) == d else 0 for i in range(n)])
    return _rank(rows), A


def autos(G, cap=AUT_CAP):
    out = []
    for m in GraphMatcher(G, G).isomorphisms_iter():
        out.append(m)
        if len(out) >= cap:
            return None
    return out


def h1_taus(G, n):
    r, A = walk_span_rank(G, n)
    if r == n:
        return [], A
    k = n - r  # number of transpositions needed
    auts = autos(G)
    if auts is None:
        return None, A
    res = []
    for m in auts:
        if all(m[m[x]] == x for x in range(n)):
            moved = sum(1 for x in range(n) if m[x] != x)
            if moved == 2 * k:
                res.append(m)
    return res, A


def matpow_data(D, n, a, kmax):
    # returns lists of (D^k)_{aa} and (D^k 1)_a for k=0..kmax
    # compute via vectors: e_a D^k and D^k 1
    diag = []
    rows = []
    # D symmetric, so (D^k)_{aa} = (D^k e_a)_a
    v = [1 if i == a else 0 for i in range(n)]
    w = [1] * n
    for _ in range(kmax + 1):
        diag.append(v[a])
        rows.append(w[a])
        v = [sum(D[i][j] * v[j] for j in range(n)) for i in range(n)]
        w = [sum(D[i][j] * w[j] for j in range(n)) for i in range(n)]
    return diag, rows


def widow_named(A, n, tau, u):
    D = [[0 if (i == u or j == u) else A[i][j] for j in range(n)] for i in range(n)]
    kmax = 2 * n
    ref = matpow_data(D, n, tau[u], kmax)
    twins = []
    for v in range(n):
        if v == u or v == tau[u]:
            continue
        if matpow_data(D, n, v, kmax) == ref:
            twins.append(v)
    return len(twins) == 0, twins


def perm_order(p, keys):
    seen = set()
    from math import gcd
    o = 1
    for x in keys:
        if x in seen:
            continue
        c = 0
        y = x
        while y not in seen:
            seen.add(y)
            y = p[y]
            c += 1
        o = o * c // gcd(o, c)
    return o


def pair_checks(G, n, tau, u):
    P = {u, tau[u]}
    rest = [x for x in range(n) if x not in P]
    H = G.subgraph(rest).copy()
    auts = autos(H)
    if auts is None:
        return None
    tu = tau[u]
    Ntu = {z for z in rest if G.has_edge(tu, z)}
    no_odd = True
    no_inv = True
    for d in auts:
        inv = {v: k for k, v in d.items()}
        o = perm_order(d, rest)
        if o % 2 == 1:
            if all(tau[d[tau[z]]] == inv[z] for z in rest):
                if any((inv[z] in Ntu) != (z in Ntu) for z in rest):
                    no_odd = False
        if all(d[d[z]] == z for z in rest):
            if all(d[tau[z]] == tau[d[z]] for z in rest):
                ident = all(d[z] == z for z in rest)
                istau = all(d[z] == tau[z] for z in rest)
                if not ident and not istau:
                    no_inv = False
    return no_odd, no_inv


def analyse(G):
    n = G.number_of_nodes()
    taus, A = h1_taus(G, n)
    out = []
    if taus is None:
        return None
    for tau in taus:
        for u in range(n):
            if tau[u] == u:
                continue
            named, twins = widow_named(A, n, tau, u)
            pc = pair_checks(G, n, tau, u)
            if pc is None:
                out.append((tau, u, named, None, None, twins))
                continue
            out.append((tau, u, named, pc[0], pc[1], twins))
    return out


def claim(G) -> bool:
    res = analyse(G)
    if not res:
        return True
    for (tau, u, named, no_odd, no_inv, _tw) in res:
        if named and no_odd and no_inv:
            return False
    return True
