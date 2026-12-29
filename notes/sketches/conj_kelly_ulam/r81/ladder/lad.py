#!/usr/bin/env python3
"""Round 81, line LADDER: library for the first evaluator (evidence only, never a result).

mates(A, t): all traces nu != N(t) such that the re-attachment K = (G - t; nu) has
  - G's profile at t (closed-walk numbers and walk numbers, lengths 0..n), and
  - the same multiset of profiles off t.
By r78 `wholeMove_iff_apex` this is the list of WholeMove re-attachments at t (profile ties for
lengths 0..n imply all lengths by Cayley-Hamilton; derived, not compiled here).
Enumeration: the profile contains the degree, so the number of trace vertices in each
card-degree class is forced; we enumerate the product of the per-class choices.
Exact integers (Python ints); a modular prefilter only discards."""
import itertools, math
import numpy as np
import networkx as nx

P = 268435399  # prime < 2^28

def adj_of(G):
    n = G.number_of_nodes()
    return np.array([[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)], dtype=np.int64)

def profiles_mod(A):
    n = A.shape[0]
    M = np.eye(n, dtype=np.int64)
    out = []
    for _ in range(n + 1):
        out.append(np.stack([np.diagonal(M), M.sum(axis=1) % P], axis=1))
        M = (M @ A) % P
    return np.stack(out, axis=1).reshape(n, -1)

def profiles_exact(A):
    n = A.shape[0]
    Ao = A.astype(object)
    M = np.eye(n, dtype=object)
    prof = [[] for _ in range(n)]
    for _ in range(n + 1):
        d = M.diagonal(); s = M.sum(axis=1)
        for v in range(n):
            prof[v].append((int(d[v]), int(s[v])))
        M = M.dot(Ao)
    return [tuple(p) for p in prof]

def trace_candidates(A, t, limit=5_000_000):
    """All nu (as tuples) of size deg t with the degree multiset of G off t; None if too many."""
    n = A.shape[0]
    others = [v for v in range(n) if v != t]
    deg = A.sum(axis=1)
    degB = deg - A[t]
    classes = {}
    for v in others:
        classes.setdefault(int(degB[v]), []).append(v)
    target = {}
    for v in others:
        target[int(deg[v])] = target.get(int(deg[v]), 0) + 1
    lo = min(classes); hi = max(classes) + 1
    x = {lo - 1: 0}
    for j in range(lo, hi + 1):
        c = len(classes.get(j, []))
        x[j] = c + x[j - 1] - target.get(j, 0)
        if x[j] < 0 or x[j] > c:
            return []
    if x[hi] != 0 or sum(x.values()) != int(deg[t]):
        return []
    total = 1
    for j in classes:
        total *= math.comb(len(classes[j]), x[j])
    if total > limit:
        return None
    parts = [itertools.combinations(classes[j], x[j]) for j in sorted(classes)]
    return (tuple(sorted(sum(p, ()))) for p in itertools.product(*parts)), total

def mates(A, t):
    n = A.shape[0]
    others = [v for v in range(n) if v != t]
    N = tuple(v for v in others if A[t, v])
    B = A.copy(); B[t, :] = 0; B[:, t] = 0
    PG = profiles_mod(A)
    tgt_t = tuple(PG[t]); tgt_rows = sorted(map(tuple, PG[others].tolist()))
    PGx = None
    res = trace_candidates(A, t)
    if res is None:
        return None, None
    if res == []:
        return [], 0
    gen, total = res
    out = []
    for nu in gen:
        if nu == N:
            continue
        K = B.copy()
        K[t, list(nu)] = 1; K[list(nu), t] = 1
        PK = profiles_mod(K)
        if tuple(PK[t]) != tgt_t or sorted(map(tuple, PK[others].tolist())) != tgt_rows:
            continue
        if PGx is None:
            PGx = profiles_exact(A)
        PKx = profiles_exact(K)
        if PKx[t] != PGx[t] or sorted(PKx[v] for v in others) != sorted(PGx[v] for v in others):
            continue
        out.append(nu)
    return out, total

def reattach(A, t, nu):
    K = A.copy(); K[t, :] = 0; K[:, t] = 0
    K[t, list(nu)] = 1; K[list(nu), t] = 1
    return K

def delete(A, v):
    idx = [i for i in range(A.shape[0]) if i != v]
    return A[np.ix_(idx, idx)]
