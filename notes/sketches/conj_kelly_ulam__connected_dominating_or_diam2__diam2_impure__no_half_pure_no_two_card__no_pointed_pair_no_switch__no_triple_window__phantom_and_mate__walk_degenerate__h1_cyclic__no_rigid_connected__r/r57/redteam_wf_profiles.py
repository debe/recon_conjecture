#!/usr/bin/env python3
"""Round 57 red team: is each known D2 & H1 & notWD profile inside the wd_frac family WF?

Independent re-implementation (does not import profile_lib).  Literal Lean encoding on Fin n:
  rep v = min v (tau v); M = fromRel (i < tau i, j < tau j, G.Adj i j xor G.Adj i (tau j));
  B_ab = [a~b] - [a~tau b] on reps (diagonal -[a~tau a]); B^Q negates entries on Q;
  TW G tau Q = G xor (fromEdgeSet Q).comap rep;
  FracRel at v = exists doubly stochastic X on Fin n minus v with A_{G-v} X = X A_{TW-v}.
WF(tau) : every Q in E(M) with the full diagonal tie and FracRel at every v is a cut of M.
Tie and FracRel are invariant under Q -> Q xor cut (diagonal similarity; the cut-switch maps the
card at v to the card at v or tau v, and G - v = G - tau v), so one Q per class of E(M) modulo the
cut space (subsets of non-tree edges of a spanning forest of M) is tested; the invariance is also
re-checked numerically on random cut shifts.
FracRel is decided twice: colour refinement on the disjoint union (Tinhofer 1986 /
Ramana-Scheinerman-Ullman 1994 equivalence; UNVERIFIED in this repo) and the literal LP (scipy HiGHS).
Usage: PYTHONPATH=tools/search python3 redteam_wf_profiles.py   (from the repository root)
"""
import itertools, os, random, runpy, sys, io, contextlib
import numpy as np
import networkx as nx
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))


def analyse(name, n, adjm, tau, lp_all=True):
    A = np.array(adjm, dtype=np.int64)
    assert (A == A.T).all() and not A.diagonal().any()
    assert all(tau[tau[v]] == v for v in range(n))
    assert all(A[tau[p], tau[q]] == A[p, q] for p in range(n) for q in range(n))
    G = nx.from_numpy_array(A)
    Gc = nx.complement(G)
    print(f"== {name}: n = {n}, edges = {int(A.sum()) // 2}")
    print("   G, Gc connected:", nx.is_connected(G), nx.is_connected(Gc),
          "; diam G =", nx.diameter(G), "; diam Gc =", nx.diameter(Gc))
    # H1 (rank form, exact over Q via sympy-free fraction elimination)
    from fractions import Fraction
    deg = A.sum(1)
    vecs = []
    w = np.ones(n, dtype=object)
    for _ in range(n + 1):
        vecs.append([Fraction(int(x)) for x in w]); w = A.astype(object).dot(w)
    for d in sorted(set(deg.tolist())):
        vecs.append([Fraction(int(deg[p] == d)) for p in range(n)])
    rows = [r[:] for r in vecs]; rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][col] != 0:
                f = rows[r][col] / rows[rk][col]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
        rk += 1
    norb = len({frozenset((v, tau[v])) for v in range(n)})
    print("   H1 rank", rk, "of", norb, "orbits:", rk == norb)
    reps = [v for v in range(n) if v < tau[v]]
    N = len(reps); ri = {r: i for i, r in enumerate(reps)}
    medges = [(i, j) for i, j in itertools.combinations(reps, 2) if A[i, j] != A[i, tau[j]]]
    B = np.zeros((N, N), dtype=np.int64)
    for a in reps:
        for b in reps:
            B[ri[a], ri[b]] = (A[a, b] if a != b else 0) - A[a, tau[b]]
    # spanning forest, non-tree edges
    parent = {r: r for r in reps}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    nontree = []
    for (p, q) in medges:
        a, b = find(p), find(q)
        if a == b: nontree.append((p, q))
        else: parent[a] = b
    M = nx.Graph(); M.add_nodes_from(reps); M.add_edges_from(medges)
    print(f"   reps = {N}, |E(M)| = {len(medges)}, components(M) = {nx.number_connected_components(M)},"
          f" cycle rank = {len(nontree)}, non-zero classes = {2 ** len(nontree) - 1}")

    def is_cut(Q):
        lab = {}
        for r0 in reps:
            if r0 in lab: continue
            lab[r0] = 0; st = [r0]
            while st:
                p = st.pop()
                for q in M[p]:
                    t = lab[p] ^ (frozenset((p, q)) in Q)
                    if q not in lab: lab[q] = t; st.append(q)
                    elif lab[q] != t: return False
        return True

    def BQ(Q):
        X = B.copy()
        for e in Q:
            p, q = tuple(e)
            X[ri[p], ri[q]] *= -1; X[ri[q], ri[p]] *= -1
        return X

    PR = 1000003
    def tie_mod(Q):
        X = BQ(Q) % PR; P0 = np.eye(N, dtype=np.int64); P1 = np.eye(N, dtype=np.int64); B0 = B % PR
        for _ in range(2 * N + 2):
            P0 = P0.dot(B0) % PR; P1 = P1.dot(X) % PR
            if (np.diag(P0) != np.diag(P1)).any(): return False
        return True

    def tie_exact(Q):
        if not tie_mod(Q): return False
        X = BQ(Q); P0 = np.eye(N, dtype=object); P1 = np.eye(N, dtype=object)
        B0 = B.astype(object); B1 = X.astype(object)
        for _ in range(2 * N + 2):
            P0 = P0.dot(B0); P1 = P1.dot(B1)
            if any(P0[i, i] != P1[i, i] for i in range(N)): return False
        return True

    def twist(Q):
        K = A.copy()
        rep = [min(v, tau[v]) for v in range(n)]
        for x in range(n):
            for y in range(n):
                if rep[x] != rep[y] and frozenset((rep[x], rep[y])) in Q:
                    K[x, y] = 1 - K[x, y]
        return K

    def cr_equal(A1, A2):
        m = len(A1); U = np.zeros((2 * m, 2 * m), dtype=np.int64)
        U[:m, :m] = A1; U[m:, m:] = A2
        nb = [np.nonzero(U[u])[0].tolist() for u in range(2 * m)]
        col = [0] * (2 * m)
        while True:
            sig = [(col[u], tuple(sorted(col[w] for w in nb[u]))) for u in range(2 * m)]
            keys = {s: i for i, s in enumerate(sorted(set(sig)))}
            new = [keys[s] for s in sig]
            if len(set(new)) == len(set(col)): break
            col = new
        from collections import Counter
        return Counter(col[:m]) == Counter(col[m:])

    def lp_frac(A1, A2):
        m = len(A1); nv = m * m
        idx = lambda a, b: a * m + b
        rows, rhs = [], []
        for a in range(m):
            r = np.zeros(nv); r[[idx(a, b) for b in range(m)]] = 1; rows.append(r); rhs.append(1)
        for b in range(m):
            r = np.zeros(nv); r[[idx(a, b) for a in range(m)]] = 1; rows.append(r); rhs.append(1)
        for a in range(m):
            for c in range(m):
                r = np.zeros(nv)   # (A1 X)_ac - (X A2)_ac = sum_b A1[a,b] X[b,c] - sum_b X[a,b] A2[b,c]
                for b in range(m):
                    if A1[a, b]: r[idx(b, c)] += 1
                    if A2[b, c]: r[idx(a, b)] -= 1
                rows.append(r); rhs.append(0)
        res = linprog(np.zeros(nv), A_eq=np.array(rows), b_eq=np.array(rhs), bounds=(0, None), method="highs")
        return res.status == 0

    def card(Mx, v):
        keep = [x for x in range(n) if x != v]
        return Mx[np.ix_(keep, keep)]

    # tie filter: modular batch, then exact
    tied = []
    for r in range(1, len(nontree) + 1):
        for S in itertools.combinations(nontree, r):
            Q = {frozenset(e) for e in S}
            if tie_exact(Q):
                assert not is_cut(Q)
                tied.append(Q)
    print(f"   non-cut classes with the full diagonal tie: {len(tied)}  => notWD (for this tau): {len(tied) > 0}")
    survivors = 0
    for Q in tied:
        K = twist(Q)
        sep_cr = [v for v in range(n) if not cr_equal(card(A, v), card(K, v))]
        line = f"   Q = {sorted(tuple(sorted(e)) for e in Q)}: CR-separated cards {len(sep_cr)} of {n}"
        if lp_all:
            sep_lp = [v for v in range(n) if not lp_frac(card(A, v), card(K, v))]
            line += f"; LP-infeasible cards {len(sep_lp)} (same set as CR: {sep_lp == sep_cr})"
        print(line)
        if not sep_cr: survivors += 1
    # invariance sanity: shift each tied Q by random cuts
    rnd = random.Random(1)
    ok = True
    for Q in tied[:3]:
        for _ in range(2):
            Sset = {r for r in reps if rnd.random() < 0.5}
            C = {frozenset((p, q)) for (p, q) in medges if (p in Sset) != (q in Sset)}
            Q2 = Q ^ C
            K1, K2 = twist(Q), twist(Q2)
            s1 = sorted(v for v in range(n) if not cr_equal(card(A, v), card(K1, v)))
            s2 = sorted(v for v in range(n) if not cr_equal(card(A, v), card(K2, v)))
            ok &= tie_exact(Q2) and len(s1) == len(s2) and (len(s1) > 0) == (len(s2) > 0)
    print("   invariance under cut shifts (tie and separation):", ok)
    print(f"   RESULT {name}: tied non-cut classes surviving every card's fractional test = {survivors}"
          f"  => in WF via this tau: {survivors == 0}")
    return survivors


def w6():
    path = os.path.join(HERE, "cardsign", "witness_w6.py")
    with contextlib.redirect_stdout(io.StringIO()):
        g = runpy.run_path(path)
    n, tau, E = g["n"], g["tau"], g["E"]
    adjm = [[int(frozenset((p, q)) in E) for q in range(n)] for p in range(n)]
    return analyse("W6 (cardsign/witness_w6.py, n = 30)", n, adjm, tau)


def w2():
    G = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
    n = G.number_of_nodes()
    tau = [x ^ 1 if x < 16 else x for x in range(n)]
    adjm = nx.to_numpy_array(G, nodelist=range(n), dtype=int).tolist()
    return analyse("W2 (signedspec Hadamard K44, n = 19, graph6 R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO)", n, adjm, tau)


if __name__ == "__main__":
    w2()
    w6()


def aut_involutions(n, adjm, limit=10000):
    """All automorphisms (capped) of the graph; returns the involutions (incl. identity) found."""
    from networkx.algorithms.isomorphism import GraphMatcher
    G = nx.from_numpy_array(np.array(adjm))
    out, cnt = [], 0
    for m in GraphMatcher(G, G).isomorphisms_iter():
        cnt += 1
        p = [m[v] for v in range(n)]
        if all(p[p[v]] == v for v in range(n)): out.append(p)
        if cnt >= limit: break
    return cnt, out


def extra_checks():
    with contextlib.redirect_stdout(io.StringIO()):
        g = runpy.run_path(os.path.join(HERE, "cardsign", "witness_w6.py"))
    n6, tau6, E6 = g["n"], g["tau"], g["E"]
    adj6 = [[int(frozenset((p, q)) in E6) for q in range(n6)] for p in range(n6)]
    G2 = nx.from_graph6_bytes(b"R?Ku]YiTTIJOe[XkQuBR_ooB?~@eEO")
    adj2 = nx.to_numpy_array(G2, nodelist=range(19), dtype=int).tolist()
    for name, n, adjm in (("W2", 19, adj2), ("W6", n6, adj6)):
        cnt, inv = aut_involutions(n, adjm)
        print(f"   {name}: |Aut| = {cnt}; involutions incl. id = {len(inv)}:",
              [tuple(v for v in range(n) if p[v] != v) for p in inv])


if __name__ == "__main__":
    extra_checks()
