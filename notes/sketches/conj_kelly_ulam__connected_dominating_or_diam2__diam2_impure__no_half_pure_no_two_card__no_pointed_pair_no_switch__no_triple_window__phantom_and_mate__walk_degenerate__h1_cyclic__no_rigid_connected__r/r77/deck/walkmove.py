#!/usr/bin/env python3
"""Sanity check of the encoding of WalkMove (r77 DECK).  Exact integer arithmetic on truncated
series; the identity is between rational functions with denominator det(I - xA)^3, so agreement
of the first 4n+5 coefficients is exact agreement.
usage: walkmove.py P4 | walkmove.py A | walkmove.py g6 <graph6>   (A = C19^5 - v)"""
import sys
import networkx as nx

def series(A, L):
    n = len(A)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for _ in range(L + 1):
        out.append(P)
        P = [[sum(P[i][k] * A[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return out  # out[k][i][j] = (A^k)_{ij}

def mul(a, b, L):
    c = [0] * (L + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(L + 1 - i):
                c[i + j] += x * b[j]
    return c

def sub(a, b): return [x - y for x, y in zip(a, b)]

def main():
    if sys.argv[1] == 'P4':
        G = nx.path_graph(4)
    elif sys.argv[1] == 'A':
        G = nx.circulant_graph(19, [1, 2, 3, 4, 5])
        G.remove_node(0)
        G = nx.convert_node_labels_to_integers(G)
    else:
        G = nx.from_graph6_bytes(sys.argv[2].encode())
    n = G.number_of_nodes()
    A = [[int(G.has_edge(i, j)) for j in range(n)] for i in range(n)]
    L = 4 * n + 5
    S = series(A, L)
    R = lambda x, y: [S[k][x][y] for k in range(L + 1)]
    N = lambda x: [sum(S[k][x]) for k in range(L + 1)]
    deg = [sum(r) for r in A]
    def walkmove(t, w, y):
        d = sub(N(y), N(w))
        lhs = [2 * c for c in mul(mul(R(w, t), N(t), L), d, L)]
        rhs = sub(mul(mul(N(t), N(t), L), sub(R(y, y), R(w, w)), L), mul(mul(d, d, L), R(t, t), L))
        return lhs == rhs
    free = []
    for t in range(n):
        mv = [(w, y) for w in range(n) for y in range(n)
              if w != t and y != t and deg[y] != deg[w] and walkmove(t, w, y)]
        rule = sum(1 for w in range(n) for y in range(n)
                   if w != t and y != t and deg[y] - deg[w] == 1 - 2 * A[w][t])
        print(f"t={t} deg={deg[t]} degree-rule pairs={rule} WalkMove pairs={len(mv)} {mv[:6]}")
        if not mv: free.append(t)
    print("n =", n, "vertices with no degree-changing WalkMove:", free)

main()
