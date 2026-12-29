#!/usr/bin/env python3
"""Round 81 LADDER, second evaluator (written separately from lad.py; shares no code with it,
does not use numpy, networkx or tools/search).  Evidence only.

usage: verify2.py <file.g6> <index> <v>
For S = graph <index> of the file and G = S - v, for EVERY t != v:
  (a) K_t := S - t, with the vertex v of K_t renamed t, agrees with G off t          [direct]
  (b) charpoly(G) = charpoly(K_t), charpoly(co-G) = charpoly(co-K_t)                  [exact, Bareiss-free
      Faddeev-LeVerrier over Fraction]  and the multisets over w != t of the pairs
      (charpoly(G - w), charpoly(co-(G - w))) and the same for K_t agree.
      With G - t = K_t - t this is equivalent to: equal profile at t and equal multisets of
      profiles off t (closed-walk series R_ww = phi(G-w)/phi(G), walk series from the complement;
      Godsil-McKay 1981).
  (c) K_t is not isomorphic to G: no automorphism of S maps v to t (backtracking search; an
      isomorphism G -> K_t extends to S because the deleted vertex is the one joined to all
      vertices of minimum degree).
Prints one line per t and a summary."""
import sys
from fractions import Fraction

def g6(s):
    b = [ord(c) - 63 for c in s.strip()]
    n = b[0]; bits = []
    for x in b[1:]:
        bits += [(x >> k) & 1 for k in range(5, -1, -1)]
    A = [[0] * n for _ in range(n)]
    p = 0
    for j in range(1, n):
        for i in range(j):
            A[i][j] = A[j][i] = bits[p]; p += 1
    return A

def minor(A, drop):
    keep = [i for i in range(len(A)) if i not in drop]
    return [[A[i][j] for j in keep] for i in keep]

def comp(A):
    n = len(A)
    return [[0 if i == j else 1 - A[i][j] for j in range(n)] for i in range(n)]

def charpoly(A):
    """Faddeev-LeVerrier, exact; returns the integer coefficient tuple."""
    n = len(A)
    M = [[0] * n for _ in range(n)]
    c = [1]
    for k in range(1, n + 1):
        # M <- A*M + c_{k-1} I
        AM = [[sum(A[i][l] * M[l][j] for l in range(n) if A[i][l]) for j in range(n)] for i in range(n)]
        for i in range(n):
            AM[i][i] += c[-1]
        M = AM
        tr = sum(sum(A[i][l] * M[l][i] for l in range(n) if A[i][l]) for i in range(n))
        ck = Fraction(-tr, k)
        assert ck.denominator == 1
        c.append(int(ck))
    return tuple(c)

def gen_pair(A):
    return (charpoly(A), charpoly(comp(A)))

def has_aut(A, v, t):
    """Is there an automorphism of A with v -> t?  Plain backtracking on a BFS-like order."""
    n = len(A)
    nb = [sum(r) for r in A]
    order = [v]; seen = {v}
    while len(order) < n:       # next: the unplaced vertex with most placed neighbours
        best = max((u for u in range(n) if u not in seen),
                   key=lambda u: sum(A[u][w] for w in order))
        order.append(best); seen.add(best)
    img = {}; used = set()
    def rec(i):
        if i == n:
            return True
        u = order[i]
        cands = [t] if i == 0 else range(n)
        for x in cands:
            if x in used or nb[x] != nb[u]:
                continue
            if all(A[u][order[j]] == A[x][img[order[j]]] for j in range(i)):
                img[u] = x; used.add(x)
                if rec(i + 1):
                    return True
                del img[u]; used.discard(x)
        return False
    return rec(0)

def main():
    S = g6(open(sys.argv[1]).read().split()[int(sys.argv[2])])
    v = int(sys.argv[3]); N = len(S)
    G = minor(S, {v})
    names_G = [i for i in range(N) if i != v]          # G position -> S vertex
    pG = gen_pair(G)
    cache = {}
    def cardpair(drop):                                 # drop: frozenset of S vertices, size 2
        if drop not in cache:
            cache[drop] = gen_pair(minor(S, drop))
        return cache[drop]
    ok = True; nontame = 0
    for t in range(N):
        if t == v: continue
        K = minor(S, {t})
        names_K = [i for i in range(N) if i != t]
        # rename: K's vertex v plays t.  Check agreement with G off t.
        ren = lambda x: t if x == v else x
        a = all(G[names_G.index(x)][names_G.index(y)] == K[names_K.index(x)][names_K.index(y)]
                for x in range(N) for y in range(N) if x not in (v, t) and y not in (v, t))
        pK = gen_pair(K)
        b0 = (pG == pK)
        msG = sorted(cardpair(frozenset({v, w})) for w in range(N) if w not in (v, t))
        msK = sorted(cardpair(frozenset({t, w})) for w in range(N) if w not in (v, t))
        b1 = (msG == msK)
        c = not has_aut(S, v, t)
        nb_t_G = sorted(x for x in range(N) if x not in (v, t) and S[t][x])
        nb_t_K = sorted(x for x in range(N) if x not in (v, t) and S[v][x])
        print(f"t={t}: off-t agreement={a} trace changes={nb_t_G != nb_t_K} gen-cospectral={b0} "
              f"card-pair multisets equal={b1} no automorphism v->t={c}")
        ok = ok and a and b0 and b1
        if a and b0 and b1 and c and nb_t_G != nb_t_K: nontame += 1
    print(f"S index {sys.argv[2]}, v={v}: ties hold at every t: {ok}; "
          f"vertices t with a non-isomorphic mate: {nontame} of {N-1}")

main()
