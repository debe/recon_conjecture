"""Red-team probes for r35 triage (sketch tooling, not results).

claim(G) is True when G is NOT a witness. Mode chosen by env R35_MODE:
  onepartial : witness = G, x, y non-twin, p filling G-x -> G-y, with OnePartialMap G x y p
               (ideas_r35_3.lean, def OnePartialMap / CardPerm). Tests vacuity of i3 Obligation 1.
  smallorbit : witness = G, x, y non-twin, hole-swapping alpha in Aut(J) (J = G-{x,y}) with
               alpha C = A, and |Aut(J)-orbit of C| == 3 (ideas_r35_4.lean SmallOrbitGluing,
               orbit-3 branch; orbit <= 2 forces K = G). Tests whether the nontrivial branch is
               inhabited at all (no N hypothesis is encoded).
Fidelity: adjacency, CardPerm, OnePartialMap, JAut and Tr are transcribed literally on
vertex labels 0..n-1. N's hypotheses are NOT encoded.
"""
import os, itertools

MODE = os.environ.get("R35_MODE", "onepartial")

def _adj(G):
    nodes = sorted(G.nodes())
    idx = {v: i for i, v in enumerate(nodes)}
    A = [[False]*len(nodes) for _ in nodes]
    for u, v in G.edges():
        A[idx[u]][idx[v]] = A[idx[v]][idx[u]] = True
    return len(nodes), A

def _isos(A, src, dst):
    """bijections src -> dst (lists) preserving adjacency; yields dict."""
    for img in itertools.permutations(dst):
        m = dict(zip(src, img))
        if all(A[m[u]][m[v]] == A[u][v] for i, u in enumerate(src) for v in src[i+1:]):
            yield m

def _nontwin(n, A, x, y):
    return any(A[x][w] != A[y][w] for w in range(n) if w not in (x, y))

def _onepartial(n, A, x, y, p):
    a = [u for u in range(n) if p[u] == x][0]
    rest = [u for u in range(n) if u != x]
    for b in rest:
        for c in rest:
            src = [u for u in rest if u != b]
            dst = [u for u in rest if u != c]
            for m in _isos(A, src, dst):
                if b == c and all(m[u] == u for u in src):
                    continue
                if b == a and c == y and all(m[u] == p[u] for u in src):
                    continue
                if b == y and c == a and all(p[m[u]] == u for u in src):
                    continue
                return False
    return True

def claim(G):
    n, A = _adj(G)
    if n < 4:
        return True
    for x in range(n):
        for y in range(n):
            if y == x or not _nontwin(n, A, x, y):
                continue
            if MODE == "onepartial":
                src = [u for u in range(n) if u != x]
                dst = [u for u in range(n) if u != y]
                for m in _isos(A, src, dst):
                    p = dict(m); p[x] = y
                    if _onepartial(n, A, x, y, p):
                        print("onepartial witness x,y,p:", x, y, p)
                        return False
            else:
                J = [u for u in range(n) if u not in (x, y)]
                C = frozenset(w for w in J if A[y][w])
                Aset = frozenset(w for w in J if A[x][w])
                auts = list(_isos(A, J, J))
                if not any(frozenset(m[w] for w in C) == Aset for m in auts):
                    continue
                orbit = {frozenset(m[w] for w in C) for m in auts}
                if len(orbit) == 3:
                    print("smallorbit witness x,y,orbit:", x, y, [sorted(s) for s in orbit])
                    return False
    return True
