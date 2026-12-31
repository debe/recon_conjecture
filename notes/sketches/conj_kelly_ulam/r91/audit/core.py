"""r91 AUDIT helpers. Exact rational data of the walk split of a graph; WR/DWC1 come from r90/review/cover.py
(encoded there from the two checked statements)."""
import sys, itertools
from fractions import Fraction as F
import sympy as sp
sys.path.insert(0, '/home/db/repositories/recon_conjecture/notes/sketches/conj_kelly_ulam/r90/review')
import cover
X = sp.Symbol('x')
def mat(A, n, skip=None):
    return [[int(v in A[u] and u != skip and v != skip) for v in range(n)] for u in range(n)]
def mul(A, B): 
    Bt = list(zip(*B)); return [[sum(a*b for a, b in zip(r, c) if a and b) for c in Bt] for r in A]
def null(rows, n):
    M = []; piv = []
    for r in rows:
        r = [F(a) for a in r]
        for m, c in zip(M, piv):
            if r[c]: f = r[c]; r = [a-f*b for a, b in zip(r, m)]
        c = next((i for i, a in enumerate(r) if a), None)
        if c is None: continue
        iv = 1/r[c]; r = [a*iv for a in r]
        for i, m in enumerate(M):
            if m[c]: f = m[c]; M[i] = [a-f*b for a, b in zip(m, r)]
        M.append(r); piv.append(c)
    bas = []; free = [i for i in range(n) if i not in piv]
    for f in free:
        v = [F(0)]*n; v[f] = F(1)
        for m, c in zip(M, piv): v[c] = -m[f]
        bas.append(v)
    return free, bas
def walks(A, n, skip=None):
    w = [int(i != skip) for i in range(n)]; out = [w]
    for _ in range(n-1):
        w = [sum(w[z] for z in A[y] if z != skip) if y != skip else 0 for y in range(n)]; out.append(w)
    return out
def restrict(M, free, bas):
    """matrix of M on the invariant space spanned by bas (coords read at the free indices)"""
    n = len(M)
    im = [[sum(M[i][j]*b[j] for j in range(n) if M[i][j]) for i in range(n)] for b in bas]
    return [[v[f] for v in im] for f in free]
def charp(T): return sp.Poly(sp.Matrix(T).charpoly(X).as_expr(), X) if T else sp.Poly(1, X)
def irreducible(T):
    p = charp(T); return p.is_irreducible, p
def proj(bas, n):
    """orthogonal projection on span(bas)"""
    B = sp.Matrix([[sp.Rational(a.numerator, a.denominator) for a in b] for b in bas]).T
    P = B*(B.T*B).inv()*B.T
    return [[F(int(P[i, j].p), int(P[i, j].q)) for j in range(n)] for i in range(n)]
def switches(A, n, PU, cap=4096):
    """all K = QAQ != A, 0/1, for sign matrices D commuting with PU, up to global sign. Yields (D, Kset)"""
    X0 = [x for x in range(n) if PU[x][x] == 0]; rest = [x for x in range(n) if PU[x][x] != 0]
    comp = []; seen = set()
    for s in rest:
        if s in seen: continue
        c = [s]; seen.add(s)
        for u in c:
            for v in rest:
                if v not in seen and PU[u][v] != 0: seen.add(v); c.append(v)
        comp.append(c)
    APU = mul(mat(A, n), PU); out = []
    for t in itertools.islice(itertools.product([1, -1], repeat=max(len(comp)-1, 0)), cap):
        D = [0]*n
        for s, c in zip((1,)+t, comp):
            for u in c: D[u] = s
        K = [set(a) for a in A]; ok = True; ch = False
        for u in range(n):
            for v in range(u):
                if D[u]*D[v] == -1 and APU[u][v] != 0:
                    d = -2*APU[u][v]; a = int(v in A[u])+d
                    if a not in (0, 1): ok = False; break
                    ch = True; K[u] ^= {v}; K[v] ^= {u}
            if not ok: break
        if ok and ch: out.append((D, K))
    return X0, comp, out
def isperm(Q): return all(a in (0, 1) for r in Q for a in r)
def Qmat(PU, D, n, s=-1):
    """Q = 1 - 2 P_{U-} (s=-1) or Q' (s=+1)"""
    return [[F(int(i == j)) - (2*PU[i][j] if D[i] == s and D[j] == s else 0) for j in range(n)] for i in range(n)]
