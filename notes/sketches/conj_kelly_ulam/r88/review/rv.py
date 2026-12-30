"""r88 review: independent engine (labelled complete graphs, colour refinement + backtracking)."""
from fractions import Fraction
from collections import Counter
import itertools
def load(p):
    d={}
    for l in open(p):
        k,_,v=l.strip().partition(' '); d[k]=v
    n=int(d['n']); tau=list(map(int,d['tau'].split()))
    E=lambda s:[tuple(map(int,e.split('-'))) for e in s.split()]
    return n,tau,E(d['edges']),E(d['Q']),d.get('names',' '.join(map(str,range(n)))).split()
def adj(n,E):
    A=[[0]*n for _ in range(n)]
    for a,b in E: A[a][b]=A[b][a]=1
    return A
def twist(A,tau,Q):
    n=len(A); K=[r[:] for r in A]
    for a,b in Q:
        for x,y in {(a,b),(a,tau[b]),(tau[a],b),(tau[a],tau[b])}:
            K[x][y]=K[y][x]=1-A[x][y]
    return K
def joint(L1,V1,c1,L2,V2,c2):
    """stable joint refinement of two labelled structures; returns colour dicts"""
    a=dict(c1); b=dict(c2); k=-1
    while True:
        def sg(L,V,c): return {x:(c[x],tuple(sorted(Counter((c[y],L[x][y]) for y in V if y!=x).items()))) for x in V}
        s,t=sg(L1,V1,a),sg(L2,V2,b)
        ids={v:i for i,v in enumerate(sorted(set(s.values())|set(t.values())))}
        a={x:ids[s[x]] for x in V1}; b={x:ids[t[x]] for x in V2}
        if len(ids)==k: return a,b
        k=len(ids)
def isos(L1,V1,L2,V2,c1=None,c2=None):
    """generator of all isomorphisms (labels L, vertex colours c)"""
    if len(V1)!=len(V2): return
    c1=c1 or {x:0 for x in V1}; c2=c2 or {x:0 for x in V2}
    a,b=joint(L1,V1,c1,L2,V2,c2)
    if Counter(a.values())!=Counter(b.values()): return
    cl={}
    for x in V1: cl.setdefault(a[x],[]).append(x)
    big=[c for c in cl if len(cl[c])>1]
    if not big:
        inv={b[y]:y for y in V2}; f={x:inv[a[x]] for x in V1}
        if all(L1[x][y]==L2[f[x]][f[y]] for x in V1 for y in V1 if x!=y): yield f
        return
    c=min(big,key=lambda c:len(cl[c])); x=cl[c][0]
    for y in [y for y in V2 if b[y]==c]:
        a2=dict(a); b2=dict(b); a2[x]=b2[y]=10**6
        yield from isos(L1,V1,L2,V2,a2,b2)
def iso(*a): return next(isos(*a),None)
def rank(rows):
    R=[]; 
    for r in rows:
        r=[Fraction(x) for x in r]
        for p,q in R:
            if r[p]:
                t=r[p]; r=[x-t*y for x,y in zip(r,q)]
        p=next((i for i,x in enumerate(r) if x),None)
        if p is not None:
            t=r[p]; r=[x/t for x in r]
            R.append((p,r))
    return len(R)
def h1rows(A):
    n=len(A); w=[1]*n; rows=[]
    for _ in range(n+1):
        rows.append(w); w=[sum(A[i][j]*w[j] for j in range(n)) for i in range(n)]
    d=[sum(r) for r in A]
    return rows+[[int(x==j) for x in d] for j in set(d)]
def mul(X,Y):
    Yt=list(zip(*Y)); return [[sum(a*b for a,b in zip(r,c)) for c in Yt] for r in X]
def diam2(A):
    n=len(A); return all(x==y or A[x][y] or any(A[x][z]&A[z][y] for z in range(n)) for x in range(n) for y in range(n))
def comp(A): n=len(A); return [[int(i!=j and not A[i][j]) for j in range(n)] for i in range(n)]
def signed(A,tau):
    R=[x for x in range(len(A)) if x<tau[x]]
    return R,[[A[x][y]-A[x][tau[y]] for y in R] for x in R]
def ties(B,C):
    X,Y=B,C
    for _ in range(len(B)+1):      # Cayley-Hamilton on B (+) C would need 2p; see main
        if any(X[i][i]!=Y[i][i] for i in range(len(B))): return False
        X,Y=mul(X,B),mul(Y,C)
    return True
def ties_all(B,C):
    X,Y=B,C
    for _ in range(2*len(B)+1):
        if any(X[i][i]!=Y[i][i] for i in range(len(B))): return False
        X,Y=mul(X,B),mul(Y,C)
    return True
def iscut(R,M,Q):
    """Q given as set of frozenset index pairs; parity 2-colouring"""
    p=len(R); col=[None]*p
    for s in range(p):
        if col[s] is None:
            col[s]=0; st=[s]
            while st:
                x=st.pop()
                for y in range(p):
                    if x!=y and M[x][y]:
                        t=col[x]^(frozenset((x,y)) in Q)
                        if col[y] is None: col[y]=t; st.append(y)
                        elif col[y]!=t: return False
    return True
