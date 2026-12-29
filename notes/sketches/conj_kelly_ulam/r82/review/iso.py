# own isomorphism test: joint colour refinement + individualisation. rows = list of int bitmasks
def refine(A,B,ca,cb):
    n=len(A)
    while True:
        def sig(X,c):
            m={}
            for v in range(n): m[c[v]]=m.get(c[v],0)|1<<v
            ks=sorted(m)
            return [(c[v],tuple(bin(X[v]&m[k]).count('1') for k in ks)) for v in range(n)]
        sa,sb=sig(A,ca),sig(B,cb)
        if sorted(sa)!=sorted(sb): return None
        ids={s:i for i,s in enumerate(sorted(set(sa)))}
        na=[ids[s] for s in sa]; nb=[ids[s] for s in sb]
        if len(ids)==len(set(ca)): return na,nb
        ca,cb=na,nb
def iso(A,B,ca=None,cb=None):
    n=len(A)
    if n!=len(B): return None
    if n==0: return []
    r=refine(A,B,ca or [0]*n,cb or [0]*n)
    if r is None: return None
    ca,cb=r; cells={}
    for v in range(n): cells.setdefault(ca[v],[]).append(v)
    big=[c for c in cells.values() if len(c)>1]
    if not big:
        inv={cb[v]:v for v in range(n)}; f=[inv[ca[v]] for v in range(n)]
        return f if all((A[i]>>j&1)==(B[f[i]]>>f[j]&1) for i in range(n) for j in range(n)) else None
    c=min(big,key=len); v=c[0]; col=ca[v]
    a2=[2*x for x in ca]; a2[v]+=1
    for w in range(n):
        if cb[w]==col:
            b2=[2*x for x in cb]; b2[w]+=1
            f=iso(A,B,a2,b2)
            if f is not None: return f
    return None
def sub(A,S):
    keep=[v for v in range(len(A)) if v not in S]
    return [sum(1<<j for j,w in enumerate(keep) if A[v]>>w&1) for v in keep]
def profile(A,L=None):
    n=len(A); L=L or 2*n+2; nb=[[w for w in range(n) if A[v]>>w&1] for v in range(n)]; out=[]
    for v in range(n):
        x=[0]*n; x[v]=1; p=[]
        for _ in range(L):
            p.append((x[v],sum(x))); x=[sum(x[u] for u in nb[w]) for w in range(n)]
        out.append(tuple(p))
    return out
