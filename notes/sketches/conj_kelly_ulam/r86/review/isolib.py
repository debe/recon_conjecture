"""Round 86 review: own isomorphism enumerator, exact H1, one-block twist. No code shared with r85."""
import sys
from fractions import Fraction
def read(p):
    L=dict(l.split(' ',1) for l in open(p).read().strip().split('\n'))
    n=int(L['n']);t=list(map(int,L['tau'].split()));A=[0]*n
    for e in L['edges'].split():
        x,y=map(int,e.split('-'));A[x]|=1<<y;A[y]|=1<<x
    return n,t,A
def twist(n,t,A,a,c):
    B=A[:]
    for x in (a,t[a]):
        for y in (c,t[c]):
            if A[x]>>t[y]&1: B[x]|=1<<y;B[y]|=1<<x
            else: B[x]&=~(1<<y);B[y]&=~(1<<x)
    return B
def isos(A,B,V,limit=10):
    """all bijections g of V with A(x,y)=B(gx,gy) (up to limit)"""
    V=list(V);out=[]
    def refine(ca,cb):
        while True:
            sa={x:(ca[x],tuple(sorted(ca[y] for y in V if A[x]>>y&1))) for x in V}
            sb={x:(cb[x],tuple(sorted(cb[y] for y in V if B[x]>>y&1))) for x in V}
            if sorted(sa.values())!=sorted(sb.values()): return None
            ids={s:i for i,s in enumerate(sorted(set(sa.values())))}
            na={x:ids[sa[x]] for x in V};nb={x:ids[sb[x]] for x in V}
            if len(ids)==len(set(ca.values())): return na,nb
            ca,cb=na,nb
    def rec(ca,cb):
        r=refine(ca,cb)
        if r is None or len(out)>=limit: return
        ca,cb=r;cl={}
        for x in V: cl.setdefault(ca[x],[]).append(x)
        big=[c for c in cl if len(cl[c])>1]
        if not big:
            inv={cb[y]:y for y in V};g={x:inv[ca[x]] for x in V}
            if all((A[x]>>y&1)==(B[g[x]]>>g[y]&1) for x in V for y in V): out.append(g)
            return
        c=min(big,key=lambda c:len(cl[c]));x=cl[c][0]
        for y in V:
            if cb[y]==c:
                da=dict(ca);db=dict(cb);da[x]=10**6;db[y]=10**6;rec(da,db)
    rec({x:0 for x in V},{x:0 for x in V});return out
def h1(n,t,A):
    orb=sorted({min(v,t[v]) for v in range(n)});w=[1]*n;R=[]
    for _ in orb:
        R.append([w[o] for o in orb]);w=[sum(w[y] for y in range(n) if A[x]>>y&1) for x in range(n)]
    d=[bin(a).count('1') for a in A]
    R+=[[int(d[o]==k) for o in orb] for k in set(d)]
    # exact fraction-based elimination
    M=[[Fraction(x) for x in r] for r in R];rk=0
    for c in range(len(orb)):
        p=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if p is None: continue
        M[rk],M[p]=M[p],M[rk]
        for i in range(rk+1,len(M)):
            if M[i][c]:
                f=M[i][c]/M[rk][c];M[i]=[x-f*y for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk,len(orb)
def isaut(n,t,A): return all((A[x]>>y&1)==(A[t[x]]>>t[y]&1) for x in range(n) for y in range(n))
def cyc(g):
    s=set();o=[]
    for x in g:
        if x in s: continue
        c=[x];s.add(x);y=g[x]
        while y!=x: c.append(y);s.add(y);y=g[y]
        if len(c)>1:o.append(tuple(c))
    return o
