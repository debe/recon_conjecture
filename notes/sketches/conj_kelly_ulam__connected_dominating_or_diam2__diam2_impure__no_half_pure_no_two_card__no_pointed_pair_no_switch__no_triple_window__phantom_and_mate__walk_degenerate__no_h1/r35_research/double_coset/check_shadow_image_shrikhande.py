# One named graph: Shrikhande J. For several choices of C, compare the symmetrised orbitals of
# Aut(J) on Omega x Omega with the deck-derived 2-point shadows (Claims 4,5,6).
import itertools, sys
from functools import lru_cache
V=[(i,j) for i in range(4) for j in range(4)]; idx={v:k for k,v in enumerate(V)}
S={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}
n=16
adj=[[0]*n for _ in range(n)]
for u in V:
    for s in S:
        adj[idx[u]][idx[((u[0]+s[0])%4,(u[1]+s[1])%4)]]=1
nb=[[j for j in range(n) if adj[i][j]] for i in range(n)]
# automorphisms by backtracking
auts=[]
def bt(img,used):
    k=len(img)
    if k==n: auts.append(tuple(img)); return
    for c in range(n):
        if c in used: continue
        if all(adj[k][j]==adj[c][img[j]] for j in range(k)):
            img.append(c); used.add(c); bt(img,used); img.pop(); used.discard(c)
bt([],set())
print('|Aut|=',len(auts))
# walk matrices
def matmul(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
I=[[int(i==j) for j in range(n)] for i in range(n)]
P=[I]
for l in range(1,7): P.append(matmul(P[-1],adj))
# matching polynomial of J-u-v, by class of (u,v)
def matchpoly(removed):
    alive=[i for i in range(n) if i not in removed]
    pos={v:k for k,v in enumerate(alive)}; m=len(alive)
    nbm=[sum(1<<pos[w] for w in nb[v] if w in pos) for v in alive]
    @lru_cache(None)
    def f(mask):
        if mask==0: return (1,)
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i)
        res=list(f(rest))
        x=nbm[i]&rest
        while x:
            j=(x&-x).bit_length()-1; x&=x-1
            g=f(rest&~(1<<j))
            if len(res)<len(g)+1: res+= [0]*(len(g)+1-len(res))
            for t,c in enumerate(g): res[t+1]+=c
        return tuple(res)
    return f((1<<m)-1)
def pairclass(u,v):
    if u==v: return 0
    if adj[u][v]: return 1
    cn=[w for w in range(n) if adj[u][w] and adj[v][w]]
    return 2 if adj[cn[0]][cn[1]] else 3
rep={}
for u in range(n):
    for v in range(n):
        c=pairclass(u,v)
        if c and c not in rep: rep[c]=(u,v)
mp={c:matchpoly(set(rep[c])) for c in rep}
for c in mp: print('class',c,'matching poly of J-u-v:',mp[c])
def analyse(C,name):
    C=frozenset(C)
    Om=sorted({frozenset(g[v] for v in C) for g in auts},key=sorted)
    # orbits of Aut on unordered pairs {A',C'} of Omega, A'!=C'
    seen={}; classes=[]
    for A in Om:
        if A==C: continue
        key=frozenset([A,C])
        if key in seen: continue
        orb={frozenset([frozenset(g[v] for v in A),frozenset(g[v] for v in C)]) for g in auts}
        for k in orb: seen[k]=len(classes)
        classes.append((A,len(orb)))
    inv=[]
    for A,sz in classes:
        inter=len(A&C)
        spec=tuple(sum(P[l][u][v] for u in A for v in C) for l in range(7))
        mt=[0]*8
        for u in A:
            for v in C:
                if u!=v:
                    for t,c in enumerate(mp[pairclass(u,v)]): mt[t]+=c
        inv.append((inter,spec,tuple(mt)))
    k=len(classes)
    print(name,'|Omega|=',len(Om),' symmetrised off-diagonal orbitals:',k)
    print('  separated by |A∩C|:',len({i[0] for i in inv}),
          ' by spectral shadow:',len({i[:2] for i in inv}),
          ' by spectral+matching:',len(set(inv)))
    return classes,inv
c0=idx[(0,0)]
analyse([c0],'C=vertex')
analyse([c0,idx[(1,0)]],'C=edge')
analyse([c0,idx[(2,0)]],'C=nonedge type A')
analyse([c0,idx[(1,2)]],'C=nonedge type B')
analyse([c0]+[idx[s] for s in S],'C=closed nbhd')
analyse([c0,idx[(1,0)],idx[(1,1)]],'C=triangle')
