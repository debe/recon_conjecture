import numpy as np, itertools
V=[(i,j) for i in range(4) for j in range(4)]; idx={v:k for k,v in enumerate(V)}
S={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}
A=np.zeros((16,16),dtype=object)
for u in V:
    for s in S:
        v=((u[0]+s[0])%4,(u[1]+s[1])%4); A[idx[u],idx[v]]=1
c=idx[(0,0)]; c1=idx[(2,0)]; c2=idx[(1,2)]
P=np.eye(16,dtype=object)
ok=True
for l in range(0,12):
    ok&=(P[c,c1]==P[c,c2]); P=P.dot(A)
print('walk counts equal up to 11:',ok)
def cn(u,v): return [w for w in range(16) if A[u,w] and A[v,w]]
for t in (c1,c2):
    w=cn(c,t); print(V[t],[V[k] for k in w], 'adjacent' if A[w[0],w[1]] else 'nonadjacent')
# charpoly of G and H (pendants at c and c1 / c2), eps=0
def ext(t):
    M=np.zeros((18,18)); M[:16,:16]=A.astype(float); M[16,c]=M[c,16]=1; M[17,t]=M[t,17]=1; return M
e1=np.sort(np.linalg.eigvalsh(ext(c1))); e2=np.sort(np.linalg.eigvalsh(ext(c2)))
print('cospectral:',np.allclose(e1,e2))
# perfect matchings count differ? count via permanent-free recursion on 18 vertices
import sys
sys.setrecursionlimit(10000)
from functools import lru_cache
def pm(M):
    n=M.shape[0]; adj=[sum(1<<j for j in range(n) if M[i,j]) for i in range(n)]
    @lru_cache(None)
    def f(mask):
        if mask==0: return 1
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i); tot=0; nb=adj[i]&rest
        while nb:
            j=(nb&-nb).bit_length()-1; nb&=nb-1; tot+=f(rest&~(1<<j))
        return tot
    return f((1<<n)-1)
print('pm:',pm(ext(c1)),pm(ext(c2)))
