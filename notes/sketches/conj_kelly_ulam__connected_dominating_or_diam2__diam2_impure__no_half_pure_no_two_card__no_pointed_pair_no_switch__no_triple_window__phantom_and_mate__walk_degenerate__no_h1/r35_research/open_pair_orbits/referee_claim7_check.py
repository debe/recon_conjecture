# One hand-built check of the Claim 7 recurrence (no enumeration): Petersen-like 8-vertex graph.
from itertools import combinations
from math import comb
E={(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),(0,4),(1,5),(2,6),(0,2),(3,7)}
V=list(range(8))
def adj(E,u,v): return (u,v) in E or (v,u) in E
def prof(Vs,E):
    n=len(Vs); a=[0]*(n-1); b=[0]*(n-1)
    for t,s in combinations(Vs,2):
        D=[w for w in Vs if w not in (t,s) and adj(E,t,w)!=adj(E,s,w)]
        (a if adj(E,t,s) else b)[len(D)]+=1
    return a,b
n=8; ga,gb=prof(V,E)
for j in range(n-2):
    Sa=sum(prof([u for u in V if u!=w],E)[0][j] for w in V)
    Sb=sum(prof([u for u in V if u!=w],E)[1][j] for w in V)
    assert Sa==(n-2-j)*ga[j]+(j+1)*ga[j+1] and Sb==(n-2-j)*gb[j]+(j+1)*gb[j+1],j
v=[(-1)**k*comb(n-2,k) for k in range(n-1)]
assert all((n-2-j)*v[j]+(j+1)*v[j+1]==0 for j in range(n-2))
print('ok',ga,gb, sum(comb(n-2,k) for k in range(0,n-1,2)), comb(n,2))
