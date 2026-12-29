# degree-level rung 2 on all graphs n<=7: G,K nonisomorphic, same degree sequence, every card of G a card of K
import networkx as nx,itertools
from iso import *
from collections import defaultdict
C=defaultdict(list)
def cid(A):
    d=tuple(sorted((bin(x).count('1'),tuple(sorted(bin(A[w]).count('1') for w in range(len(A)) if x>>w&1))) for x in A)); k=(len(A),d)
    for i,(B,_) in enumerate(C[k]):
        if iso(A,B) is not None:return (k,i)
    C[k].append((A,0));return (k,len(C[k])-1)
by=defaultdict(list)
for g in nx.graph_atlas_g():
    n=g.number_of_nodes()
    if n<3:continue
    A=[sum(1<<w for w in g[v]) for v in range(n)]
    by[(n,tuple(sorted(bin(x).count('1') for x in A)))].append((A,[cid(sub(A,{v})) for v in range(n)],nx.to_graph6_bytes(g,header=False).decode().strip()))
c=0;best=(0,)
for k,l in by.items():
    for a in l:
        for b in l:
            if a is not b:
                cov=sum(x in b[1] for x in a[1])
                if cov==k[0]:c+=1;print('RUNG2 deg',a[2],b[2],k)
                best=max(best,(cov/k[0],cov,k[0],a[2],b[2]))
print('pairs',c,'best',best)
