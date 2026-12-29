# single linked pairs with Kt, Ks NOT isomorphic to G, degree of the hole kept: which cases (A),(B),(C) of pair_structure occur with K not iso G?
import itertools,random,networkx as nx
from iso import *
random.seed(1); found={}
def re(A,t,N):
    n=len(A);B=[x&~(1<<t) for x in A];B[t]=N
    for i in range(n):
        if N>>i&1:B[i]|=1<<t
    return B
P=list(itertools.permutations(range(6)))
for g in nx.graph_atlas_g():
    if g.number_of_nodes()!=6 or len(found)==3: continue
    A=[sum(1<<w for w in g[v]) for v in range(6)]
    R={t:[B for m in itertools.combinations([v for v in range(6) if v!=t],bin(A[t]).count('1')) for B in [re(A,t,sum(1<<v for v in m))] if iso(A,B) is None] for t in range(6)}
    for t,s in [(0,1),(1,2),(2,3),(0,5)]:
        for K in R[t][:6]:
            for L in R[s][:6]:
                if iso(K,L) is None: continue
                for p in P:
                    if all((K[a]>>b&1)==(L[p[a]]>>p[b]&1) for a in range(6) for b in range(a)):
                        c='A' if p[t]==s else 'B' if (p[t]==t and p[s]==s) else 'C'
                        only=c
                        found.setdefault(c,(nx.to_graph6_bytes(g,header=False).decode().strip(),t,s,p,K,L))
print(found)
