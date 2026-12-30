import sys, itertools
from cover import *
from networkx.generators.atlas import graph_atlas_g
k, m = int(sys.argv[1]), int(sys.argv[2])
c=[0]*4; ex=[]
gs=[G for G in graph_atlas_g() if G.number_of_nodes()==7]
import time; t0=time.time(); done=0
for G in gs[k::m]:
    if time.time()-t0>50: break
    done+=1
    for S in range(128):
        A=[set(G[v]) for v in range(7)]+[set()]
        for v in range(7):
            if S>>v&1: A[v].add(7); A[7].add(v)
        if corank(A,8)!=2: continue
        c[0]+=1; g=bool(wr(A,8)[0]); d=dwc1(A,8); c[1]+=d; c[2]+=g
        if not g and not d: c[3]+=1; ex.append([(u,v) for u in range(8) for v in A[u] if u<v])
print('base',done,'of',len(gs[k::m]),'labelled ext corank2',c[0],'DWC1',c[1],'WR',c[2],'neither',c[3],ex[:3])
