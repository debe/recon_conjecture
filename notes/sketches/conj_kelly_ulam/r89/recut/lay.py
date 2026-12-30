import sys, itertools, time
sys.path.insert(0,'.')
from trees import rank
import networkx as nx
from collections import Counter
from networkx.generators.atlas import graph_atlas_g
# fast canonical type by brute force certificate cache keyed on degree-refined; use reg w/ iso test
reg={}
def cid(fs):
    G=nx.Graph(list(fs)); k=(G.number_of_nodes(),G.number_of_edges(),nx.weisfeiler_lehman_graph_hash(G,iterations=3) if len(fs) else '')
    L=reg.setdefault(k,[])
    for i,H in enumerate(L):
        if nx.is_isomorphic(G,H): return k+(i,)
    L.append(G); return k+(len(L)-1,)
memo={}
def c(fs):
    if fs not in memo: memo[fs]=cid(fs)
    return memo[fs]
n=int(sys.argv[1]); lo=int(sys.argv[2]); hi=int(sys.argv[3])
by={}
for G in graph_atlas_g():
    if G.number_of_nodes()==n and nx.is_connected(G): by.setdefault(G.number_of_edges(),[]).append([tuple(sorted(e)) for e in G.edges()])
for j in range(lo,hi+1):
    if j not in by: continue
    res=[]; rows=[Counter() for _ in by[j]]
    for k in (1,2,3):
        if k<=j-k or k==1:
          for r,E in zip(rows,by[j]):
            f=frozenset(E)
            for S in itertools.combinations(E,k):
                S=frozenset(S); r[(k,c(S),c(f-S))]+=1
        res.append(rank(rows))
        if res[-1]==len(rows): break
    print('n',n,'edges',j,'connected graphs',len(rows),'rank k<=1,2,3',res,flush=True)
