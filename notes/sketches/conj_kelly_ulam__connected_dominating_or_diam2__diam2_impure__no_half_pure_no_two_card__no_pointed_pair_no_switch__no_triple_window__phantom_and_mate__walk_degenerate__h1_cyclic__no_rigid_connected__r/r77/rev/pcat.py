# own evaluator for PCat failure + positive conjuncts at DT(9,3), DTS(148,3); marked VF2 on edge/vertex-coloured graphs
from ev import *
nm=lambda a,b:a['c']==b['c']
def sub(G,rem,mark=None):
    H=G.subgraph(set(G)-set(rem)).copy()
    nx.set_node_attributes(H,{x:int(x==mark) for x in H},'c'); return H
def key(H):
    nb=lambda x:tuple(sorted((H.degree(y),H.nodes[y]['c']) for y in H[x]))
    return tuple(sorted((H.degree(x),H.nodes[x]['c'],nb(x)) for x in H))
def iso(a,ka,b,kb): return ka==kb and GM(a,b,node_match=nm).is_isomorphic()
def prof(G): return sorted((G.degree(x),sum(G.degree(y) for y in G[x])) for x in G)
def check(G,K,u,v):
    n=len(G); P=list(itertools.permutations(range(n),2))
    tabs={}
    for nmx,H in (('G',G),('K',K)):
        tabs[nmx,1]={p:(lambda h:(h,key(h)))(sub(H,[p[0]],p[1])) for p in P}
        tabs[nmx,2]={p:(lambda h:(h,key(h)))(sub(H,p)) for p in P}
    T=tabs['G',2][u,v]
    cl=[p for p in P if iso(*tabs['G',2][p],*T)]
    pt=[(p,sum(iso(*tabs['K',1][q],*tabs['G',1][p]) for q in P),sum(iso(*tabs['G',1][q],*tabs['G',1][p]) for q in P)) for p in cl]
    k2=sum(iso(*tabs['K',2][q],*T) for q in P)
    print('  profile eq',prof(G)==prof(K),'class',cl,'pointed (K,G)',pt,'2cards K,G',k2,len(cl),'iso',nx.is_isomorphic(G,K))
for name,s,k,u,v in [('DT93','NrhP_FrNXbFzNo~C^`?','NrhP_FrNXbFxNs~?^b?',9,10),('DTS148','NqK{QHylVw^`rLrp`wo','NeK{QHylVw^`rLRppwo',0,1)]:
    G,K=g6(s),g6(k); r=positives(G)
    print(name,'n',len(G),'m',G.number_of_edges(),r)
    print('  edges G-K',set(map(frozenset,G.edges()))-set(map(frozenset,K.edges())),'K-G',set(map(frozenset,K.edges()))-set(map(frozenset,G.edges())))
    check(G,K,u,v)
