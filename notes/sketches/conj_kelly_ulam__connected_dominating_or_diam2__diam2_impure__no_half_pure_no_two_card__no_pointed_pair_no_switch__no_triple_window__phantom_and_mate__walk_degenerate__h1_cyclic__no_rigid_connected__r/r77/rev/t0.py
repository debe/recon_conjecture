import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('pcat.py').read().split("for name,s,k,u,v")[0])
G=g6('KqIUVHqMSxHq'); n=12; P=list(itertools.permutations(range(n),2))
T2={p:(lambda h:(h,key(h)))(sub(G,p)) for p in P}; T1={p:(lambda h:(h,key(h)))(sub(G,[p[0]],p[1])) for p in P}
pg=prof(G)
tot=0
for u,v in P:
    cl=[p for p in P if iso(*T2[p],*T2[u,v])]
    if not all(iso(*T1[p],*T1[u,v]) or iso(*T1[p],*T1[v,u]) for p in cl): continue
    tot+=1
    M=T2[u,v][0]; auts=list(GM(G.subgraph([x for x in G if x!=u]),G.subgraph([x for x in G if x!=u])).isomorphisms_iter())
    bad={}
    for r in GM(M,M).isomorphisms_iter():
        for s in(u,v):
            N0={x for x in M if G.has_edge(s,r[x])}
            for N in(N0,N0|{v}):
                K=G.copy(); K.remove_edges_from([(u,y) for y in list(G[u])]); K.add_edges_from((u,y) for y in N)
                if prof(K)!=pg: continue
                if any(all(G.has_edge(u,f[x])==(x in N) for x in f) for f in auts): continue
                bad[frozenset(N)]=K
    if bad:
        print('ClassPtd, not T0Orb at',(u,v))
        for N,K in bad.items(): print('  N',sorted(N),'edges changed',sorted(set(map(frozenset,G.edges()))^set(map(frozenset,K.edges())),key=sorted)); check(G,K,u,v)
print('ClassPtd pairs',tot)
