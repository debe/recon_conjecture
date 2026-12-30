"""every card map at every A- and B-hole of every witness graph: does TwoTwoCardMaps' conclusion hold? (roles of a,b swapped at B-holes)"""
import sys, ast, networkx as nx, time
t0=time.time()
for f in sys.argv[1:]:
    ng=nm=bad=0
    for l in open(f):
        if not l.startswith('HIT') or time.time()-t0>50: continue
        E=ast.literal_eval(l.split('edges',1)[1].strip()); n=1+max(map(max,E)); ng+=1
        G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E); K=G.copy()
        for X,Y in (((0,1),(6,7)),((2,3),(4,5))): K.remove_edges_from([(x,y) for x in X for y in Y])
        for X,Y in (((0,1),(4,5)),((2,3),(6,7))): K.add_edges_from([(x,y) for x in X for y in Y])
        a=[1,1,-1,-1]+[0]*(n-4); b=[0]*4+[1,1,-1,-1]+[0]*(n-8)
        for x in range(8):
            s,t=(a,b) if x<4 else (b,a)
            V=[v for v in range(n) if v!=x]
            for m in nx.algorithms.isomorphism.GraphMatcher(G.subgraph(V),K.subgraph(V)).isomorphisms_iter():
                nm+=1; m=dict(m); m[x]=x
                ok=all(m[m[v]]==v for v in range(n) if t[v]==0) and all(t[m[v]]!=0 and t[m[m[v]]]==-t[v] for v in range(n) if t[v]) and all(s[m[v]]==0==t[m[v]] for v in range(n) if v!=x and s[v])
                bad+=not ok
    print(f.split('/')[-1],'graphs',ng,'card maps at A/B holes',nm,'violating the shape',bad)
