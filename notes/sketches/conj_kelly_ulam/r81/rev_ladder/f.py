import networkx as nx
E=[(3,0),(3,2),(4,0),(4,1),(4,3),(5,1),(5,2),(5,3),(5,4),(6,1),(6,4),(7,0),(7,3)]
S=nx.Graph(E);v,t=6,7
print(nx.to_graph6_bytes(S,header=False))
G=S.subgraph(set(S)-{v}).copy();K=nx.relabel_nodes(S.subgraph(set(S)-{t}),{v:t})
gm=nx.isomorphism.GraphMatcher(G,K)
print('iso G->K fixing t:',[m for m in gm.isomorphisms_iter() if m[t]==t][:2])
w2=lambda x:sum(S.degree(y) for y in S[x])
f=lambda z:sorted((S.degree(w),w2(w),int(S.has_edge(w,z)),len(set(S[w])&set(S[z]))) for w in S)
print(f(v));print(f(t))
