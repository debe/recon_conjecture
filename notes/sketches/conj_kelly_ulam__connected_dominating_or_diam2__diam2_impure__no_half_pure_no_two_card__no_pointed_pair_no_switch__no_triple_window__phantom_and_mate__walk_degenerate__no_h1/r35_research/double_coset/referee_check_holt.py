import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
G=nx.Graph()
for x in range(9):
    for y in range(3):
        for (a,b) in [((4*x+1)%9,(y+1)%3),((4*x-1)%9,(y+1)%3)]:
            G.add_edge((x,y),(a,b))
print(G.number_of_nodes(), G.number_of_edges(), set(d for _,d in G.degree()))
auts=list(GraphMatcher(G,G).isomorphisms_iter())
print('|Aut|',len(auts))
u=(0,0); orb=set(a[u] for a in auts); print('vertex orbit size',len(orb))
E=list(G.edges()); u,v=E[0]
print('edge',u,v,'swappable:',any(a[u]==v and a[v]==u for a in auts))
eo=set(frozenset((a[u],a[v])) for a in auts); print('edge orbit',len(eo),'of',len(E))
