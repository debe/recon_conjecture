# One explicit hand-built graph: Y = chiral Z_3 graph on 9 vertices, X = Y - b1.
# Test: b0, b2 removal-similar, not similar, not twins; compare marked (rooted) decks at b0 and b2.
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match
from itertools import combinations
Y = nx.Graph()
for i in range(3):
    j = (i+1) % 3
    Y.add_edge(('a',i),('a',j)); Y.add_edge(('b',i),('a',i))
    Y.add_edge(('c',i),('b',i)); Y.add_edge(('c',i),('a',j))
print('|Aut Y| =', sum(1 for _ in GraphMatcher(Y,Y).isomorphisms_iter()))
X = Y.copy(); X.remove_node(('b',1))
x, y = ('b',0), ('b',2)
def minus(G, vs):
    K = G.copy(); K.remove_nodes_from(vs); return K
print('n =', X.number_of_nodes(), 'deg', X.degree(x), X.degree(y))
print('X-x iso X-y:', nx.is_isomorphic(minus(X,[x]), minus(X,[y])))
auts = list(GraphMatcher(X,X).isomorphisms_iter())
print('|Aut X| =', len(auts), 'similar:', any(a[x]==y for a in auts))
print('twins:', set(X[x])-{y} == set(X[y])-{x})
def rooted(G, r):
    K = G.copy(); nx.set_node_attributes(K, {v: int(v==r) for v in K}, 'm'); return K
nm = categorical_node_match('m', 0)
def riso(A,B): return nx.is_isomorphic(A,B,node_match=nm)
def marked_deck(G, r, k):
    # rooted induced subgraphs on r plus k further vertices
    others = [v for v in G if v != r]
    return [rooted(G.subgraph(list(S)+[r]), r) for S in combinations(others, k)]
def same_multiset(L1, L2):
    L2 = list(L2)
    for A in L1:
        for i,B in enumerate(L2):
            if riso(A,B): L2.pop(i); break
        else: return False
    return not L2
n = X.number_of_nodes()
for k in range(1, n-1):
    print('k =', k, 'marked k-decks at x and y equal:', same_multiset(marked_deck(X,x,k), marked_deck(X,y,k)))
print('N(x) =', sorted(X[x]), 'N(y) =', sorted(X[y]))
print('edges X:', sorted(X.edges()))
# exhibit one rooted 5-vertex type with different multiplicity at x and y
def classes(L):
    reps = []
    for A in L:
        for r in reps:
            if riso(r[0], A): r[1] += 1; break
        else: reps.append([A, 1])
    return reps
cx, cy = classes(marked_deck(X,x,4)), classes(marked_deck(X,y,4))
for A, m in cx:
    m2 = next((mm for B, mm in cy if riso(A,B)), 0)
    if m != m2:
        print('type', sorted(A.edges()), 'root', [v for v in A if A.nodes[v]['m']], 'mult at x', m, 'at y', m2)
