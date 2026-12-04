"""Finite diagnostic, not a reconstruction verdict. Run with Python, NetworkX and SymPy."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations

import networkx as nx
import sympy as sp


# x_j = j, y_j = 7+j. Two static pairs, one marker, and the apex pair.
s, z, p, q, marker, a, u = range(14, 21)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--balanced', action='store_true', help='use the 25-vertex cancellation control')
balanced = parser.parse_args().balanced
extra = (21,22,23,24) if balanced else ()
V = tuple(range(21)) + extra
t = tuple(7 + (-j) % 7 for j in range(7)) + tuple((-j) % 7 for j in range(7)) + (z, s, q, p, marker, u, a) + extra
k = tuple(7 * (j // 7) + (j + 1) % 7 for j in range(14)) + V[14:]
X = nx.Graph()
X.add_nodes_from(V[:a]); X.add_edges_from([(marker, s), (marker, z)])
if balanced:
    X.add_edges_from([(p,21),(q,21),(marker,22),(22,23),(23,21),(22,24)])
for j in range(7):
    for d in (1, 3):
        X.add_edge(j, (j+d) % 7); X.add_edge(7+j, 7+(j+d) % 7)
    X.add_edges_from((j, 7+(j+d) % 7) for d in (0, 4, 6))
    X.add_edges_from([(j,s),(j,p),(7+j,z),(7+j,q)])
B = {0, 1, 2}
A = B | {t[k[j]] for j in B} | {s,q}


def extend(attachment):
    H = X.copy(); H.add_edge(a,u)
    H.add_edges_from((a,j) for j in attachment)
    H.add_edges_from((u,t[j]) for j in attachment)
    return H


G, K = extend(A), extend({k[j] for j in A})
orbits = [(j, t[j]) for j in range(7)] + [(s,z),(p,q),(marker,)] + [(v,) for v in extra] + [(a,u)]
assert all(t[k[t[j]]] == k.index(j) for j in V)
assert all(G.has_edge(i,j) == G.has_edge(t[i],t[j]) for i,j in combinations(V,2))
assert all(X.has_edge(i,j) == X.has_edge(k[i],k[j]) for i,j in combinations(X,2))
# At u and a the rotation and inverse rotation map G's card onto K's card.
for hole, perm in [(u,k),(a,tuple(k.index(j) for j in V))]:
    assert all(G.has_edge(i,j) == K.has_edge(perm[i],perm[j]) for i,j in combinations(set(V)-{hole},2))
# A noncut certificate: the triangle (apex, x_0 pair, static s pair) has exactly one toggle.
triangle = [orbits[-1],orbits[0],(s,z)]
for (i,ii),(j,jj) in combinations(triangle,2):
    assert G.has_edge(i,j) != G.has_edge(i,jj)
assert sum(G.has_edge(i,j) != K.has_edge(i,j) for (i,_),(j,_) in combinations(triangle,2)) == 1
assert {(i,j) for i,j in combinations(V,2) if G.has_edge(i,j)!=K.has_edge(i,j)} == {
    tuple(sorted((v,w))) for v in (a,u) for w in A.symmetric_difference({k[j] for j in A})}

# Exact rational rank and asymmetric size/block-count decorated quotient, including the diagonal.
M = sp.Matrix([[int(G.has_edge(i,j)) for j in V] for i in V]); w = sp.ones(len(V),1); cols = []
for _ in V:
    cols.append(w); w = M*w
cols.extend(sp.Matrix([int(G.degree(j)==d) for j in V]) for d in set(dict(G.degree()).values()))
rank = sp.Matrix.hstack(*cols).rank(); assert rank == len(orbits)
D = nx.Graph()
for i,O in enumerate(orbits[:-1]):
    D.add_node(i, size=len(O), internal=X.subgraph(O).number_of_edges())
    for j,R in enumerate(orbits[:i]):
        weight = sum(X.has_edge(x,y) for x in O for y in R)
        if weight: D.add_edge(i,j,weight=weight)
auts = nx.isomorphism.GraphMatcher(D,D,node_match=lambda l,r:l==r,edge_match=lambda l,r:l==r)
assert sum(1 for _ in auts.isomorphisms_iter()) == 1

# Exact integer traces and sums of entries; powers through the matrix order suffice by Newton/Cayley-Hamilton.
def walk_data(H):
    nodes = sorted(H); N = len(nodes)
    m = sp.Matrix([[int(H.has_edge(i,j)) for j in nodes] for i in nodes]).to_DM()
    r = m; out = []
    for j in range(N):
        rows = r.to_list(); out.append((sum(rows[i][i] for i in range(N)),sum(map(sum,rows))))
        if j+1 < N: r = r*m
    return out


def without(H,*holes):
    return H.subgraph(set(H)-set(holes))


assert walk_data(G) == walk_data(K)
assert all(walk_data(without(G,v)) == walk_data(without(K,v)) for v in V)
assert all(sorted(dict(without(G,v).degree()).values()) == sorted(dict(without(K,v).degree()).values()) for v in V)


def degree_hist(H):
    return tuple(sorted(dict(H.degree()).values()))


def hist_monomial(v,w):
    return tuple(sorted(G.degree(i)-int(G.has_edge(i,v))-int(G.has_edge(i,w)) for i in X if i not in (v,w)))


J = A.symmetric_difference({k[v] for v in A})
L = A.symmetric_difference({t[v] for v in A}) - J
for orbit in (range(7),range(7,14)):
    coeff = Counter()
    for v in J.intersection(orbit):
        for w in L:
            coeff[hist_monomial(v,w)] += (1 if v in A else -1)*(1 if w in A else -1)
    nonzero = sum(c!=0 for c in coeff.values())
    print('nonzero signed degree-profile coefficients:', nonzero)
    assert nonzero == (0 if balanced else 8)


@lru_cache(None)
def deletion(pair):
    return without(G,*pair).copy()


def same(x,y,v,b):
    return nx.is_isomorphic(deletion(tuple(sorted((x,y)))),deletion(tuple(sorted((v,b)))))


print('H1 rank:', rank, '; QA: yes; noncut: odd triangle; single-card walk and degree tests tie:', len(V))
if not balanced:
    assert all(degree_hist(without(G,u,k.index(0))) != degree_hist(without(G,0,b)) for b in V if b!=0)
    def adjacent_eights(H):
        return sum(H.degree(v)==8 and H.degree(w)==8 for v,w in H.edges())
    assert [adjacent_eights(without(H,0)) for H in (G,K)] == [4,2]
for v in V[:14]:
    row_u = [b for b in V if b!=v and same(u,k.index(v),v,b)]
    row_a = [c for c in V if c!=v and same(a,k[v],v,c)]
    pairs = [(b,c) for b in row_u for c in row_a if b!=c and G.has_edge(b,c)]  # au is an edge
    print(v, row_u, row_a, pairs)
    assert not row_u and not row_a
