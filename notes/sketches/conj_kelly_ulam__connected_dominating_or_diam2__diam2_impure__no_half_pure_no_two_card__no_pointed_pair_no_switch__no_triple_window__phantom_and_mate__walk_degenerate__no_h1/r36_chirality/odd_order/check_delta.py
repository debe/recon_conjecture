"""Formula check for Theorem 10 (identities E1, E2) on one hand-built two-component
pair-coloured graph. No enumeration of graphs: one explicit structure, all its vertex subsets."""
import itertools
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_node_match
nm = categorical_node_match('c', None)

def colour(G, A, C):
    H = G.copy()
    for v in H: H.nodes[v]['c'] = (v in A, v in C)
    return H
def bar(H):
    B = H.copy()
    for v in B: B.nodes[v]['c'] = (H.nodes[v]['c'][1], H.nodes[v]['c'][0])
    return B
def iso(H1, H2): return GraphMatcher(H1, H2, node_match=nm).is_isomorphic()

# component 1: a 6-vertex graph, component 2: a 5-vertex graph, both with chiral colourings
K1 = nx.Graph([(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (2, 5)])
A1, C1 = {0, 5}, {4, 2}
K2 = nx.relabel_nodes(nx.Graph([(0, 1), (1, 2), (2, 3), (3, 4), (1, 3)]), lambda v: v + 10)
A2, C2 = {10, 11}, {12, 14}
X1, X2 = colour(K1, A1, C1), colour(K2, A2, C2)
print('X1 chiral:', not iso(X1, bar(X1)), ' X2 chiral:', not iso(X2, bar(X2)))
J = nx.union(K1, K2)
P = colour(J, A1 | A2, C1 | C2)        # ordered representative of P
Pp = colour(J, A1 | C2, C1 | A2)       # ordered representative of P'

def conn_subs(X):
    out = []
    for k in range(1, X.number_of_nodes() + 1):
        for U in itertools.combinations(X.nodes, k):
            S = X.subgraph(U)
            if nx.is_connected(S): out.append(S)
    return out
subs1, subs2 = conn_subs(X1), conn_subs(X2)
types = []
for S in subs1 + subs2:
    if not any(iso(S, T) for T in types): types.append(S.copy())
def s(subs, Q): return sum(1 for S in subs if S.number_of_nodes() == Q.number_of_nodes() and iso(S, Q))
d1 = [s(subs1, Q) - s(subs1, bar(Q)) for Q in types]
d2 = [s(subs2, Q) - s(subs2, bar(Q)) for Q in types]
print('connected types:', len(types), ' nonzero delta_1:', sum(1 for x in d1 if x), ' nonzero delta_2:', sum(1 for x in d2 if x))

def count(Pord, Q, Qp):
    """number of U with Pord[U] of pair-coloured type [Q u Q']"""
    target = nx.disjoint_union(Q, Qp)
    tb = bar(target); n = target.number_of_nodes(); c = 0
    for U in itertools.combinations(Pord.nodes, n):
        S = Pord.subgraph(U)
        if S.number_of_edges() == target.number_of_edges() and (iso(S, target) or iso(S, tb)): c += 1
    return c
n1, n2 = K1.number_of_nodes(), K2.number_of_nodes()
checked = bad = 0
pairs = [(i, j) for i in range(len(types)) for j in range(i, len(types))
         if types[i].number_of_nodes() + types[j].number_of_nodes() < n1 + n2
         and (d1[i] or d2[i]) and (d1[j] or d2[j])]
pairs.sort(key=lambda ij: -(abs(d1[ij[0]] * d2[ij[1]]) + abs(d1[ij[1]] * d2[ij[0]])))
for (i, j) in pairs[:60]:
    Q, Qp = types[i], types[j]
    lhs = count(P, Q, Qp) - count(Pp, Q, Qp)
    if i == j:
        rhs = d1[i] * d2[i]
    elif iso(Qp, bar(Q)):
        rhs = -d1[i] * d2[i]
    else:
        rhs = d1[i] * d2[j] + d1[j] * d2[i]
    checked += 1
    nonzero = nonzero + (1 if rhs else 0) if 'nonzero' in dir() else (1 if rhs else 0)
    if lhs != rhs:
        bad += 1; print('MISMATCH', i, j, lhs, rhs)
print('pairs checked:', checked, ' mismatches:', bad, ' pairs with nonzero right side:', nonzero)
