# Claim 1(b) on hand-built graphs: G(2k+2, k+1) iso G(k+1, 2k+2)  <=>  (K; A, C) achiral.
# Includes cases with T_A, T_C non-empty and with twins inside K.  The padded isomorphism is
# decided twice: by cstruct.iso and by the repository's canonical form (tools/search).
import os, sys
import networkx as nx
from cstruct import *
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), *(['..'] * 5)))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'search'))
from small_graphs import canon

def to_nx(S):
    M, _ = S
    g = nx.Graph(); g.add_nodes_from(range(len(M)))
    g.add_edges_from((i, j) for i in range(len(M)) for j in range(i) if M[i][j])
    return g

def K12():
    t = lambda i: i % 3; u = lambda i: 3 + i % 3; v = lambda i: 6 + i % 3; l = lambda i: 9 + i % 3
    E = []
    for i in range(3):
        E += [(t(i), t(i + 1)), (t(i), u(i)), (u(i), v(i)), (v(i), t(i + 1)), (u(i), l(i))]
    return from_edges(12, E)

P4 = from_edges(4, [(0, 1), (1, 2), (2, 3)])
S3 = from_edges(4, [(0, 1), (0, 2), (0, 3)])
S4 = from_edges(5, [(0, 1), (0, 2), (0, 3), (0, 4)])
C5 = from_edges(5, [(i, (i + 1) % 5) for i in range(5)])
C6 = from_edges(6, [(i, (i + 1) % 6) for i in range(6)])
SP = from_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5)])        # path 0..4 plus leaf 5 at 1
DS = from_edges(5, [(0, 1), (0, 2), (2, 3), (2, 4)])                # double star, centres 0 and 2
cases = [
    ('P4 A={0} C={3}', P4, {0}, {3}), ('P4 A={0} C={1}', P4, {0}, {1}),
    ('P4 A={0,1} C={2,3}', P4, {0, 1}, {2, 3}), ('P4 A={0,1} C={1,2}', P4, {0, 1}, {1, 2}),
    ('P4 A={1} C={2} (T_A, T_C non-empty)', P4, {1}, {2}),
    ('K13 A={1} C={2}', S3, {1}, {2}), ('K13 A={0} C={1}', S3, {0}, {1}),
    ('K13 A={1,2} C={2,3}', S3, {1, 2}, {2, 3}),
    ('K14 A={0} C={1} (T_A of size 3)', S4, {0}, {1}),
    ('C5 A={0} C={1}', C5, {0}, {1}), ('C5 A={0,1} C={2,3}', C5, {0, 1}, {2, 3}),
    ('C6 A={0,1} C={1,2}', C6, {0, 1}, {1, 2}), ('C6 A={0,1} C={2,4}', C6, {0, 1}, {2, 4}),
    ('spider A={0} C={5}', SP, {0}, {5}), ('spider A={0} C={4}', SP, {0}, {4}),
    ('double star A={0} C={2} (T_A, T_C non-empty)', DS, {0}, {2}),
    ('K12 A={t1} C={t0}', K12(), {1}, {0}), ('K12 A={t0,u0} C={t1,u1}', K12(), {0, 3}, {1, 4}),
]
bad = 0
for name, S, A, C in cases:
    k = len(S[1])
    ach = iso(bicolour(S, A, C), bicolour(S, C, A))
    a, c = 2 * k + 2, k + 1
    G = add_twins(S, [(a, A, 0), (c, C, 0)])
    H = add_twins(S, [(a, C, 0), (c, A, 0)])
    p1 = iso(G, H)
    p2 = canon(to_nx(G)) == canon(to_nx(H))
    ok = (p1 == p2 == ach)
    bad += not ok
    print(f'{name}: achiral {ach}; P(2k+2,k+1) by cstruct {p1}, by canon {p2}; agree {ok}')
print('disagreements:', bad)
