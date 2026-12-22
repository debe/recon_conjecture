# Graph-world controls for the twin padding G(a,c) = K + a twins on A + c twins on C
# (notebook Theorems 1 and 2).  Hand-built graphs only.  No seed exists here (that would be a
# counterexample to the reconstruction conjecture); the controls exercise each step of the
# proofs on graphs where the answer is known.
import networkx as nx
from cstruct import *

def to_nx(S):
    M, _ = S
    g = nx.Graph(); g.add_nodes_from(range(len(M)))
    g.add_edges_from((i, j) for i in range(len(M)) for j in range(i) if M[i][j])
    return g

def levels(name, S, A, C, lv):
    k = len(S[1])
    X, Y = bicolour(S, A, C), bicolour(S, C, A)
    print(f'{name}: k={k}, |Aut K|={count_isos(S, S, 10000)}, A in Aut.C: '
          f'{iso(bicolour(S, A, set()), bicolour(S, C, set()))}, coloured cards in common: '
          f'{common_cards(X, Y)}/{k}, exchanging automorphism: {iso(X, Y)}')
    for (a, c) in lv:
        G = add_twins(S, [(a, A, 0), (c, C, 0)])
        H = add_twins(S, [(a, C, 0), (c, A, 0)])
        i1 = iso(G, H)
        i2 = nx.is_isomorphic(to_nx(G), to_nx(H))      # independent check of cstruct.iso
        assert i1 == i2
        print(f'   level ({a},{c}), order {len(G[1])}: G(a,c) iso G(c,a): {i1}; common cards '
              f'{common_cards(G, H)}/{len(G[1])}')

LV = [(1, 0), (2, 0), (2, 1), (3, 1), (3, 2)]

# Control 1 (achiral): K = C5, C = {0,1,2}, A = {2,3,4}; the reflection i -> 4-i exchanges A, C.
C5 = from_edges(5, [(i, (i + 1) % 5) for i in range(5)])
levels('C5, A={2,3,4}, C={0,1,2}', C5, {2, 3, 4}, {0, 1, 2}, LV)

# Control 2 (chiral, Aut = Z3, orbit hypothesis holds): the 12-vertex graph of round 35
# (t_i t_{i+1}, t_i u_i, u_i v_i, v_i t_{i+1}, u_i l_i), C = {t0}, A = {t1}.
def K12():
    t = lambda i: i % 3; u = lambda i: 3 + i % 3; v = lambda i: 6 + i % 3; l = lambda i: 9 + i % 3
    E = []
    for i in range(3):
        E += [(t(i), t(i + 1)), (t(i), u(i)), (u(i), v(i)), (v(i), t(i + 1)), (u(i), l(i))]
    return from_edges(12, E)
levels('K12 (Aut Z3), A={t1}, C={t0}', K12(), {1}, {0}, LV)

# Control 3 (x ~ y in S by a rotation, but no exchange): S = K12, x = l0, y = l1,
# K = S - l0 - l1, A = {u0}, C = {u1}.  Theorem 2(i) predicts G(2,1) iso G(1,2) (x, y similar in
# S) and G(3,2) not iso G(2,3) (no automorphism of S exchanges x and y).
M, _ = K12()
keep = [i for i in range(12) if i not in (9, 10)]
B = ([[M[i][j] for j in keep] for i in keep], [0] * 10)
levels('K12 - l0 - l1, A={u0}, C={u1}', B, {keep.index(3)}, {keep.index(4)}, [(1, 0), (1, 1), (2, 1), (3, 1), (3, 2)])
