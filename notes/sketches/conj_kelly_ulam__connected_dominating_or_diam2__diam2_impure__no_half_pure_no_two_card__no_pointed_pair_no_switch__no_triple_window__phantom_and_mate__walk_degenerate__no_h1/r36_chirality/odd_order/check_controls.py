"""Controls for r36 odd_order notebook. Two explicit hand-built structures; no enumeration,
no sampling.
Part A: Stockmeyer's 4-vertex tournament A_2 with classes Even/Odd (Claim 7).
Part B: the 19-vertex graph K = K'' + three pendants, |Aut K| = 3 (Example 6)."""
import itertools
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, DiGraphMatcher, categorical_node_match

def odd(k):
    while k % 2 == 0:
        k //= 2
    return k

# ---------- Part A ----------
V = [1, 2, 3, 4]
T = nx.DiGraph(); T.add_nodes_from(V)
for i in V:
    for j in V:
        if i != j and odd(j - i) % 4 == 1:
            T.add_edge(i, j)
print('A: arcs', sorted(T.edges()))
E, O = {2, 4}, {1, 3}
def col(Gr, A, C):
    H = Gr.copy()
    for v in H: H.nodes[v]['c'] = (v in A, v in C)
    return H
nm = categorical_node_match('c', None)
def deck_match(Gr, A, C, M):
    X, Y = col(Gr, A, C), col(Gr, C, A)
    left = [X.subgraph([u for u in X if u != z]) for z in X]
    right = [Y.subgraph([u for u in Y if u != z]) for z in Y]
    used = [False] * len(right); m = 0
    for L in left:
        for i, R in enumerate(right):
            if not used[i] and M(L, R, node_match=nm).is_isomorphic():
                used[i] = True; m += 1; break
    return m
print('A: coloured cards of (A_2;E,O) matched with cards of (A_2;O,E):', deck_match(T, E, O, DiGraphMatcher), 'of 4')
print('A: |Aut A_2| =', sum(1 for _ in DiGraphMatcher(T, T).isomorphisms_iter()))
ex = [m for m in DiGraphMatcher(col(T, E, O), col(T, O, E), node_match=nm).isomorphisms_iter()]
print('A: exchanging automorphisms:', len(ex))
for k in (1, 2, 3):
    cnt = Counter()
    reps = []
    for U in itertools.combinations(V, k):
        S = T.subgraph(U)
        for i, R in enumerate(reps):
            if DiGraphMatcher(S, R).is_isomorphic():
                cnt[i] += 1; break
        else:
            reps.append(S); cnt[len(reps) - 1] += 1
    print('A: k =', k, 'type multiplicities', sorted(cnt.values()))

# ---------- Part B ----------
def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
K2 = nx.Graph()
d = lambda i: ('d', i)
e = lambda i, j: ('e', i, j)
for i in range(4):
    for j in range(4):
        if i != j:
            K2.add_edge(d(i), e(i, j))
            K2.add_edge(e(i, j), e(j, i))
for p in itertools.permutations(range(4)):
    if sign(p) == 1:
        i, j, k, l = p
        K2.add_edge(e(i, j), e(j, k)); K2.add_edge(e(j, k), e(k, i)); K2.add_edge(e(k, i), e(i, j))
print('B: K\'\' vertices', K2.number_of_nodes(), 'edges', K2.number_of_edges(),
      'degrees', sorted(Counter(dict(K2.degree()).values()).items()))
auts2 = list(GraphMatcher(K2, K2).isomorphisms_iter())
print('B: |Aut K\'\'| =', len(auts2), ' induced perms on d all even:',
      all(sign([m[d(i)][1] for i in range(4)]) == 1 for m in auts2),
      ' distinct perms on d:', len({tuple(m[d(i)][1] for i in range(4)) for m in auts2}))
K = K2.copy()
c = lambda i: ('c', i)
for i in range(3): K.add_edge(c(i), d(i))
autsK = list(GraphMatcher(K, K).isomorphisms_iter())
print('B: K vertices', K.number_of_nodes(), ' |Aut K| =', len(autsK), ' connected', nx.is_connected(K))
A, C = {c(1)}, {c(0)}
print('B: a = c1 in Aut(K).c0:', any(m[c(0)] == c(1) for m in autsK),
      '; exchanging automorphism:', any(m[c(0)] == c(1) and m[c(1)] == c(0) for m in autsK))
X, Y = col(K, A, C), col(K, C, A)
left = {z: X.subgraph([u for u in X if u != z]) for z in X}
right = {z: Y.subgraph([u for u in Y if u != z]) for z in Y}
used = set(); matched = []
for z, L in left.items():
    for w, R in right.items():
        if w not in used and GraphMatcher(L, R, node_match=nm).is_isomorphic():
            used.add(w); matched.append((z, w)); break
print('B: coloured cards matched:', len(matched), 'of', K.number_of_nodes(), matched)
# Theorem 1(b): card types, multiplicities, parity of the automorphism group
cards = {z: K.subgraph([u for u in K if u != z]) for z in K}
classes = []
for z, F in cards.items():
    for cl in classes:
        if GraphMatcher(F, cards[cl[0]]).is_isomorphic():
            cl.append(z); break
    else:
        classes.append([z])
for cl in classes:
    F = cards[cl[0]]
    n_aut = sum(1 for _ in GraphMatcher(F, F).isomorphisms_iter())
    print('B: card class', cl[0], 'multiplicity', len(cl), '|Aut card| =', n_aut,
          '-> odd group and odd multiplicity' if n_aut % 2 == 1 and len(cl) % 2 == 1 else '')

# ---------- Part C: the 8-vertex tournament A_3 with classes Even/Odd (prediction of Theorem 2) ----------
V3 = list(range(1, 9))
T3 = nx.DiGraph(); T3.add_nodes_from(V3)
for i in V3:
    for j in V3:
        if i != j and odd(j - i) % 4 == 1:
            T3.add_edge(i, j)
assert T3.number_of_edges() == 28
E3, O3 = {2, 4, 6, 8}, {1, 3, 5, 7}
print('C: coloured cards of (A_3;E,O) matched with cards of (A_3;O,E):', deck_match(T3, E3, O3, DiGraphMatcher), 'of 8')
print('C: |Aut A_3| =', sum(1 for _ in DiGraphMatcher(T3, T3).isomorphisms_iter()),
      ' exchanging automorphisms:',
      sum(1 for _ in DiGraphMatcher(col(T3, E3, O3), col(T3, O3, E3), node_match=nm).isomorphisms_iter()))
for k in range(1, 8):
    cnt = Counter(); reps = []
    for U in itertools.combinations(V3, k):
        S = T3.subgraph(U)
        for i, R in enumerate(reps):
            if DiGraphMatcher(S, R).is_isomorphic():
                cnt[i] += 1; break
        else:
            reps.append(S); cnt[len(reps) - 1] += 1
    print('C: k =', k, 'types', len(reps), 'all multiplicities even:', all(v % 2 == 0 for v in cnt.values()),
          sorted(cnt.values()))
