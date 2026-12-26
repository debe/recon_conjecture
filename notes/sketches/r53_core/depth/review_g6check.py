import networkx as nx
G = nx.from_graph6_bytes(b"TQQ@OgA?OA?OryrtO?Q?A_?P?A@_?WX`brKB")
K = nx.from_graph6_bytes(b"TK`@OgA?OA?OryrtO?Q?A_?P?A@_?WX`brKB")
n = G.number_of_nodes(); T = lambda x: x ^ 1 if x < 18 else x
rep = lambda x: min(x, T(x))
print(n, all(G.has_edge(T(x), T(y)) == G.has_edge(x, y) for x in range(n) for y in range(n)))
Q = {frozenset((0, 2)), frozenset((0, 4))}  # A0=pair0 -> vertex 0, R0=pair1 -> 2, Rp0=pair2 -> 4
D = lambda x, y: rep(x) != rep(y) and frozenset((rep(x), rep(y))) in Q
print(all(K.has_edge(x, y) == (G.has_edge(x, y) != D(x, y)) for x in range(n) for y in range(n) if x != y))
# Q subset of Mg (reps, x<tau x, antisymmetric nonzero)
print(all(G.has_edge(a, b) != G.has_edge(a, T(b)) for a, b in [(0, 2), (0, 4)]))
print("cards iso:", sum(any(nx.is_isomorphic(G.subgraph(set(range(n)) - {v}), K.subgraph(set(range(n)) - {u})) for u in range(n)) for v in range(n)))
