"""Named candidates for a C0 graph in PR-plus minus PR: strongly regular graphs minus a vertex."""
import sys, itertools
import networkx as nx
sys.dont_write_bytecode = True
import calib


def paley(q):
    sq = {(x * x) % q for x in range(1, q)}
    G = nx.Graph(); G.add_nodes_from(range(q))
    G.add_edges_from((a, b) for a in range(q) for b in range(a + 1, q) if (b - a) % q in sq)
    return G


def minus_vertex(G, x=None):
    G = nx.convert_node_labels_to_integers(G)
    x = 0 if x is None else x
    return G.subgraph([w for w in G if w != x]).copy()


def clebsch():
    V = [v for v in itertools.product((0, 1), repeat=4)]
    G = nx.Graph(); G.add_nodes_from(V)
    for a in V:
        for b in V:
            d = sum(x != y for x, y in zip(a, b))
            if d in (1, 4) and a < b:
                G.add_edge(a, b)
    return G  # srg(16,5,0,2)


which = sys.argv[1]
if which == "paley9":
    calib.report("K3xK3 (Paley 9) minus a vertex", minus_vertex(nx.cartesian_product(nx.complete_graph(3), nx.complete_graph(3))))
elif which == "paley13":
    calib.report("Paley 13 minus a vertex", minus_vertex(paley(13)))
elif which == "clebsch":
    calib.report("Clebsch minus a vertex", minus_vertex(clebsch()))
elif which == "rook4":
    calib.report("K4xK4 minus a vertex", minus_vertex(nx.cartesian_product(nx.complete_graph(4), nx.complete_graph(4))))
