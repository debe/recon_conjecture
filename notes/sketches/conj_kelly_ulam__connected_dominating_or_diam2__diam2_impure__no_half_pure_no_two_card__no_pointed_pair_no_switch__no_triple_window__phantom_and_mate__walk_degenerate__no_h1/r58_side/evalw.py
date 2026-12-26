import sys
sys.path.insert(0, sys.argv[1])
import networkx as nx
import eval_leaf as E
H = nx.from_graph6_bytes(sys.argv[2].encode())
G = E.Gr.from_nx(H, 'r58 witness')
res = E.evaluate(G, budget=120)
for k, v in res.items():
    print(k, v if not isinstance(v, tuple) else (v[0], str(v[1])[:160]))
print(E.verdict(res))
