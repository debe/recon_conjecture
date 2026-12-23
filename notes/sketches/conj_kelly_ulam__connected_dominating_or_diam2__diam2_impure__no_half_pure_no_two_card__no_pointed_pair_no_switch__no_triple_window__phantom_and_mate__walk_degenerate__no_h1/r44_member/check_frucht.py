#!/usr/bin/env python3
"""r44: exercise the 'not in class' branch of c_TW on a graph where the answer is predicted
by hand. Frucht graph: cubic, asymmetric. If its pointed structures are pairwise
non-isomorphic, then for every triple (u,v,w) the triple itself lies in T1 (regular graph:
every p1 is inside the degree window; (u,v,w) is not its own mate), so |T1| >= |T2| = 1 and
the graph is NOT in pointed_triple_window. (Frucht fails C0; this is an evaluator test only.)"""
import networkx as nx
from eval_leaf import Gr, Ctx, c_TW, c_PH, c_P, c_SW, c_PP, c_GLUE, c_C0

G = Gr.from_nx(nx.frucht_graph(), 'Frucht')
ctx = Ctx(G)
rep, tt1, tt2, m1, m2 = ctx.triples()
print('|Aut| =', ctx.order, ' doubly pointed card classes:', len(m2), 'of', G.n * (G.n - 1) * (G.n - 2), 'triples;',
      'max class size', max(len(v) for v in m2.values()))
print('C0', c_C0(ctx))
for nm, f in (('P', c_P), ('GLUE', c_GLUE), ('PP', c_PP), ('SW', c_SW), ('TW', c_TW), ('PH', c_PH)):
    print(nm, 'in_class =', f(ctx))
