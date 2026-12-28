from ev import *
from networkx.generators.atlas import graph_atlas_g
from collections import Counter
import random
def pt(G):
    w=W(G); f=set(w.wmf()); r={x for x in range(w.n) if wr_witness(w.A,x) is None}
    return f,r
if sys.argv[1]=='atlas':
    c=Counter(); ex={}
    for G in graph_atlas_g():
        if len(G)<3: continue
        G=nx.convert_node_labels_to_integers(G); f,r=pt(G)
        for x in range(len(G)):
            k=(x in f,x in r); c[k]+=1; ex.setdefault(k,(nx.to_graph6_bytes(G,header=False).decode().strip(),x))
    print("(WMF at t, WR at t):",dict(c),ex)
else:
    for name,G in [('CE12',g6('KqIUVHqMSxHq')),('DT',g6('NrhP_FrNXbFzNo~C^`?')),('DTS',g6('NqK{QHylVw^`rLrp`wo'))]:
        f,r=pt(G); print(name,'WMF at',sorted(f),'WR at',sorted(r),flush=True)
