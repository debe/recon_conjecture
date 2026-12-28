from ev import *
from networkx.generators.atlas import graph_atlas_g
from collections import Counter
c=Counter(); ex={}
for G in graph_atlas_g():
    n=len(G)
    if n<3: continue
    G=nx.convert_node_labels_to_integers(G)
    w=W(G); a=bool(w.wmf()); A=w.A
    b=any(wr_witness(A,x) is None for x in range(n)); d=dwc1(G)
    inv,_=h1inv(G); e=wd(G,inv) if inv else False
    key=(n,'WMF' if a else '-','WR' if b else '-','DWC1' if d else '-','WD' if e else '-')
    c[key]+=1; ex.setdefault(key,nx.to_graph6_bytes(G,header=False).decode().strip())
    if a and not b: print("WMF not WR",key,nx.to_graph6_bytes(G,header=False))
for k in sorted(c): print(k,c[k],ex[k])
