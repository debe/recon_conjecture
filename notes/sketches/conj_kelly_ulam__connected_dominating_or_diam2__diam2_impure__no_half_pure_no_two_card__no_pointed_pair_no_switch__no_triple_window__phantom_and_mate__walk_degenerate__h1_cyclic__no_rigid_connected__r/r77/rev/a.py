from ev import *
G=nx.circulant_graph(19,[1,2,3,4,5]);G.remove_node(0);G=nx.convert_node_labels_to_integers(G)
w=W(G); print('A WMF at',w.wmf())
print('A WR at',[x for x in range(18) if wr_witness(w.A,x) is None], 'DWC1',dwc1(G))
for nm_,s in [('CE12','KqIUVHqMSxHq'),('DT','NrhP_FrNXbFzNo~C^`?'),('DTS','NqK{QHylVw^`rLrp`wo')]:
    G=g6(s); inv,k=h1inv(G); print(nm_,'dimker',k,'DWC1',k<=1,'WD',wd(G,inv))
