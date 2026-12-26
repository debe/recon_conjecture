import sys, networkx as nx
G = nx.from_graph6_bytes(open(sys.argv[1]).read().strip().encode()); n=G.number_of_nodes()
col=[0]*n; out=[]
for R in range(1,400):
    sig=[(col[x],tuple(sorted(col[y] for y in G[x]))) for x in range(n)]
    keys={s:i for i,s in enumerate(sorted(set(sig)))}; new=[keys[s] for s in sig]
    out.append(len(keys))
    if len(set(new))==len(set(col)): break
    col=new
print("colour-refinement classes after rounds 1..:", out)
