# section 1 'iff': mate of S-v at t  vs  R_vv=R_tt,N_v=N_t and equal triple multisets. atlas n<=7
import networkx as nx,numpy as np
from collections import Counter
from networkx.generators.atlas import graph_atlas_g
def allp(A,L=16):
    P=np.eye(len(A),dtype=object).astype(object);P=np.array([[int(x) for x in r] for r in P],dtype=object);o=[]
    for k in range(L): o.append(P);P=P.dot(A)
    return o
def pr(o,i): return tuple(X[i,i] for X in o)+tuple(X[i].sum() for X in o)
cnt=Counter();ex=[]
for g in graph_atlas_g():
    n=len(g)
    if n<4: continue
    A=np.array(nx.to_numpy_array(g,nodelist=range(n)).astype(int),dtype=object);o=allp(A);full=[pr(o,i) for i in range(n)]
    pd={}
    for v in range(n):
        k=[i for i in range(n) if i!=v];q=allp(A[np.ix_(k,k)]);pd[v]={i:pr(q,j) for j,i in enumerate(k)}
    for v in range(n):
        for t in range(v+1,n):
            mate=pd[v][t]==pd[t][v] and Counter(pd[v].values())==Counter(pd[t].values())
            tri=full[v]==full[t] and Counter((full[w],tuple(X[w,v] for X in o)) for w in range(n))==Counter((full[w],tuple(X[w,t] for X in o)) for w in range(n))
            cnt[(mate,tri)]+=1
            if mate!=tri and len(ex)<4: ex.append((nx.to_graph6_bytes(g,header=False).decode().strip(),v,t,mate,tri))
print(cnt,ex)
