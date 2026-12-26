# bounded random search: tau-invariant graphs in the regime of deg_inner_instance_ind,
# diam G = diam Gc = 2, H1, MG cyclic, and WDCond FAILING (needed to escape the leaf's WD clause).
import sys, random, itertools, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from sympy import Matrix
from review_wd import wd_fails
random.seed(7)
stats=dict(tried=0,regime=0,wdfail=0)
t0=time.time()
while time.time()-t0<480:
    p=random.choice([7,8,9]); f=random.choice([0,0,1,2]); n=2*p+f
    tau=lambda x: (x+p if x<p else x-p) if x<2*p else x
    E=set()
    q=random.choice([0.3,0.5,0.7])
    probs={'0':(1-q)**2,'s':q*(1-q),'c':q*(1-q),'sc':q*q}
    for i in range(p):
        if random.random()<q: E.add((i,i+p))
    for i,j in itertools.combinations(range(p),2):
        tt=random.choices(list(probs),weights=list(probs.values()))[0]
        if 's' in tt: E|={(i,j),(i+p,j+p)}
        if 'c' in tt: E|={(i,j+p),(i+p,j)}
    for x in range(2*p,n):
        for i in range(p):
            if random.random()<q: E|={(x,i),(x,i+p)}
        for y in range(x+1,n):
            if random.random()<q: E.add((x,y))
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
    stats['tried']+=1
    deg=[G.degree(x) for x in range(n)]; D=len(set(deg))
    if D<2 or 4*D+1>n: continue
    if not nx.is_connected(G) or not nx.is_connected(nx.complement(G)): continue
    if nx.diameter(G)>2 or nx.diameter(nx.complement(G))>2: continue
    A=Matrix(n,n,lambda a,b:1 if G.has_edge(a,b) else 0)
    w=[Matrix([1]*n)]
    for k in range(n): w.append(A*w[-1])
    kry=Matrix.hstack(*w).rank()
    if 1+3*D+kry>n: continue
    inds=[Matrix([1 if deg[x]==d else 0 for x in range(n)]) for d in sorted(set(deg))]
    ns=Matrix.hstack(*(w+inds)).T.nullspace()
    if not all(all(v[tau(x)]==-v[x] for x in range(n)) for v in ns): continue
    stats['regime']+=1
    adj=lambda a,b:G.has_edge(a,b)
    Q=wd_fails(adj,n,[tau(x) for x in range(n)])
    if Q is not None:
        stats['wdfail']+=1
        print('WD-FAIL regime graph',n,p,f,D,kry,nx.to_graph6_bytes(G,header=False).decode().strip(),Q,flush=True)
        break
print(stats)
