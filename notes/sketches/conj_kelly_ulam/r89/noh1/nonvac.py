# Non-vacuity of the corank-two normal form: random attachments of a hub R to A+-,B+- (no enumeration).
import random, networkx as nx, sys
from sympy import Matrix
from collections import Counter
P=(1<<61)-1
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]%P),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=pow(M[r][c],-1,P)
        M[r]=[x*inv%P for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]: f=M[i][c]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        r+=1
    return r
def corank(G,V):
    w=[1]*len(V); rows=[]; ix={v:i for i,v in enumerate(V)}
    for _ in V:
        rows.append(w); w=[sum(w[ix[u]] for u in G[v])%P for v in V]
    return len(V)-rank(rows)
def build(p,q,r,rng):
    G=nx.Graph(); Ap=[('A',1,i) for i in range(p)];Am=[('A',-1,i) for i in range(p)]
    Bp=[('B',1,i) for i in range(q)];Bm=[('B',-1,i) for i in range(q)];R=[('R',0,i) for i in range(r)]
    G.add_nodes_from(Ap+Am+Bp+Bm+R)
    for X,Y in ((Ap,Bm),(Am,Bp)): G.add_edges_from((x,y) for x in X for y in Y)
    # inside A, B: a random permutation-type matching across halves keeps a, b eigen-like
    for X,Y in ((Ap,Am),(Bp,Bm)):
        s=list(range(len(X)));rng.shuffle(s);G.add_edges_from((X[i],Y[s[i]]) for i in range(len(X)))
    for v in R:
        for X,Y in ((Ap,Am),(Bp,Bm)):
            k=rng.randint(0,len(X)); G.add_edges_from((v,x) for x in rng.sample(X,k)+rng.sample(Y,k))
    G.add_edges_from((R[i],R[j]) for i in range(r) for j in range(i) if rng.random()<.5)
    K=G.copy()
    for X,Y,Z,T in ((Ap,Bm,Am,Bp),):
        K.remove_edges_from([(x,y) for x in X for y in Y]+[(x,y) for x in Z for y in T])
        K.add_edges_from([(x,y) for x in X for y in T]+[(x,y) for x in Z for y in Y])
    return G,K
rng=random.Random(89)
for p,q,r in ((2,2,6),(3,3,8),(3,3,12),(4,3,10)):
    c=Counter();ex=None
    for _ in range(20):
        G,K=build(p,q,r,rng);V=list(G); c[corank(G,V)]+=1
        if corank(G,V)==2 and ex is None: ex=(G,K)
    if ex:
        G,K=ex;V=list(G)
        prof=set()
        wl=[tuple([1]*len(V))];ix={v:i for i,v in enumerate(V)};w=[1]*len(V)
        for _ in V: w=[sum(w[ix[u]] for u in G[v]) for v in V]; wl.append(tuple(w))
        d=len(set(zip(*wl)))
        cov=sum(nx.is_isomorphic(G.subgraph(set(V)-{x}),K.subgraph(set(V)-{x})) for x in V)
        gc=nx.complement(G)
        print(p,q,r,'coranks',dict(c),'distinct profiles',d,'of',len(V),'iso',nx.is_isomorphic(G,K),'cards agree',cov,'diam',nx.diameter(G),nx.diameter(gc) if nx.is_connected(gc) else None)
    else: print(p,q,r,dict(c))
