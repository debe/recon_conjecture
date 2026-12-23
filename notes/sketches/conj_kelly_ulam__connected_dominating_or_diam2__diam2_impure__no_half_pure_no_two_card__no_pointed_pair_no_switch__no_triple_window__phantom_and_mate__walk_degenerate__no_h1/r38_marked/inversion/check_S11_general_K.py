# Remark after Theorem S11: the hypotheses on K for the general form.
# For explicit K: primality (no module of size 2..|K|-1), |Aut K|, and the pairs {z,w} such that
# every isomorphism K-z-w -> K-v1-v2 with [v1~v2] = [z~w] is the restriction of an automorphism.
import itertools
from check_split_rigid import embeddings
def graph(edges,n):
    adj=[[0]*n for _ in range(n)]
    for a,b in edges: adj[a][b]=adj[b][a]=1
    return adj
def prime(adj,n):
    for k in range(2,n):
        for M in itertools.combinations(range(n),k):
            if all(len({adj[u][x] for x in M})==1 for u in range(n) if u not in M): return False
    return True
def sr_pairs(adj,n):
    auts=embeddings(adj,n,list(range(n))); out=[]
    for z,w in itertools.combinations(range(n),2):
        U=[u for u in range(n) if u not in (z,w)]
        restr={tuple(g[u] for u in U) for g in auts}
        ok=True
        for e in embeddings(adj,n,U):
            if e in restr: continue
            v1,v2=[v for v in range(n) if v not in set(e)]
            if adj[v1][v2]==adj[z][w]: ok=False; break
        if ok: out.append((z,w))
    return len(auts),out
if __name__=='__main__':
    path=lambda m: [(i,i+1) for i in range(m-1)]
    for name,edges,n in (('P4',path(4),4),('P5',path(5),5),('P7',path(7),7),
                         ('ASYM6 (path 0..4 plus 5~1,2)',[(0,1),(1,2),(2,3),(3,4),(1,5),(2,5)],6),
                         ('bull',[(0,1),(1,2),(2,0),(0,3),(1,4)],5),
                         ('C5',[(i,(i+1)%5) for i in range(5)],5)):
        adj=graph(edges,n); a,prs=sr_pairs(adj,n)
        print('%-30s prime=%s |Aut|=%d split-rigid pairs: %s'%(name,prime(adj,n),a,prs))

def iso_type(adj,S):
    # canonical form of the induced graph on S by brute force (|S| small)
    S=list(S); best=None
    for p in itertools.permutations(range(len(S))):
        key=tuple(adj[S[p[i]]][S[p[j]]] for i in range(len(S)) for j in range(i))
        if best is None or key<best: best=key
    return best
def connected(adj,n,comp=False):
    seen={0}; st=[0]
    while st:
        u=st.pop()
        for v in range(n):
            if v!=u and v not in seen and (adj[u][v]==1)!=comp: seen.add(v); st.append(v)
    return len(seen)==n
def sr_sets(adj,n):
    # all R (1 <= |R| <= n-1) such that U = W - R satisfies (SR); also the card-rigid vertices
    auts=embeddings(adj,n,list(range(n))); out=[]; rigid=[]
    for k in range(1,n):
        for R in itertools.combinations(range(n),k):
            U=[u for u in range(n) if u not in R]
            restr={tuple(g[u] for u in U) for g in auts}
            tR=iso_type(adj,R); ok=True; he=True
            for e in embeddings(adj,n,U):
                if e in restr: continue
                he=False
                if iso_type(adj,[v for v in range(n) if v not in set(e)])==tR: ok=False; break
            if ok: out.append(R)
            if k==1 and ok: rigid.append(R[0])
    return rigid,out
if __name__=='__main__':
    print()
    for name,edges,n in (('ASYM6 (path 0..4 plus 5~1,2)',[(0,1),(1,2),(2,3),(3,4),(1,5),(2,5)],6),
                         ('bull',[(0,1),(1,2),(2,0),(0,3),(1,4)],5),('P4',[(0,1),(1,2),(2,3)],4),
                         ('P6',[(i,i+1) for i in range(5)],6)):
        adj=graph(edges,n); rigid,sets=sr_sets(adj,n)
        print('%-30s connected=%s co-connected=%s card-rigid vertices=%s'%(name,connected(adj,n),connected(adj,n,True),rigid))
        print('    sets R with W-R satisfying (SR):',sets)
