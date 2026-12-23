# Same hand-built graphs J0[P4]. For R inside one block (all subsets), and a few R across
# blocks: h.e. and split-rigid tests for U = W - R, where "complement matches" now means
# J[W - V] is isomorphic to J[R] (any |R|). One path P_12 as a second named example.
import itertools
from check_split_rigid import lexP4, embeddings
def iso_small(adj,X,Y):
    X=list(X); Y=list(Y)
    if len(X)!=len(Y): return False
    for p in itertools.permutations(Y):
        if all(adj[X[i]][X[j]]==adj[p[i]][p[j]] for i in range(len(X)) for j in range(i)): return True
    return False
def test(adj,n,auts,R,label):
    src=[u for u in range(n) if u not in R]
    embs=embeddings(adj,n,src)
    restr={tuple(g[u] for u in src) for g in auts}
    nonext=[e for e in embs if e not in restr]
    ns=0
    for e in nonext:
        comp=[v for v in range(n) if v not in e]
        if iso_small(adj,R,comp): ns+=1
    tag='H.E.' if not nonext else ('SPLIT-RIGID' if ns==0 else '')
    print('  R=%s: embeddings=%d non-extendable=%d with matching complement=%d %s'%(label,len(embs),len(nonext),ns,tag))
def run(name,J0edges,n0,extra=()):
    n,adj=lexP4(J0edges,n0)
    auts=embeddings(adj,n,list(range(n)))
    print(name,'N=',n,'|Aut|=',len(auts))
    for b in ([1] if n0==4 else [0]):
        for k in (1,2,3,4):
            for S in itertools.combinations(range(4),k):
                if tuple(3-i for i in reversed(S))<S: continue
                test(adj,n,auts,[4*b+i for i in S],'block %d positions %s'%(b,S))
    for R,lab in extra: test(adj,n,auts,R,lab)
if __name__=='__main__':
    run('P4[P4]',[(0,1),(1,2),(2,3)],4,extra=[([4,7,8,11],'ends of blocks 1 and 2'),([4,7,0,3],'ends of blocks 1 and 0'),([5,6,9,10],'middles of blocks 1 and 2'),([4,7,9,10],'ends of 1, middles of 2')])
    run('C5[P4]',[(i,(i+1)%5) for i in range(5)],5,extra=[([0,3,4,7],'ends of blocks 0 and 1'),([0,3,8,11],'ends of blocks 0 and 2')])
    # path P_12
    n=12; adj=[[1 if abs(i-j)==1 else 0 for j in range(n)] for i in range(n)]
    auts=embeddings(adj,n,list(range(n))); print('P_12 |Aut|=',len(auts))
    for R in ([0,11],[0,1],[5,6],[0,5],[0,1,10,11],[0,6]):
        test(adj,n,auts,R,str(R))
