# Lemma S9 on explicit products J0[P_m]: U = W - (two ends of one block) satisfies (SR), i.e.
# every isomorphism J[U] -> J[V] whose complement W - V is a non-adjacent pair is the
# restriction of an automorphism.  Also prints |Aut J| against 2^N0 * |Aut J0|.
from check_split_rigid import embeddings
from check_S7_blocks import lex
def path(m): return [(i,i+1) for i in range(m-1)]
ASYM6=[(0,1),(1,2),(2,3),(3,4),(1,5),(2,5)]          # asymmetric graph on 6 vertices
def aut_order(edges,n):
    adj=[[0]*n for _ in range(n)]
    for a,b in edges: adj[a][b]=adj[b][a]=1
    return len(embeddings(adj,n,list(range(n))))
if __name__=='__main__':
    for name,J0,n0,m in (('P5[P4]',path(5),5,4),('P4[P5]',path(4),4,5),('ASYM6[P4]',ASYM6,6,4),('P3[P6]',path(3),3,6)):
        n,adj=lex(J0,n0,path(m),m)
        auts=embeddings(adj,n,list(range(n)))
        a0=aut_order(J0,n0)
        assert len(auts)==2**n0*a0, (len(auts),a0)
        for b in range(n0):
            z,w=m*b,m*b+m-1
            U=[u for u in range(n) if u not in (z,w)]
            embs=embeddings(adj,n,U)
            restr={tuple(g[u] for u in U) for g in auts}
            bad=0
            for e in embs:
                if e in restr: continue
                v1,v2=[v for v in range(n) if v not in set(e)]
                if adj[v1][v2]==0: bad+=1
            print(name,'N=',n,'|Aut|=',len(auts),'=2^%d*%d'%(n0,a0),'block',b,'embeddings',len(embs),
                  'non-extendable',sum(1 for e in embs if e not in restr),'of which complement matches:',bad)
            assert bad==0
    print('Lemma S9 controls: PASS')
