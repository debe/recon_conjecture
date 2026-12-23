# Step (2) of Theorem S7 on three more named products J0[K]: is W - (one block) homogeneously
# embedded?  C5[P5], C6[P4] (J0 regular: expected yes) and P5[P4] (J0 a path: expected no).
from check_split_rigid import embeddings
def lex(J0edges,n0,Kedges,k):
    n=k*n0; adj=[[0]*n for _ in range(n)]
    for b in range(n0):
        for (i,j) in Kedges: adj[k*b+i][k*b+j]=adj[k*b+j][k*b+i]=1
    for (a,b) in J0edges:
        for i in range(k):
            for j in range(k): adj[k*a+i][k*b+j]=adj[k*b+j][k*a+i]=1
    return n,adj
def path(m): return [(i,i+1) for i in range(m-1)]
def cyc(m): return [(i,(i+1)%m) for i in range(m)]
if __name__=='__main__':
    for name,J0,n0,K,k in (('C5[P5]',cyc(5),5,path(5),5),('C6[P4]',cyc(6),6,path(4),4),('P5[P4]',path(5),5,path(4),4)):
        n,adj=lex(J0,n0,K,k)
        auts=embeddings(adj,n,list(range(n)))
        for b in ([0] if name[0]=='C' else [0,1,2]):
            U=[u for u in range(n) if u//k!=b]
            embs=embeddings(adj,n,U)
            restr={tuple(g[u] for u in U) for g in auts}
            print(name,'N=',n,'|Aut|=',len(auts),'block',b,': embeddings of J[W-M]=',len(embs),' non-extendable=',sum(1 for e in embs if e not in restr))
