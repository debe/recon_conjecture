# Hand-built graphs J0[P4] (P4 substituted for every vertex of J0). For every 2-set R = {z,w}:
#  - is U = W - R homogeneously embedded (every iso J[U] -> J[V] extends to Aut J)?
#  - is U split-rigid (every iso J[U] -> J[V] with J[W-V] ~ J[R] extends to Aut J)?
# Also: card-rigidity at every vertex. No enumeration of graphs: the graphs are named below.
import sys, itertools
def lexP4(J0edges, n0):
    P4=[(0,1),(1,2),(2,3)]
    n=4*n0; adj=[[0]*n for _ in range(n)]
    for b in range(n0):
        for (i,j) in P4: adj[4*b+i][4*b+j]=adj[4*b+j][4*b+i]=1
    for (a,b) in J0edges:
        for i in range(4):
            for j in range(4): adj[4*a+i][4*b+j]=adj[4*b+j][4*a+i]=1
    return n,adj
def embeddings(adj,n,src):
    # all injective maps src[k] -> W preserving adjacency and non-adjacency (induced embeddings)
    out=[]
    def bt(img,used):
        k=len(img)
        if k==len(src): out.append(tuple(img)); return
        for c in range(n):
            if c in used: continue
            if all(adj[src[k]][src[j]]==adj[c][img[j]] for j in range(k)):
                img.append(c); used.add(c); bt(img,used); img.pop(); used.discard(c)
    bt([],set()); return out
def analyse(name,J0edges,n0):
    n,adj=lexP4(J0edges,n0)
    auts=embeddings(adj,n,list(range(n)))
    print(name,'N=',n,'|Aut|=',len(auts))
    # card rigidity
    rigid=[]
    for z in range(n):
        src=[u for u in range(n) if u!=z]
        embs=embeddings(adj,n,src)
        if len(embs)==len(auts): rigid.append(z)
    print('  card-rigid vertices:',rigid)
    autset=set(auts)
    # 2-sets up to Aut
    seen=set(); res=[]
    for z in range(n):
        for w in range(z+1,n):
            key=min(tuple(sorted((g[z],g[w]))) for g in auts)
            if key in seen: continue
            seen.add(key)
            src=[u for u in range(n) if u not in (z,w)]
            embs=embeddings(adj,n,src)
            restr={tuple(g[u] for u in src) for g in auts}
            nonext=[e for e in embs if e not in restr]
            def comp(e):
                r=[v for v in range(n) if v not in e]; return adj[r[0]][r[1]]
            nonext_split=[e for e in nonext if comp(e)==adj[z][w]]
            res.append(((z,w),adj[z][w],len(embs),len(nonext),len(nonext_split)))
    for r in res:
        (z,w),a,ne,nn,ns=r
        tag='SPLIT-RIGID' if ns==0 else ''
        if nn==0: tag='H.E.'
        print('  R=(block %d pos %d, block %d pos %d) adjacent=%d embeddings=%d non-extendable=%d non-extendable with matching complement=%d %s'%(z//4,z%4,w//4,w%4,a,ne,nn,ns,tag))
if __name__=="__main__":
    analyse('P4[P4]',[(0,1),(1,2),(2,3)],4)
if __name__=="__main__" and len(sys.argv)>1:
    analyse('C5[P4]',[(i,(i+1)%5) for i in range(5)],5)
