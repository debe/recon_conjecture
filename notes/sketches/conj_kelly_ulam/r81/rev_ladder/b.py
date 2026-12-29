# all mates of S-v by exhaustion (mod-p walk profiles), several (S,v)
import numpy as np,itertools,sys
from collections import Counter
D='/home/db/repositories/recon_conjecture/notes/sketches/conj_kelly_ulam/r81/ladder/data/'
from a_dec import dec
p=1000003
jobs=[('sr251256.g6',0,23),('sr251256.g6',2,0),('sr251256.g6',9,3),('sr261034.g6',1,0)]
fn,ix,v=jobs[int(sys.argv[1])]
S=np.array(dec(open(D+fn).read().split()[ix]));n=len(S)-1
keep=[i for i in range(n+1) if i!=v];G=S[np.ix_(keep,keep)];low=S[v][keep]
def prof(Bs,L=10):
    P=np.broadcast_to(np.eye(n,dtype=np.int64),Bs.shape).copy();o=[]
    for k in range(L): o+=[np.diagonal(P,axis1=1,axis2=2).copy(),P.sum(2)%p];P=(P@Bs)%p
    return np.stack(o,2)
pg=prof(G[None].astype(np.int64))[0];ref=np.array(sorted(map(tuple,pg)))
res=Counter()
for t in range(n):
    add=[w for w in range(n) if w!=t and not G[t,w] and low[w]];rem=[w for w in range(n) if w!=t and G[t,w] and not low[w]]
    c=[]
    for r in range(min(len(add),len(rem))+1):
        for X in itertools.combinations(add,r):
            for Y in itertools.combinations(rem,r): c.append(X+Y)
    swap=tuple(add)+tuple(rem);m=[]
    for i in range(0,len(c),400):
        Bs=np.repeat(G[None].astype(np.int64),len(c[i:i+400]),0)
        for q,X in enumerate(c[i:i+400]):
            for w in X: Bs[q,t,w]^=1;Bs[q,w,t]^=1
        P=prof(Bs)
        # cheap filter: power traces
        ok=np.all(P.sum(1)%p==pg.sum(0)%p,axis=1)&np.all(P[:,t]==pg[t],axis=1)
        for q in np.nonzero(ok)[0]:
            if (np.array(sorted(map(tuple,P[q])))==ref).all(): m.append(c[i+q])
    res['mates=%s'%('{G,swap}' if sorted(map(sorted,m))==sorted([[],sorted(swap)]) else ('{G}' if m==[()] else 'OTHER'+str(len(m))))]+=1
print(fn,ix,v,'candidates at last t',len(c),dict(res))
