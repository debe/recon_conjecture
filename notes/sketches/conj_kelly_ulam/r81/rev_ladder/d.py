# checked classes P (pure_degree_class) and D (level_half_pure) for S-v, via isomorphism invariants of 2-cards (sound one way: unequal => non-iso)
import numpy as np,sys
from collections import defaultdict
D='/home/db/repositories/recon_conjecture/notes/sketches/conj_kelly_ulam/r81/ladder/data/'
from a_dec import dec
fn=sys.argv[1];lo,hi=int(sys.argv[2]),int(sys.argv[3])
for ix,s in list(enumerate(open(D+fn).read().split()))[lo:hi]:
    S=np.array(dec(s));N=len(S);k=S[0].sum();tab={}
    # invariant of S-T: sorted per-vertex (deg, tri, K4), refined once by neighbour multiset
    I=np.eye(N,dtype=np.int64)
    T=[(a,b,c) for a in range(N) for b in range(a+1,N) for c in range(b+1,N)]
    for i in range(0,len(T),500):
        ch=T[i:i+500];m=np.ones((len(ch),N),dtype=np.int64)
        for q,x in enumerate(ch): m[q,list(x)]=0
        B=S[None]*m[:,:,None]*m[:,None,:]
        d=B.sum(2);C=B@B;tr=(C*B).sum(2)
        W=(B*C*C)@B; w2=(W*B).sum(2); w3=((B*C*(C-1))).sum(2)
        h=(d*1000003+tr*10007+w2*101+w3*7+(d-m*0)**3)%(2**31-1)*m
        for r in range(3):
            f1=((h*h)%(2**31-1)*3+h*5)%(2**31-1);g=(B@f1[:,:,None])[:,:,0]%(2**31-1);g2=((C*(1-B))@h[:,:,None])[:,:,0]%(2**31-1);h=(h*31+g+g2*11)%(2**31-1)*m
        hh=np.sort(h,1)
        for q,x in enumerate(ch): tab[x]=hash(hh[q].tobytes())
    pv=[];dv=[]
    for v in range(N):
        V=[x for x in range(N) if x!=v];deg={x:k-S[v,x] for x in V};inv=lambda x,y:tab[tuple(sorted((v,x,y)))]
        P=False;Dq=False
        for dd in (k-1,k):
            cl=[x for x in V if deg[x]==dd];s=[set(),set()]
            for x in cl:
                for y in V:
                    if y!=x: s[S[x,y]].add(inv(x,y))
            if not s[0]&s[1]: P=True
            for u in cl:
                if all(all(inv(u,y) not in s[0] for y in V if y!=u and S[u,y] and deg[y]==j+1) or all(inv(u,y) not in s[1] for y in V if y!=u and not S[u,y] and deg[y]==j) for j in range(k+1)): Dq=True;break
        pv.append(P);dv.append(Dq)
    print(fn,ix,'in P for',sum(pv),'of',N,'v; in D for',sum(dv),flush=True)
