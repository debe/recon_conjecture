import sys
from rv import *
n,tau,E,Q,nm=load(sys.argv[1]); A=adj(n,E); K=twist(A,tau,Q); V=list(range(n))
inv=lambda A:all(A[tau[x]][tau[y]]==A[x][y] for x in V for y in V)
print('involution',all(tau[tau[x]]==x for x in V),'aut G',inv(A),'aut K',inv(K))
orb=len({frozenset((x,tau[x])) for x in V})
print('orbits',orb,'exact rank',rank(h1rows(A)),'diam2 G, co-G',diam2(A),diam2(comp(A)))
R,B=signed(A,tau); _,C=signed(K,tau)
M=[[int(i!=j and B[i][j]!=0) for j in range(len(R))] for i in range(len(R))]
Qi={frozenset((R.index(min(a,tau[a])),R.index(min(b,tau[b])))) for a,b in Q}
print('Q in M',all(M[min(e)][max(e)] for e in Qi),'cut',iscut(R,M,Qi),'ties to 2p+1 (Cayley-Hamilton: all k)',ties_all(B,C))
print('K iso G',iso(K,V,A,V) is not None)
bl=[]; pin=0
for v in V:
    W=[x for x in V if x!=v]; L=list(isos(K,W,A,W))
    if L:
        bl.append(nm[v]); a=tau[v]; mn=a!=v and any(A[a][j]!=A[a][tau[j]] for j in V if j not in(v,a))
        st=Counter()
        for f in L:
            if a==v: continue
            c=next(x for x in W if f[x]==a)
            tears=[z for z in W if z not in(a,c,tau[c]) and f[tau[z]]!=tau[f[z]]]
            st[(('pinned' if f[a]==a else 'b=c' if f[a]==c else 'b!=c'),'b fixed' if tau[f[a]]==f[a] else 'b moved','c fixed' if tau[c]==c else 'c moved',len(tears))]+=1
        print('blind',nm[v],'maps',len(L),'matching nbr',mn,dict(st))
print('blind count',len(bl),bl)
# gluing identity values
def wr(A,k):
    w=[1]*n
    for _ in range(k): w=[sum(A[i][j]*w[j] for j in V) for i in V]
    return w
def odd(A,kmax):
    P=[[int(i==j) for j in V] for i in V]; out=[]
    for k in range(kmax+1):
        out.append([[P[x][y]-P[x][tau[y]] for y in V] for x in V]); P=mul(P,A)
    return out
G_,K_=odd(A,7),odd(K,7)
for l in range(3,7):
    T=[[sum(K_[k][x][y]*K_[l-k][x][y]-G_[k][x][y]*G_[l-k][x][y] for k in range(1,l)) for y in V] for x in V]
    row=[]
    for p in range(0,3):
        for q in range(1,3):
            g=wr(A,p); h=[sum(wr(A,a)[y]*wr(A,q-a)[y] for a in range(q+1)) for y in V]
            row.append(((p,q),sum(g[x]*h[y]*T[x][y] for x in V for y in V)//4))
    print('layerTwo l=',l,'nonzero',any(any(r) for r in T),row)
