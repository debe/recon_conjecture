# independent of series: evaluate resolvent (I-xA)^-1 at 3n+1 points mod two large primes; "exists S" reading asserted equal
from ev import *
def wr2(G):
    n=len(G);A=adj(G);o={}
    for t in range(n):
        rows=[[int(v) for v in r] for r in walkdeg(A,t)]
        for c in itertools.product((0,1),repeat=n-1):
            if not any(c): continue
            d=[0]*n
            for y,z in zip([y for y in range(n) if y!=t],c): d[y]=-z if A[t][y] else z
            if all(sum(a*b for a,b in zip(r,d))==0 for r in rows): o[t]=d;break
        else: o[t]=None
    return o

def inv(M,p):
    n=len(M);M=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        q=next(i for i in range(c,n) if M[i][c]%p); M[c],M[q]=M[q],M[c]
        z=pow(M[c][c],-1,p); M[c]=[v*z%p for v in M[c]]
        for i in range(n):
            if i!=c and M[i][c]: z=M[i][c]; M[i]=[(a-z*b)%p for a,b in zip(M[i],M[c])]
    return [r[n:] for r in M]
def wmf3(G):
    n=len(G);A=adj(G);deg=[sum(r) for r in A]; pts=[]
    for p in (2**61-1,2**31-1):
        for k in range(3*n+4):
            z=7919*k+12345
            R=inv([[(int(i==j)-z*A[i][j])%p for j in range(n)] for i in range(n)],p); pts.append((p,R,[sum(r)%p for r in R]))
    def mv(t,w,y):
        a=all((2*R[w][t]*N[t]*(N[y]-N[w])-N[t]**2*(R[y][y]-R[w][w])+(N[y]-N[w])**2*R[t][t])%p==0 for p,R,N in pts)
        def e(p,R,N):
            S=(R[w][t]*N[t]+R[t][t]*(N[y]-N[w]))%p
            return (R[t][t]*(R[y][y]-R[w][w])*N[t]**2-S*S+R[w][t]**2*N[t]**2)%p==0
        assert a==all(e(*q) for q in pts); return a
    m={t:[(w,y) for w in range(n) for y in range(n) if t not in(w,y) and deg[w]!=deg[y] and mv(t,w,y)] for t in range(n)}
    return [t for t in m if not m[t]],m
for s in ['IRCaCAGP?','ILCg`?H@_','KlOgkTbMSwWo','Fk_G_']:
    G=g6(s); iv,k=h1inv(G); C=nx.complement(G); f,m=wmf3(G); r=wr2(G)
    print(s,'n',len(G),'conn',nx.is_connected(G),nx.is_connected(C),'diam',[nx.diameter(X) if nx.is_connected(X) else None for X in(G,C)],'|Aut|',sum(1 for _ in GM(G,G).isomorphisms_iter()),'WMF free',f,'WR at',[t for t in r if r[t] is None],'dimker',k,'H1inv',len(iv),'WD',wd(G,iv) if iv else False)
    print('  WR violations at free',{t:r[t] for t in f}); print('  degs',[d for _,d in G.degree()],'edges',list(G.edges()) if len(G)<11 else '')
