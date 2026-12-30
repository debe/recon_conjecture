# own check: no import from the r84 scripts; own graph6 decoder, own mod-p + exact rank, own iso search
from fractions import Fraction
import itertools,sys
def g6(s):
    n=ord(s[0])-63; bits=[(ord(c)-63)>>(5-i)&1 for c in s[1:] for i in range(6)]
    A=[[0]*n for _ in range(n)]; k=0
    for j in range(1,n):
        for i in range(j): A[i][j]=A[j][i]=bits[k]; k+=1
    return A
def rank(R):
    R=[[Fraction(x) for x in r] for r in R]; rk=0
    for c in range(len(R[0])):
        p=next((i for i in range(rk,len(R)) if R[i][c]),None)
        if p is None: continue
        R[rk],R[p]=R[p],R[rk]
        for i in range(rk+1,len(R)):
            if R[i][c]:
                f=R[i][c]/R[rk][c]; R[i]=[a-f*b for a,b in zip(R[i],R[rk])]
        rk+=1
    return rk
def h1(A,t):
    n=len(A); w=[1]*n; R=[]
    for _ in range(n): R.append(w); w=[sum(w[y] for y in range(n) if A[x][y]) for x in range(n)]
    d=[sum(r) for r in A]
    R+=[[int(d[x]==e) for x in range(n)] for e in set(d)]
    return rank(R), len({min(x,t[x]) for x in range(n)})
def isos(A,B,limit=50):
    n=len(A)
    def ref(A,B):
        ca=[0]*n; cb=[0]*n
        for _ in range(n):
            sa=[(ca[x],tuple(sorted(ca[y] for y in range(n) if A[x][y]))) for x in range(n)]
            sb=[(cb[x],tuple(sorted(cb[y] for y in range(n) if B[x][y]))) for x in range(n)]
            ids={s:i for i,s in enumerate(sorted(set(sa)|set(sb)))}
            na=[ids[s] for s in sa]; nb=[ids[s] for s in sb]
            if sorted(na)!=sorted(nb): return None
            if len(set(na))==len(set(ca)): return na,nb
            ca,cb=na,nb
        return ca,cb
    r=ref(A,B)
    if r is None: return []
    ca,cb=r; order=sorted(range(n),key=lambda x:ca.count(ca[x])); out=[]; m={}
    def go(i):
        if len(out)>=limit: return
        if i==n: out.append(dict(m)); return
        x=order[i]
        for y in range(n):
            if cb[y]==ca[x] and y not in m.values() and all(A[x][z]==B[y][m[z]] for z in m):
                m[x]=y; go(i+1); del m[x]
    go(0); return out
def dele(A,x): I=[i for i in range(len(A)) if i!=x]; return [[A[i][j] for j in I] for i in I],I
def diam(A,c=0):
    n=len(A);D=0
    for s in range(n):
        d={s:0};q=[s]
        for x in q:
            for y in range(n):
                if y!=x and A[x][y]!=c and y not in d: d[y]=d[x]+1;q.append(y)
        if len(d)<n: return 99
        D=max(D,max(d.values()))
    return D
def report(A,t,p,q,name):
    n=len(A); assert all(A[t[x]][t[y]]==A[x][y] for x in range(n) for y in range(n)) and all(t[t[x]]==x for x in range(n))
    K=[r[:] for r in A]
    for x in (p,t[p]):
        for y in (q,t[q]): K[x][y]^=1; K[y][x]^=1
    assert A[p][q]!=A[p][t[q]]
    blind=[]
    for x in range(n):
        a,I=dele(K,x); b,_=dele(A,x); f=isos(a,b)
        if f:
            g=[{I[k]:I[v] for k,v in h.items()} for h in f]
            blind.append((x,len(g),sum(1 for z in range(n) if z<t[z] and x not in(z,t[z]) and g[0][t[z]]!=t[g[0][z]]), g[0].get(t[x])==t[x]))
    print(name,'n',n,'rank/orbits',h1(A,t),'H1(K)',h1(K,t),'diam',diam(A),diam(A,1),'deg',min(map(sum,A)),max(map(sum,A)),'K~G',bool(isos(K,A)),'blind (hole,#maps,torn,pinned)',blind,flush=True)
def frame(A,t):
    n=len(A);F=[(0,1),(0,3),(0,4),(0,6),(0,7),(1,4),(2,3),(2,5),(2,6),(2,7),(3,7),(4,5),(4,7),(6,7)]
    B=[r[:]+[0]*8 for r in A]+[[0]*(n+8) for _ in range(8)]
    for c in range(4):
        for a in range(n): B[a][n+c]=B[n+c][a]=1
    for c,d in F: B[n+c][n+d]=B[n+d][n+c]=1
    return B,t+list(range(n,n+8))
G=g6('U?}z~JayEdzItWN~d~w~~_?I??S?AA??l?@IO?J?'); t=[1,0,3,2,4,6,5,10,12,11,7,9,8,13,15,14,19,21,20,16,18,17]
report(G,t,0,5,'T22'); B,s=frame(G,t); report(B,s,0,5,'T22*')
E9=[(0,2),(1,3),(0,4),(1,5),(4,2),(5,3),(6,2),(7,3),(0,7),(1,6),(4,6),(4,7),(5,6),(5,7),(4,5),(6,7),(2,3),(8,4),(8,5)]
A=[[0]*9 for _ in range(9)]
for x,y in E9: A[x][y]=A[y][x]=1
t9=[1,0,3,2,5,4,7,6,8]; report(A,t9,0,2,'G9'); B,s=frame(A,t9); report(B,s,0,2,'sub G9')
