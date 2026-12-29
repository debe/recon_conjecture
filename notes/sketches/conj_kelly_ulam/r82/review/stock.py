# Stockmeyer from the odd()=1 mod 4 definition; card maps found by search, then compared with the Lean recursion dbl
import itertools
def odd(k):
    while k%2==0:k//=2
    return k
def dbl(n,z,x):
    if n==0:return ()
    return (1-x[0],)+(dbl(n-1,z[1:],x[1:]) if x[0]==z[0] else x[1:])
def bits(i,n): return tuple(i>>k&1 for k in range(n))
def num(b): return sum(v<<k for k,v in enumerate(b))
def isos(M,N,A,B,lim=10**9):
    A=list(A);B=list(B);res=[]
    def rec(f):
        if len(res)>=lim:return
        k=len(f)
        if k==len(A): res.append(dict(zip(A,f)));return
        for b in B:
            if b not in f and all(M[A[i]][A[k]]==N[f[i]][b] and M[A[k]][A[i]]==N[b][f[i]] for i in range(k)): rec(f+[b])
    rec([]);return res
def group(gens):
    e=tuple(range(len(gens[0])));S={e};fr=[e]
    while fr:
        nf=[]
        for g in fr:
            for h in gens:
                x=tuple(h[i] for i in g)
                if x not in S:S.add(x);nf.append(x)
        fr=nf
        if len(S)>300000:return None
    return len(S)
for n in range(1,5):
    p=2**n; M=[[int(i!=j and odd(j-i)%4==1) for j in range(p)] for i in range(p)]
    F=[[num(dbl(n,bits(z,n),bits(x,n))) for x in range(p)] for z in range(p)]
    ok=True;cnt=set()
    for z in range(p):
        ms=[]
        for w in range(p):
            ms+=isos(M,M,[x for x in range(p) if x!=z],[x for x in range(p) if x!=w])
        nonid=[m for m in ms if any(m[x]!=x for x in m)]
        cnt.add(len(nonid)); ok&=any(all(m[x]==F[z][x] for x in m) for m in nonid)
    print('T_',n,'non-identity card maps per hole',cnt,'Lean stF among them',ok)
    # B_n, C_n : extra vertex p, dominated by evens resp. odds
    def ext(par):
        N=[r[:]+[0] for r in M]+[[0]*(p+1)]
        for i in range(p):
            if (i%2)==par:N[i][p]=1
            else:N[p][i]=1
        return N
    B,C=ext(0),ext(1); f=[tuple(F[z])+(p,) for z in range(p)]+[tuple(range(p+1))]
    adm=all(B[u][v]==C[f[z][u]][f[z][v]] for z in range(p+1) for u in range(p+1) for v in range(p+1) if z not in(u,v))
    defect=all(any(B[u][v]!=C[f[z][u]][f[z][v]] for u in range(p+1) for v in range(p+1)) for z in range(p+1))
    print('   B/C on',p+1,'isomorphic',bool(isos(B,C,range(p+1),range(p+1),1)),'system admitted',adm,'defect at every hole',defect,'sigma bijective',len({f[z][z] for z in range(p+1)})==p+1,'group order',group(f))
