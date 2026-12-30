"""Own check: the ring setting minus the card clause is inhabited for max(e,f)<=1; cards then compared."""
import random,itertools,networkx as nx
from isolib import h1,isos,isaut
random.seed(4)
for e,f in((0,0),(0,1),(1,0),(1,1)):
    B=list(range(e+1));D=list(range(e+1,e+f+2));X=[e+f+2,e+f+3];Y=[e+f+4,e+f+5];N=e+f+6;n=2*N
    b,c,d,a=B[0],B[-1],D[0],D[-1]
    W={(s,t):[a,X[s]]+B+[Y[t]]+D[:-1] for s in(0,1) for t in(0,1)}
    ed=lambda z:frozenset(frozenset((z[i],z[(i+1)%len(z)])) for i in range(len(z)))
    M=set().union(*[ed(z) for z in W.values()]);Q={frozenset((a,X[0])),frozenset((a,X[1]))}
    g=nx.Graph([tuple(x) for x in M]);cy=[ed(z) for z in nx.simple_cycles(g)]
    odd=[z for z in cy if len(z&Q)%2];l=e+f+4
    assert min(map(len,odd))==l and {z for z in odd if len(z)==l}=={ed(z) for z in W.values()}
    for s in((a,X[0],b,X[1]),(c,Y[0],d,Y[1])): assert ed(s) in cy and len(ed(s)&Q)%2==0
    t=[v^1 for v in range(n)]
    for tr in range(20000):
        A=[0]*n
        def add(x,y): A[x]|=1<<y;A[y]|=1<<x
        for i,j in itertools.combinations(range(N),2):
            if frozenset((i,j)) in M: k=random.randrange(2);add(2*i,2*j+k);add(2*i+1,2*j+1-k)
            elif random.randrange(2):
                for p in(0,1):
                    for q in(0,1): add(2*i+p,2*j+q)
        for i in range(N):
            if random.randrange(2): add(2*i,2*i+1)
        r=h1(n,t,A)
        if r[0]==r[1]: break
    else: print(e,f,'none');continue
    K=A[:]
    for q in Q:
        i,j=q
        for p in(0,1):
            for s in(0,1): K[2*i+p]^=1<<(2*j+s);K[2*j+s]^=1<<(2*i+p)
    assert isaut(n,t,A) and isaut(n,t,K)
    print((e,f),'n',n,'draw',tr,'H1',r,'windings odd, shortest, unique; digons even; aligned cards equal at',sum(bool(isos(A,K,[x for x in range(n) if x!=v],1)) for v in range(n)),'of',n)
