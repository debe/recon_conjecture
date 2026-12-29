import sys,itertools
from iso import *
def g6(s):
    s=s.strip(); n=ord(s[0])-63; bits=[(ord(c)-63)>>k&1 for c in s[1:] for k in range(5,-1,-1)]
    A=[0]*n;i=0
    for j in range(1,n):
        for k in range(j):
            if bits[i]: A[j]|=1<<k;A[k]|=1<<j
            i+=1
    return A
def blow(a):
    r=4; P=list(itertools.combinations(range(4),2)); V=[('p',i,c) for i in range(4) for c in range(a[i])]+[('q',)+p for p in P]
    seed=[(0,1),(0,2),(1,3)]  # P4 2-0-1-3
    fam=set()
    for p in itertools.permutations(range(4)):
        if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0:
            fam.add(frozenset(tuple(sorted((p[x],p[y]))) for x,y in seed))
    V+=[('z',F) for F in sorted(map(sorted,fam),key=str)]
    def adj(x,y):
        if x[0]>y[0]: x,y=y,x
        if x[0]=='p' and y[0]=='q': return x[1] in y[1:]
        if x[0]=='q' and y[0]=='z': return tuple(x[1:]) in map(tuple,y[1])
        return x[0]=='z' and y[0]=='z' and x!=y
    return [sum(1<<j for j,y in enumerate(V) if adj(x,y)) for x in V],V
def run(name,G,K):
    pg,pk=profile(G),profile(K); n=len(G)
    cov=[t for t in range(n) if any(pk[s]==pg[t] and iso(sub(G,{t}),sub(K,{s})) is not None for s in range(n))]
    any_=[t for t in range(n) if any(iso(sub(G,{t}),sub(K,{s})) is not None for s in range(n))]
    print(name,'n',n,'iso',iso(G,K) is not None,'tied',sorted(pg)==sorted(pk),'covered',len(cov),'untied cover',len(any_),cov,flush=True)
if sys.argv[1]=='srg':
    L=open('../rung2/data/sr401224.g6').read().split(); H=g6(L[12])
    n=40; degs={bin(x).count('1') for x in H}
    lm={(H[i]>>j&1,bin(H[i]&H[j]).count('1')) for i in range(n) for j in range(n) if i!=j}
    print('srg params',n,degs,lm)
    orb=[v for v in range(n) if iso(sub(H,{0}),sub(H,{v})) is not None]; print('orbit of 0 size',len(orb), 'orbit of 8', [v for v in range(n) if iso(sub(H,{8}),sub(H,{v})) is not None])
    run('srg40#12 -8/-0',sub(H,{8}),sub(H,{0}))
else:
    G,V=blow((2,3,4,5)); K,_=blow((3,2,4,5)); run('blow 2345/3245',G,K); print([V[i][:2] for i in range(14)])
