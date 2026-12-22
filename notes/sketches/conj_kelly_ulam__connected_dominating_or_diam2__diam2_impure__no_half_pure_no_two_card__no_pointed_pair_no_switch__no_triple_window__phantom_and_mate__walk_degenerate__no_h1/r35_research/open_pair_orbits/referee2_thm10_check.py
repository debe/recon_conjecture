import itertools, sympy as sp
from collections import Counter
a1,a2,b,o=sp.symbols('a1 a2 b o')
def T(V,E,beta):
    adj={v:set() for v in V}
    for u,v in E:
        if u in adj and v in adj: adj[u].add(v); adj[v].add(u)
    P=0
    for t,s in itertools.permutations(V,2):
        if (s in adj[t])!=beta: continue
        k1=k2=c=r=0
        for w in V:
            if w in (t,s): continue
            x,y=w in adj[t],w in adj[s]
            if x and y: c+=1
            elif x: k1+=1
            elif y: k2+=1
            else: r+=1
        P+=a1**k1*a2**k2*b**c*o**r
    return sp.expand(P)
def diam_ok(V,E):
    adj={v:set() for v in V}
    for u,v in E: adj[u].add(v); adj[v].add(u)
    ok=True
    for u,v in itertools.combinations(V,2):
        if v in adj[u]:
            ok &= any(w not in adj[u] and w not in adj[v] for w in V if w not in (u,v))
        else:
            ok &= bool(adj[u]&adj[v])
    return ok
def check(name,V,E):
    print(name,'n=',len(V),'diam2 both:',diam_ok(V,E))
    for beta in (0,1):
        TG=T(V,E,beta)
        L=sum(sp.diff(TG,z) for z in (a1,a2,b,o))
        S=sp.expand(sum(T([u for u in V if u!=w],E,beta) for w in V))
        print(' beta',beta,'recurrence holds:',sp.expand(L-S)==0)
        # uniqueness: unknown homogeneous poly X of degree N with L X = S and pinned row zero
        N=len(V)-2
        mons=[a1**i*a2**j*b**k*o**(N-i-j-k) for i in range(N+1) for j in range(N+1-i) for k in range(N+1-i-j)]
        cs=sp.symbols('c0:%d'%len(mons))
        X=sum(c*m for c,m in zip(cs,mons))
        pin = b if beta==0 else o
        eqs=sp.Poly(sp.expand(sum(sp.diff(X,z) for z in (a1,a2,b,o))-S),a1,a2,b,o).coeffs()
        eqs+= [c for c,m in zip(cs,mons) if sp.degree(m,pin)==0]
        sol=sp.solve(eqs,cs,dict=True)
        Xs=sp.expand(X.subs(sol[0]))
        print('  unique solution:',len(sol)==1 and not (Xs.free_symbols & set(cs)),' equals T_G:',sp.expand(Xs-TG)==0)
# 3x3 rook graph (Paley 9)
V=[(i,j) for i in range(3) for j in range(3)]
E=[(u,v) for u,v in itertools.combinations(V,2) if u[0]==v[0] or u[1]==v[1]]
check('K3xK3',V,E)
V=list(range(8))
E=[(i,(i+1)%8) for i in range(8)]+[(0,4),(1,5),(2,6),(0,2),(3,7)]
check('C8+chords',V,E)
