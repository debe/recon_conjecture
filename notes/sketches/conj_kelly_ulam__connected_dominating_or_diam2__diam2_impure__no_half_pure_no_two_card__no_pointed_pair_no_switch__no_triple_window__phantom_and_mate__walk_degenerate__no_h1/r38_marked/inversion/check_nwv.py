# Lemma NW-V without marks (X = W), checked by brute force over Sym(W) on named objects:
#  (1) Stockmeyer's tournaments on 5 and 9 points: T_n (i -> j iff odd(j-i) = 1 mod 4) plus a
#      vertex 0 that beats the odd labels (M_n) or the even labels (N_n). Hypomorphic and
#      non-isomorphic; the identity must hold with right side (-1)^{|S|} |Aut M_n|.  (n = 2 only
#      for the full check; 9! is skipped.)
#  (2) the path P_5 against itself (isomorphic pair: right side 0), and P_5 against the
#      non-hypomorphic K_{1,4} to see the identity FAIL there (control of the control).
import itertools
def odd(z):
    s=1 if z>0 else -1; z=abs(z)
    while z%2==0: z//=2
    return s*z
def stock(n,which):
    p=2**n; M=[[0]*(p+1) for _ in range(p+1)]
    for i in range(1,p+1):
        for j in range(1,p+1):
            if i!=j and odd(j-i)%4==1: M[i][j]=1
    for i in range(1,p+1):
        if (i%2==1)==(which=='M'): M[0][i]=1
        else: M[i][0]=1
    return M
def graph(n,edges):
    M=[[0]*n for _ in range(n)]
    for a,b in edges: M[a][b]=M[b][a]=1
    return M
def card_key(M,v):
    idx=[u for u in range(len(M)) if u!=v]
    return min(tuple(M[p[i]][p[j]] for i in range(len(p)) for j in range(len(p))) for p in itertools.permutations(idx))
def check(G,H,name):
    n=len(G); perms=list(itertools.permutations(range(n)))
    deckG=sorted(card_key(G,v) for v in range(n)); deckH=sorted(card_key(H,v) for v in range(n))
    iso=sum(1 for s in perms if all(G[u][v]==H[s[u]][s[v]] for u in range(n) for v in range(n)))
    aut=sum(1 for s in perms if all(G[u][v]==G[s[u]][s[v]] for u in range(n) for v in range(n)))
    print(name,': equal decks',deckG==deckH,' |Iso(G,H)|=',iso,' |Aut G|=',aut)
    def kappa_table(Y):
        tab={}
        for s in perms:
            D=[(u,v) for u in range(n) for v in range(u+1,n) if (G[u][v],G[v][u])!=(Y[s[u]][s[v]],Y[s[v]][s[u]])]
            if not D: continue
            VD=set(x for e in D for x in e)
            # all R0 with every D-edge having exactly one end in R0, R0 inside V(D)
            sel=[]
            vd=sorted(VD)
            for k in range(len(vd)+1):
                for R0 in itertools.combinations(vd,k):
                    R0=set(R0)
                    if all((u in R0)!=(v in R0) for u,v in D): sel.append(frozenset(R0))
            if not sel: continue
            for k in range(1,len(vd)+1):
                for S in itertools.combinations(vd,k):
                    Ss=frozenset(S)
                    val=sum((-1)**(len(Ss)-len(R0)) for R0 in sel if R0<=Ss)
                    if val: tab[Ss]=tab.get(Ss,0)+val
        return tab
    tG=kappa_table(G); tH=kappa_table(H)
    bad=0; tot=0
    for k in range(1,n):
        for S in itertools.combinations(range(n),k):
            Ss=frozenset(S); tot+=1
            if tG.get(Ss,0)-tH.get(Ss,0)!=(-1)**k*(aut-iso): bad+=1
    print('   non-empty proper S tested:',tot,' identity fails at:',bad)
check(stock(2,'M'),stock(2,'N'),'Stockmeyer M_2 vs N_2 (5 points)')
P5=graph(5,[(0,1),(1,2),(2,3),(3,4)])
check(P5,P5,'P_5 vs P_5')
check(P5,graph(5,[(0,1),(0,2),(0,3),(0,4)]),'P_5 vs K_{1,4} (not hypomorphic; identity should fail)')
