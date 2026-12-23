# One named graph (Shrikhande, |Aut| = 192). Group-level checks of the notebook's Claims 2-6:
# trace sets T_1, T_2 of gamma in Gamma, f_Y(U), d(U) = f_A(U) - f_B(U), Moebius identity,
# free co-sets (Theorem F), cells (Cor L), and the band bound 2^{|T-S|} <= n_S (Theorem M).
# No enumeration of graphs; one graph, one orbit Omega, all non-equivalent pairs in it.
import itertools, random
V=[(i,j) for i in range(4) for j in range(4)]; idx={v:k for k,v in enumerate(V)}
Sg={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}
n=16; FULL=(1<<n)-1
adj=[[0]*n for _ in range(n)]
for u in V:
    for s in Sg:
        adj[idx[u]][idx[((u[0]+s[0])%4,(u[1]+s[1])%4)]]=1
auts=[]
def bt(img,used):
    k=len(img)
    if k==n: auts.append(tuple(img)); return
    for c in range(n):
        if c in used: continue
        if all(adj[k][j]==adj[c][img[j]] for j in range(k)):
            img.append(c); used.add(c); bt(img,used); img.pop(); used.discard(c)
bt([],set())
assert len(auts)==192
def img(g,X): return frozenset(g[v] for v in X)
def mask(X): return sum(1<<v for v in X)
pc=[bin(i).count('1') for i in range(1<<n)]
def traces(g,A,C,Y):
    # T_1: u in A <=> g(u) in Y, u in C <=> g(u) in C ; T_2: u in A <=> g(u) in C, u in C <=> g(u) in Y
    t1=t2=0
    for u in range(n):
        a=u in A; c=u in C; y=g[u] in Y; cc=g[u] in C
        if a==y and c==cc: t1|=1<<u
        if a==cc and c==y: t2|=1<<u
    return t1,t2
def supersum(tau):
    # f(U) = sum_{S superset of U} tau(S)
    f=tau[:]
    for b in range(n):
        bit=1<<b
        for m in range(1<<n):
            if not m&bit: f[m]+=f[m|bit]
    return f
def analyse(C,name):
    C=frozenset(C)
    Om=sorted({img(g,C) for g in auts},key=sorted)
    def equiv(P,Q):  # unordered pairs
        return any({img(g,P[0]),img(g,P[1])}=={Q[0],Q[1]} for g in auts)
    # symmetrised orbital classes of (C,A')
    reps=[]
    for A in Om:
        if A==C: continue
        if not any(equiv((A,C),(R,C)) for R in reps): reps.append(A)
    print(name,'|Omega|=',len(Om),'symmetrised off-diagonal orbitals:',len(reps))
    pairs=[(A,B) for A in reps for B in reps if A!=B and len(A&C)==len(B&C)]
    print('  non-equivalent pairs (A,B) with |A&C|=|B&C|:',len(pairs))
    worst=0; summ={}
    for (A,B) in pairs:
        tau={}; trip={}
        for Y,nm in ((A,'A'),(B,'B')):
            t=[0]*(1<<n); tr=[]
            for g in auts:
                t1,t2=traces(g,A,C,Y)
                t[t1]+=1; t[t2]+=1; t[t1&t2]-=1
                tr+= [t1,t2,t1&t2]
            tau[nm]=t; trip[nm]=tr
        fA=supersum(tau['A']); fB=supersum(tau['B'])
        g0=fA[FULL]; assert fB[FULL]==0 and g0>=1
        d=[fA[m]-fB[m] for m in range(1<<n)]
        # Claim 3: no trace of co-size 1; d(W-z)=d(W)
        assert all(tau['A'][FULL^(1<<z)]==0 and tau['B'][FULL^(1<<z)]==0 and d[FULL^(1<<z)]==g0 for z in range(n))
        # Cor L: R inside one cell of (A,C) => d(W-R)=g0, f_B(W-R)=0
        cells=[mask(A&C),mask(A-C),mask(C-A),FULL^mask(A|C)]
        for cell in cells:
            sub=cell
            while True:
                assert fB[FULL^sub]==0 and fA[FULL^sub]==g0
                if sub==0: break
                sub=(sub-1)&cell
        # Theorem F: f_B(W-R)=0 iff R contains no B-defect set (complement of a type 1/2 trace)
        defB=set(FULL^t for i,t in enumerate(trip['B']) if i%3!=2)
        rnd=random.Random(1)
        for _ in range(4000):
            R=rnd.getrandbits(n)
            free=not any((q&~R)==0 for q in defB)
            assert free==(fB[FULL^R]==0)
        # largest co-size of a detecting set (f_B(U)=0), and of a cell
        best=max(pc[FULL^U] for U in range(1<<n) if fB[U]==0)
        # Theorem M: for S, every minimal T>=S with d(T)!=0 has 2^{|T-S|} <= n_S
        allt=trip['A']+trip['B']
        for _ in range(300):
            S=rnd.getrandbits(n)& rnd.getrandbits(n)
            nS=sum(1 for t in allt if (S&~t)==0)
            # greedy descent from W to a minimal T in [S,W] with d(T)!=0
            T=FULL
            order=[b for b in range(n) if not S>>b&1]; rnd.shuffle(order)
            changed=True
            while changed:
                changed=False
                for b in order:
                    if T>>b&1 and d[T^(1<<b)]!=0:
                        T^=1<<b; changed=True
            # T is minimal w.r.t. single deletions; check it is inclusion-minimal in [S,T]
            free_bits=T&~S; sub=free_bits; minimal=True
            while True:
                U=S|sub
                if U!=T and d[U]!=0: minimal=False; break
                if sub==0: break
                sub=(sub-1)&free_bits
            if minimal:
                assert 2**pc[T&~S] <= nS, (pc[T&~S],nS)
                worst=max(worst,pc[T&~S])
        summ[(len(A&C),tuple(pc[c] for c in cells),best,min(pc[q] for q in defB))]=summ.get((len(A&C),tuple(pc[c] for c in cells),best,min(pc[q] for q in defB)),0)+1
    for k in sorted(summ): print('   |A&C|=%d cells(A&C,A-C,C-A,rest)=%s max co-size of a detecting set=%d min B-defect size=%d : %d pairs'%(k+(summ[k],)))
    print('  band bound verified on sampled S; largest |T-S| seen for a minimal T:',worst)
analyse([0],'C=vertex')
analyse([0,1],'C=edge')
