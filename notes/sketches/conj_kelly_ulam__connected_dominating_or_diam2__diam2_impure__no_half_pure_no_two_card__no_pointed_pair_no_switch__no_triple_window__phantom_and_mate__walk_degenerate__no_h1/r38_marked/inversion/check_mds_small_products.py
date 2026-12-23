# Direct end-to-end test of the MDS conclusion on small explicit products J0[P_m] (Theorem S11):
# for mark sets C and all A, B in Aut(J).C, compare the full marked decks of (J;{A,C}) and
# (J;{B,C}) and the Aut(J)-classes of the unordered pairs.  Marked cards are compared by brute
# force over all induced embeddings J - z -> J.  Fixed hand-built graphs; mark sets exhaustive
# for N <= 12 and a fixed-seed sample for N = 16.
import itertools, random, sys, time
from check_split_rigid import embeddings
from check_S7_blocks import lex
def path(m): return [(i,i+1) for i in range(m-1)]
SW=(0,2,1,3)                                    # s: exchange the cells A-C and C-A
def run(name,J0,n0,m,sample=None):
    t0=time.time()
    n,adj=lex(J0,n0,path(m),m)
    auts=embeddings(adj,n,list(range(n)))
    E=[]
    for z in range(n):
        U=[u for u in range(n) if u!=z]
        E.append((U,embeddings(adj,n,U)))
    def cells(Y,C): return tuple((u in Y)+2*(u in C) for u in range(n))
    def pair_class(mf):
        best=None
        for g in auts:
            x=[0]*n
            for u in range(n): x[g[u]]=mf[u]
            for y in (tuple(x),tuple(SW[c] for c in x)):
                if best is None or y<best: best=y
        return best
    def deck(mf):
        out=[]
        for z in range(n):
            U,embs=E[z]; best=None
            for e in embs:
                x=[-1]*n
                for idx,u in enumerate(U): x[e[idx]]=mf[u]
                for y in (tuple(x),tuple(SW[c] if c>=0 else -1 for c in x)):
                    if best is None or y<best: best=y
            out.append(best)
        return tuple(sorted(out))
    if sample is None:
        Cs=(frozenset(c) for k in range(1,n) for c in itertools.combinations(range(n),k))
    else:
        rnd=random.Random(38); Cs=[frozenset(rnd.sample(range(n),rnd.randint(2,n-2))) for _ in range(sample)]
    seen=set(); nC=0; npairs=0; noneq=0; bad=0
    for C in Cs:
        orb={frozenset(g[u] for u in C) for g in auts}
        if min(tuple(sorted(Y)) for Y in orb)!=tuple(sorted(C)) and sample is None: continue
        if len(orb)==1: continue
        nC+=1
        info=[]
        for Y in orb:
            if Y==C: continue
            mf=cells(Y,C); info.append((deck(mf),pair_class(mf)))
        for (d1,c1),(d2,c2) in itertools.combinations(info,2):
            npairs+=1
            if c1!=c2:
                noneq+=1
                if d1==d2: bad+=1
    print('%-9s N=%2d |Aut|=%4d  C tested=%5d  pairs (A,B)=%7d  non-equivalent=%7d  non-equivalent with equal marked decks=%d  (%.0fs)'
          %(name,n,len(auts),nC,npairs,noneq,bad,time.time()-t0)); sys.stdout.flush()
    return bad
if __name__=='__main__':
    bad=0
    bad+=run('K2[P4]',[(0,1)],2,4)
    bad+=run('2K1[P4]',[],2,4)
    bad+=run('K2[P5]',[(0,1)],2,5)
    bad+=run('P3[P4]',path(3),3,4)
    bad+=run('K3[P4]',[(0,1),(1,2),(0,2)],3,4)
    if len(sys.argv)>1 and sys.argv[1]=='full':      # exhaustive in C on P4[P4], about 2 minutes
        bad+=run('P4[P4]',path(4),4,4)
    else:
        bad+=run('P4[P4]',path(4),4,4,sample=int(sys.argv[1]) if len(sys.argv)>1 else 25)
        bad+=run('P5[P4]',path(5),5,4,sample=40)
        bad+=run('P4[P5]',path(4),4,5,sample=40)
        bad+=run('C5[P4]',[(i,(i+1)%5) for i in range(5)],5,4,sample=4)
    print('MDS conclusion on these products:', 'PASS' if bad==0 else 'FAIL')
