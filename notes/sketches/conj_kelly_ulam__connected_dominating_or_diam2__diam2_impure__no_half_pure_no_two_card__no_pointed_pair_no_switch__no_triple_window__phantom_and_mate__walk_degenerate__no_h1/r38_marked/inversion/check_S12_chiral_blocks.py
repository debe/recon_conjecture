# Theorem S12 in the genuinely chiral situation: block K = C6 (prime, Aut = D6), block marks
# a = {0,1,3}, c = {1,2,4}: c is a rotation of a, and no automorphism of C6 swaps a and c.
# X_A: every block carries (a, c).  X'': block 0 carries (c, a), the others (a, c)  (the
# M-exchange of Corollary S4).  The two pairs are not equivalent.  Compare full marked decks.
# N0 = 2 is outside Theorem S12 and Theorem S7 (exponent of D6 is 6); it is printed for contrast.
import sys, time
from check_split_rigid import embeddings
from check_S7_blocks import lex
SW=(0,2,1,3)
def study(name,J0,n0):
    t0=time.time(); k=6
    n,adj=lex(J0,n0,[(i,(i+1)%6) for i in range(6)],k)
    auts=embeddings(adj,n,list(range(n)))
    a,c={0,1,3},{1,2,4}
    def cells(flip):
        m=[]
        for b in range(n0):
            A,C=(c,a) if b in flip else (a,c)
            m+= [(u in A)+2*(u in C) for u in range(k)]
        return tuple(m)
    def pair_class(mf):
        best=None
        for g in auts:
            x=[0]*n
            for u in range(n): x[g[u]]=mf[u]
            for y in (tuple(x),tuple(SW[v] for v in x)):
                if best is None or y<best: best=y
        return best
    def deck(mf):
        out=[]
        for z in range(n):
            U=[u for u in range(n) if u!=z]; best=None
            for e in embeddings(adj,n,U):
                x=[-1]*n
                for idx,u in enumerate(U): x[e[idx]]=mf[u]
                for y in (tuple(x),tuple(SW[v] if v>=0 else -1 for v in x)):
                    if best is None or y<best: best=y
            out.append(best)
        return tuple(sorted(out))
    mA,mX=cells(set()),cells({0})
    eq=pair_class(mA)==pair_class(mX)
    dA,dX=deck(mA),deck(mX)
    common=0; rest=list(dX)
    for card in dA:
        if card in rest: rest.remove(card); common+=1
    print('%-9s N=%2d |Aut|=%6d  pairs equivalent: %s   marked decks equal: %s   common cards: %d of %d   (%.0fs)'
          %(name,n,len(auts),eq,dA==dX,common,n,time.time()-t0)); sys.stdout.flush()
    return eq,dA==dX
if __name__=='__main__':
    r3=study('K3[C6]',[(0,1),(1,2),(0,2)],3)
    r3b=study('P3[C6]',[(0,1),(1,2)],3)
    r4=study('C4[C6]',[(0,1),(1,2),(2,3),(3,0)],4)
    assert r3==(False,False) and r4==(False,False)
    r2=study('K2[C6]',[(0,1)],2)
    r2b=study('2K1[C6]',[],2)
    print('Theorem S12 controls (N0 = 3, 4): PASS')
