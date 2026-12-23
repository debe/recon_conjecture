# Abstract check of the twist lemma used in Theorem S11 (no graphs involved).
# TT: a set with two commuting involutions ' (twist) and s.  T : {0..n-1} -> TT, H <= S_n,
# T@i = T with T(i) replaced by T(i)'.  Hypothesis (*): T(i)' != T(i) for all i, and all T@i
# lie in one orbit of H x <s>.   Claim: n >= 3 and (*)  ==>  H is transitive.
# TT below contains two copies of every orbit type of <', s> on which ' has no fixed point:
# regular (4 points), s trivial (2 points), s = ' (2 points).  All subgroups H of S_n, n = 3, 4, 5
# (n = 5 with one copy of each type), are tested.
import itertools, sys
def make_TT(copies):
    tw={}; sw={}; k=0
    for _ in range(copies):
        a,b,c,d=k,k+1,k+2,k+3; k+=4          # regular: a'=b, sa=c, so b->d
        tw.update({a:b,b:a,c:d,d:c}); sw.update({a:c,c:a,b:d,d:b})
        a,b=k,k+1; k+=2                       # s trivial
        tw.update({a:b,b:a}); sw.update({a:a,b:b})
        a,b=k,k+1; k+=2                       # s = '
        tw.update({a:b,b:a}); sw.update({a:b,b:a})
    return k,tw,sw
def subgroups(n):
    perms=list(itertools.permutations(range(n)))
    mul=lambda p,q: tuple(p[q[i]] for i in range(n))
    seen=set()
    for p in perms:
        for q in perms:
            G={tuple(range(n))}; frontier=[tuple(range(n))]
            while frontier:
                x=frontier.pop()
                for g in (p,q):
                    y=mul(g,x)
                    if y not in G: G.add(y); frontier.append(y)
            seen.add(frozenset(G))
    return seen
def transitive(H,n): return len({g[0] for g in H})==n
def run(n,copies):
    size,tw,sw=make_TT(copies)
    allsubs=subgroups(n); subs=[H for H in allsubs if not transitive(H,n)]
    cands=0; viol=0; shape_viol=0; sat=0
    for T in itertools.product(range(size),repeat=n):
        tws=[T[:i]+(tw[T[i]],)+T[i+1:] for i in range(n)]
        ms=lambda X: min(tuple(sorted(X)),tuple(sorted(sw[x] for x in X)))
        if len({ms(X) for X in tws})>1: continue          # necessary: multisets agree up to s
        cands+=1
        for H in subs:
            orb=set()
            for g in H:
                X=tuple(tws[0][g[i]] for i in range(n)); orb.add(X); orb.add(tuple(sw[x] for x in X))
            if all(X in orb for X in tws): viol+=1
        # 'moreover' part: for ANY H with (*), T is constant or takes two values t, s(t) half-half
        vals=sorted(set(T))
        shape_ok = len(vals)==1 or (len(vals)==2 and sw[vals[0]]==vals[1] and 2*T.count(vals[0])==n)
        for H in allsubs:
            orb=set()
            for g in H:
                X=tuple(tws[0][g[i]] for i in range(n)); orb.add(X); orb.add(tuple(sw[x] for x in X))
            if all(X in orb for X in tws):
                sat+=1
                if not shape_ok: shape_viol+=1
    print('n =',n,'|TT| =',size,'non-transitive subgroups:',len(subs),'T passing the multiset test:',cands,'violations of the claim:',viol,'; (H,T) with (*):',sat,'shape violations:',shape_viol)
    return viol+(shape_viol if n>=3 else 0)
if __name__=='__main__':
    v=run(3,2)+run(4,2)+run(5,1)
    v2=run(2,1)     # control: the claim needs n >= 3
    print('twist lemma, n = 3, 4, 5:', 'PASS' if v==0 else 'FAIL', '; n = 2 control violations:', v2)
