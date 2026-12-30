import sys,itertools,time,pickle
from trees import ahu
import networkx as nx
from collections import Counter
from multiprocessing import Pool
P=(1<<61)-1
def comps(edges):
    adj={}
    for a,b in edges: adj.setdefault(a,[]).append((a,b)); adj.setdefault(b,[]).append((a,b))
    seen=set(); out=[]
    for v in adj:
        if v in seen: continue
        st=[v]; seen.add(v); es=set()
        while st:
            x=st.pop()
            for e in adj[x]:
                es.add(e)
                for y in e:
                    if y not in seen: seen.add(y); st.append(y)
        out.append(canon(es))
    return tuple(sorted(out))
def canon(es):
    from trees import canon as cc
    cc.clear(); return ahu(list(es))[1]
def row(a):
    E,ks=a; memo={}; f=frozenset(E); r=Counter()
    def C(s):
        if s not in memo: memo[s]=comps(s)
        return memo[s]
    for k in ks:
        for S in itertools.combinations(E,k):
            S=frozenset(S); r[hash((k,C(S),C(f-S)))]+=1
    return dict(r)
def left_kernel(rows):
    piv={}; ker=[]; n=len(rows)
    for i,r in enumerate(rows):
        r=dict(r); c={i:1}
        while r:
            k=min(r)
            if k in piv:
                q,cq=piv[k]; f=r[k]
                for a,b in q.items():
                    v=(r.get(a,0)-f*b)%P
                    if v: r[a]=v
                    else: r.pop(a,None)
                for a,b in cq.items():
                    v=(c.get(a,0)-f*b)%P
                    if v: c[a]=v
                    else: c.pop(a,None)
            else:
                iv=pow(r[k],-1,P); piv[k]=({a:b*iv%P for a,b in r.items()},{a:b*iv%P for a,b in c.items()}); break
        else: ker.append(c)
    return ker
if __name__=='__main__':
    n=int(sys.argv[1]); ks=[int(x) for x in sys.argv[2].split(',')]; t=time.time()
    Ts=[[tuple(sorted(x)) for x in T.edges()] for T in nx.nonisomorphic_trees(n)]
    with Pool() as p: rows=p.map(row,[(E,ks) for E in Ts],chunksize=8)
    ker=left_kernel(rows); print('n',n,'trees',len(Ts),'k',ks,'corank',len(ker),round(time.time()-t),'s',flush=True)
    pickle.dump((Ts,ker),open(f'ker{n}.pkl','wb'))
    for c in ker[:2]:
        # normalise to small rationals
        import fractions
        vals=list(c.values()); 
        def rat(x):
            a,b,u,v=P,x,0,1
            while b*b*2>P: q=a//b; a,b,u,v=b,a-q*b,v,u-q*v
            return fractions.Fraction(b,v)
        print('support',len(c),'values',sorted(Counter(rat(v) for v in vals).items())[:12])
