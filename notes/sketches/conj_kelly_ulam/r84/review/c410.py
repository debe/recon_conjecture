# C4.10(a) for connectors: does hom(theta(e+2,f+2,m),K)-hom(theta,G) = -c*eps*Delta(Abar^m), one c>0 per (e,f,m)?
import numpy as np, random
from fractions import Fraction
random.seed(8401)
def run(e,f,trials):
    # ring orbits: a,A1,A2,b, E-path b..c, C1,C2, F-path d..a
    res={}
    done=0
    while done<trials:
        idx=0
        def new():
            nonlocal idx; idx+=1; return idx-1
        a=new();A1=new();A2=new();b=new(); path=[b]
        for _ in range(e): path.append(new())
        c=path[-1]; C1=new();C2=new()
        d=new() if f>0 else a
        q=[d]
        for _ in range(f-1): q.append(new())
        if f>0: q.append(a)
        ringE=[(a,A1),(A1,b),(a,A2),(A2,b)]+list(zip(path,path[1:]))+[(c,C1),(C1,d),(c,C2),(C2,d)]+(list(zip(q,q[1:])) if f>0 else [])
        r=idx; extra=random.randint(1,4); fx=random.randint(0,2); I=r+extra; N=I+fx
        n=2*I+fx; V=lambda i,s: 2*i+s
        # extra pairs hang by at most one matching edge: no new cycles in M
        m={}
        sg={frozenset(x):random.choice([1,-1]) for x in ringE}
        # impose sigma(W_st)=eps x_s y_t: digons negative
        def neg(p,q1,q2,r1):
            s=sg[frozenset((p,q1))]*sg[frozenset((q1,r1))]*sg[frozenset((p,q2))]
            sg[frozenset((q2,r1))]=-s
        neg(a,A1,A2,b); neg(c,C1,C2,d)
        for x in range(r,I):
            if random.random()<.6: sg[frozenset((x,random.randrange(x)))]=random.choice([1,-1])
        A=np.zeros((n,n),dtype=object)
        def put(x,y): A[x,y]=1;A[y,x]=1
        for x in range(I):
            if random.random()<.5: put(V(x,0),V(x,1))
            for y in range(x):
                k=frozenset((x,y))
                if k in sg:
                    for s in (0,1): put(V(x,s),V(y,s if sg[k]==1 else 1-s))
                elif random.random()<.4:
                    for s in (0,1):
                        for u in (0,1): put(V(x,s),V(y,u))
            for z in range(fx):
                if random.random()<.5:
                    put(V(x,0),2*I+z); put(V(x,1),2*I+z)
        if fx==2 and random.random()<.5: put(2*I,2*I+1)
        K=A.copy()
        # Q = {aA1,aA2}
        for y in (A1,A2):
            for s in (0,1):
                for u in (0,1):
                    p,q0=V(a,s),V(y,u); K[p,q0]=K[q0,p]=1-A[p,q0]
        eps=sg[frozenset((a,A1))]*sg[frozenset((A1,b))]*sg[frozenset((c,C1))]*sg[frozenset((C1,d))]
        for x,y in list(zip(path,path[1:]))+(list(zip(q,q[1:])) if f>0 else []): eps*=sg[frozenset((x,y))]
        P=lambda M,k: np.linalg.matrix_power(M,k) if k else np.eye(n,dtype=object)
        dA=np.zeros(n,dtype=object); dC=dA.copy()
        for s in (0,1): dA[V(A1,s)]=1;dA[V(A2,s)]=-1;dC[V(C1,s)]=1;dC[V(C2,s)]=-1
        for mm in range(1,min(e,f)+4):
            h=[int((P(M,e+2)*P(M,f+2)*P(M,mm)).sum()) for M in (A,K)]
            D=int(dA.dot(P(A,mm)).dot(dC))   # = 2 Delta
            res.setdefault(mm,[]).append((h[1]-h[0],eps*D))
        # tagged cycle: antipodal/ e+2,f+2 pendant paths i,j
        one=np.ones(n,dtype=object); w=[P(A,k).dot(one) for k in range(4)]; wK=[P(K,k).dot(one) for k in range(4)]
        assert all((w[k]==wK[k]).all() for k in range(4))
        for i in range(3):
            for j in range(3):
                h=[int(w[i].dot((P(M,e+2)*P(M,f+2)).dot(w[j]))) for M in (A,K)]
                dw=lambda k,X: int(w[k][V(X[0],0)]-w[k][V(X[1],0)])
                res.setdefault('tag',[]).append((h[1]-h[0],eps*(dw(i,(A1,A2))*dw(j,(C1,C2))+dw(j,(A1,A2))*dw(i,(C1,C2)))))
        done+=1
    for k,v in res.items():
        ratios={Fraction(x,y) for x,y in v if y}; bad=sum(1 for x,y in v if (y==0 and x!=0))
        print(f'e={e} f={f} m={k}: nonzero {sum(1 for x,y in v if y)}/{len(v)} ratios {sorted(ratios)[:4]} ({len(ratios)}), rhs=0 but lhs!=0: {bad}',flush=True)
for e,f in ((0,0),(1,1),(0,1),(1,2)): run(e,f,60)
