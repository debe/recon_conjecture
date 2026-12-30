"""own evaluation of leaf conjuncts; class value True = excluded by that conjunct"""
import sys
from rv import *
import itertools,functools
print=functools.partial(print,flush=True)
n,tau,E,Q,nm=load(sys.argv[1]); A=adj(n,E); V=list(range(n)); deg=[sum(r) for r in A]
F=[v for v in V if tau[v]==v]; P=[v for v in V if tau[v]!=v]
def orb(x): return tuple(sorted({x,tau[x]}))
O=sorted({orb(x) for x in V}); m=lambda x,y:orb(x)!=orb(y) and tau[x]!=x and tau[y]!=y and A[x][y]!=A[x][tau[y]]
# half pure (P): group pairs by iso type of G-{x,y}, by certificates then exact iso
def paircards():
    cls=[]; byinv={}
    for x,y in itertools.combinations(V,2):
        W=[z for z in V if z not in(x,y)]
        d={z:0 for z in W}; a,_=joint(A,W,d,A,W[:1],{W[0]:0}) if 0 else joint(A,W,d,A,W,d)
        cl=Counter(a.values())
        key=(len(cl),tuple(sorted(cl.items())),tuple(sorted(Counter(tuple(sorted((a[u],a[w]))) for u in W for w in W if u<w and A[u][w]).items())))
        for i in byinv.get(key,[]):
            if iso(A,W,A,cls[i][0]): cls[i][1].append((x,y)); break
        else:
            byinv.setdefault(key,[]).append(len(cls)); cls.append((W,[(x,y)]))
    return cls
cls=paircards()
print('pair cards',n*(n-1)//2,'types',len(cls))
pure=[]
for d in sorted(set(deg)):
    if all(len({A[x][y] for x,y in c if deg[x]==d or deg[y]==d})<=1 for _,c in cls): pure.append(d)
print('half-pure conjunct violated at degrees',pure,'(class True => off leaf)')
# marked pair-card rigidity PR
typ={}
for i,(_,c) in enumerate(cls):
    for x,y in c: typ[x,y]=typ[y,x]=i
D=set(deg); gap=[(deg[w]+1 not in D and deg[w]-1 not in D) for w in V]
def win(z,r,s): return deg[r]-deg[s] in ((0,1) if A[z][r] else (0,-1))
cache={}
def fs(z,r,v,s):
    k=(z,r,v,s)
    if k not in cache:
        W=[x for x in V if x not in(z,r)]; X=[x for x in V if x not in(v,s)]
        ok=True
        for f in isos(A,W,A,X):
            if all(deg[f[w]]==deg[w] for w in W if gap[w]) and not all(A[v][f[w]]==A[z][w] for w in W if not gap[w]): ok=False;break
        cache[k]=ok
    return cache[k]
def form1(s,z): return all(fs(z,r,v,s) for r in V if r!=z for v in V if v!=s and win(z,r,s) and typ[z,r]==typ[v,s])
def form2(r,z): return all(fs(z,r,v,s) for s in V if s!=z for v in V if v!=s and win(z,r,s) and typ[z,r]==typ[v,s])
p1=next(((nm[s],nm[z]) for s in V for z in V if s!=z and form1(s,z)),None)
p2=next(((nm[r],nm[z]) for r in V for z in V if r!=z and form2(r,z)),None)
print('PR form1 pair',p1,'form2',p2)
# tau structure on moved part: label = adjacency, plus tau-edge
L=[[A[x][y]+2*(tau[x]==y) for y in V] for x in V]
def orbwise(f): return all(f[v] in(v,tau[v]) for v in f)
rig=all(orbwise(f) for f in isos(L,P,L,P))
adjM={o:[q for q in O if m(o[0],q[0])] for o in O}
mo=[o for o in O if len(o)==2]; seen={mo[0]}; st=[mo[0]]
while st:
    for q in adjM[st.pop()]:
        if q not in seen: seen.add(q); st.append(q)
print('moved part tau-rigid',rig,'M connected',len(seen)==len(mo),'fixed',len(F),'moved',len(P))
B=[[sum(A[x][y] for x in o for y in q) for q in O] for o in O]; I=list(range(len(O)))
def quotauts(i): 
    J=[j for j in I if j!=i]; c={j:(len(O[j]),B[j][j]) for j in J}; k={v:t for t,v in enumerate(sorted(set(c.values())))}
    return isos(B,J,B,J,{j:k[c[j]] for j in J},{j:k[c[j]] for j in J})
# label for fixed-fixed/fixed-pair blocks: sizes make both/either determined by B
rigAt=[all(all(f[t]==t for t in f) for f in quotauts(i)) for i in I]
print('quotient rigid after deleting orbit:',[nm[O[i][0]] for i in I if rigAt[i]])
for i in I:
    if not rigAt[i]: continue
    o=O[i]
    if len(o)==1: print('  q-class: fixed',nm[o[0]],'-> off leaf'); continue
    u=o[0]; W=[x for x in V if x!=u]; tw=tau[u]
    X=[x for x in V if x not in o]
    uniq=not any(iso(A,[x for x in W if x!=b],A,X) for b in W if b!=tw)
    kap=[]
    for f in isos(A,X,A,X):
        g=f;k=1
        while any(g[x]!=x for x in X): g={x:f[g[x]] for x in X};k+=1
        if k%2 and all(f[tau[f[x]]]==tau[x] for x in X): kap.append(f)
    par=all(deg[f[x]]%2==deg[x]%2 for f in kap for x in X)
    triv=all(all(f[x]==x for x in X) for f in kap)
    print('  hole',nm[u],'widow removal-unique',uniq,'odd inverted kappa',len(kap),'only id',triv,'parity ok',par,'-> pinned class' if uniq and par else '')
# WD/FC
R,S=signed(A,tau); p=len(R); ME=[(i,j) for i in range(p) for j in range(i) if S[i][j]]; M=[[int(i!=j and S[i][j]!=0) for j in range(p)] for i in range(p)]
def frac(K,v):
    W=[x for x in V if x!=v]; a,b=joint(A,W,{x:0 for x in W},K,W,{x:0 for x in W}); return Counter(a.values())==Counter(b.values())
t=0;good=0
for bits in range(1<<len(ME)) if len(ME)<=13 else []:
    q=[e for k,e in enumerate(ME) if bits>>k&1]; qi={frozenset(e) for e in q}
    if iscut(R,M,qi): continue
    C=[r[:] for r in S]
    for i,j in q: C[i][j]*=-1;C[j][i]*=-1
    if ties_all(S,C):
        t+=1; K=twist(A,tau,[(R[i],R[j]) for i,j in q]); bad=[nm[v] for v in V if not frac(K,v)]
        good+=not bad
        if t==1: print('first tied noncut Q',[(nm[R[i]],nm[R[j]]) for i,j in q],'cards not fractionally iso at',bad)
print('edges of M',len(ME),'tied noncut Q',t,'of them fractionally blind everywhere',good)
K=twist(A,tau,Q); print('witness Q: cards NOT fractionally isomorphic at',[nm[v] for v in V if not frac(K,v)])
# odd cycles
Mi={i:[j for j in range(p) if M[i][j]] for i in range(p)}; Qi={frozenset((R.index(min(a,tau[a])),R.index(min(b,tau[b])))) for a,b in Q}
cy=[]
def go(s,path):
    for y in Mi[path[-1]]:
        if y==s and len(path)>2 and path[1]<path[-1]: cy.append(path[:])
        elif y>s and y not in path: go(s,path+[y])
for s in range(p): go(s,[s])
odd=Counter()
for c in cy:
    e=list(zip(c,c[1:]+c[:1])); 
    if sum(frozenset(x) in Qi for x in e)%2:
        sg=1
        for i,j in e: sg*=S[i][j]
        odd[len(c),sg]+=1
print('M: pairs',p,'edges',len(ME),'cycles',len(cy),'Q-odd cycles (len,sign):',dict(odd))
