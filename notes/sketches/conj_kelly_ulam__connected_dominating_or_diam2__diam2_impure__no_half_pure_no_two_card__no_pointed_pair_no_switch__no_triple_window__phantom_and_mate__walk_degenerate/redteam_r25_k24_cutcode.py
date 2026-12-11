"""Red team r25: arf C4.3(c)/(d)(iii) on M = K_{2,4}: mod-2 congruence of coset weight enumerators vs the
displayed product formula, and the direct left side of (13). Evidence only."""
import itertools
# M = K_{2,4}: vertices a,b,X0..X3; edges aXi, bXi (8 edges)
V = ['a','b',0,1,2,3]
E = [('a',i) for i in range(4)] + [('b',i) for i in range(4)]
cuts=set()
for k in range(7):
    for S in itertools.combinations(V,k):
        S=set(S); cuts.add(frozenset(e for e in E if (e[0] in S)!=(e[1] in S)))
def wenum(N):
    w=[0]*9
    for C in cuts: w[len(N ^ C)]+=1
    return w
res=[]
for s in itertools.product((1,-1),repeat=4):
    NG=frozenset(('b',i) for i in range(4) if s[i]==-1)
    for k in range(5):
        for J in itertools.combinations(range(4),k):
            Q=frozenset(('b',i) for i in J)
            if Q in cuts: continue
            wg=wenum(NG); wk=wenum(NG^Q)
            ok=all((x-y)%2==0 for x,y in zip(wg,wk))
            pred = sum(s[i] for i in J)*sum(s[i] for i in range(4) if i not in J)==0
            res.append((s,J,ok,pred))
print("cases",len(res),"congruence passes:",sum(r[2] for r in res),"formula predicts pass:",sum(r[3] for r in res),
      "mismatch:",[r for r in res if r[2]!=r[3]][:5])
print("pass examples:", [r[:2] for r in res if r[2]][:6])
r2=[r for r in res if len(r[1])==2]
print("|J|=2 cases",len(r2),"pass",sum(r[2] for r in r2),"pred",sum(r[3] for r in r2),"mismatch",[r for r in r2 if r[2]!=r[3]])
import sympy
z=sympy.symbols('z')
# cycle space: closed under symmetric difference, all-even-degree subsets
from itertools import combinations
cyc=[]
for k in range(9):
    for Z in combinations(E,k):
        deg={}
        for (u,v) in Z: deg[u]=deg.get(u,0)+1; deg[v]=deg.get(v,0)+1
        if all(d%2==0 for d in deg.values()): cyc.append(frozenset(Z))
def lhs(s,J):
    NG=frozenset(('b',i) for i in range(4) if s[i]==-1); Q=frozenset(('b',i) for i in J)
    return sympy.expand(sum((-1)**len(Z&NG)*(1+z)**(8-len(Z))*(1-z)**len(Z) for Z in cyc if len(Z&Q)%2))
for s,J in [((1,1,1,-1),(0,)),((1,-1,1,-1),(0,1)),((1,1,1,-1),(0,1))]:
    L=lhs(s,J); pred=sympy.expand((1-z**2)**4*sum(s[i] for i in J)*sum(s[i] for i in range(4) if i not in J))
    print(s,J,"beta=",len(cyc),"LHS=",sympy.factor(L),"| formula=",sympy.factor(pred))
