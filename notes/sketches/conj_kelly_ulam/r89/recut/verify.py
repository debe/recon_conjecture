import pickle,itertools,sys
from fractions import Fraction
from collections import Counter
from tr3 import comps,P
Ts,ker=pickle.load(open('ker12.pkl','rb')); c=ker[0]
def rat(x):
    a,b,u,v=P,x,0,1
    while b*b*2>P: q=a//b; a,b,u,v=b,a-q*b,v,u-q*v
    return Fraction(b,v)
tot=Counter(); memo={}
for i,v in c.items():
    v=rat(v); E=Ts[i]; f=frozenset(E); assert v.denominator==1; memo={}
    C=lambda s: memo.setdefault(s,None) or memo.__setitem__(s,comps(s)) or memo[s]
    for k in range(1,6):
        for S in itertools.combinations(E,k):
            S=frozenset(S); tot[(k,C(S),C(f-S))]+=int(v)
print('integer check: relations',len(tot),'nonzero',sum(1 for x in tot.values() if x))
out=[(int(rat(v)),Ts[i]) for i,v in sorted(c.items())]
pickle.dump(out,open('prim12.pkl','wb'))
open('tree_primitive_n12.txt','w').write('\n'.join(f'{a} {" ".join(f"{x}-{y}" for x,y in E)}' for a,E in out)+'\n')
