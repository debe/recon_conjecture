# t4 section 6.4 family: K_{4,4} with a Hadamard signing.  For every twist Q with (B^Q)^2 = 4 I
# (walk-blind), compute the unit-weight WK polynomial  P_Q(g) = sum over Q-odd 4-cycles sigma(Z) g_Z.
import itertools, sympy as sp
H=[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
r=sp.symbols('r1:5'); c=sp.symbols('c1:5')
seen={}
for bits in range(1<<16):
    Hq=[[H[i][j]*(-1 if bits>>(4*i+j)&1 else 1) for j in range(4)] for i in range(4)]
    if any(sum(Hq[i][k]*Hq[j][k] for k in range(4))!=0 for i in range(4) for j in range(i)):continue
    # normalise by switching: make row 0 and column 0 of the sign pattern trivial
    S=[[Hq[i][j]*H[i][j] for j in range(4)] for i in range(4)]   # +1 = not in Q, -1 = in Q
    cs=[S[0][j] for j in range(4)]; S=[[S[i][j]*cs[j] for j in range(4)] for i in range(4)]
    rs=[S[i][0] for i in range(4)]; S=[[S[i][j]*rs[i] for j in range(4)] for i in range(4)]
    key=tuple(map(tuple,S))
    if key in seen:continue
    P=0
    for a,b in itertools.combinations(range(4),2):
        for x,y in itertools.combinations(range(4),2):
            q=S[a][x]*S[a][y]*S[b][x]*S[b][y]
            if q==-1:
                P+=H[a][x]*H[a][y]*H[b][x]*H[b][y]*r[a]*r[b]*c[x]*c[y]
    seen[key]=sp.factor(P)
for k,v in seen.items():
    print("cut" if all(e==1 for row in k for e in row) else "non-cut", v)
