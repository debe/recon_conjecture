# G24 from the Lean literal: srg, J, walk profiles, K4 certificate, all mates (exhaustive over degree-feasible traces)
import re,itertools,sys
import numpy as np
from collections import Counter
R='/home/db/repositories/recon_conjecture/'
src=open(R+'lean/Recon/Scratch/r81_ladder/ladder.lean').read()
M=int(re.search(r'def M : ℕ := (\d+)',src).group(1))
A=[[(M>>(25*i+j))&1 for j in range(25)] for i in range(25)]
assert M.bit_length()<=625
def dec(s):
    b=[ord(c)-63 for c in s];n=b[0];bits=[(x>>k)&1 for x in b[1:] for k in range(5,-1,-1)]
    B=[[0]*n for _ in range(n)];p=0
    for j in range(n):
        for i in range(j): B[i][j]=B[j][i]=bits[p];p+=1
    return B
D='notes/sketches/conj_kelly_ulam/r81/ladder/data/sr251256.g6'
print('literal = McKay #0:',A==dec(open(R+D).read().split()[0]))
print('sym/irrefl/srg:',all(A[i][j]==A[j][i] for i in range(25) for j in range(25)),all(A[i][i]==0 for i in range(25)),
 all(sum(A[i][x]&A[j][x] for x in range(25))==(12 if i==j else 5 if A[i][j] else 6) for i in range(25) for j in range(25)))
N=[{j for j in range(25) if A[i][j]} for i in range(25)]
J=[sum(1 for a in N[x] for b in N[x]&N[a] for c in N[x]&N[a]&N[b]) for x in range(25)]
print('J',J)
def succ(p,i): return i if i<p else i+1       # Fin.succAbove
f=[succ(23,i) for i in range(24)]
G=[[A[f[i]][f[j]] for j in range(24)] for i in range(24)]
print('G24 = quoted g6:',G==dec(re.search(r'``(W.*?)``',open(R+'notes/sketches/conj_kelly_ulam/r81/ladder.md').read()).group(1)))
def prof(B,L=48):   # exact ints; L=48 = sum of recurrence orders, so equality for k<48 gives all k
    n=len(B);B=np.array(B,dtype=object);P=np.array([[int(i==j) for j in range(n)] for i in range(n)],dtype=object);c=[];s=[]
    for k in range(L): c.append([P[i][i] for i in range(n)]);s.append(list(P.sum(axis=1)));P=P.dot(B)
    return [tuple(c[k][i] for k in range(L))+tuple(s[k][i] for k in range(L)) for i in range(n)]
def k4(B):
    n=len(B);Nb=[{j for j in range(n) if B[i][j] and j>i} for i in range(n)]
    return sum(len(Nb[a]&Nb[b]&Nb[c]) for a in range(n) for b in Nb[a] for c in Nb[a]&Nb[b])
pg=prof(G);kg=k4(G)
for t in (0,1,7,12,22,23):
    e=[23 if a==t else f[a] for a in range(24)]     # swapEmb 23 t
    K=[[A[e[i]][e[j]] for j in range(24)] for i in range(24)]
    off=all(K[i][j]==G[i][j] for i in range(24) for j in range(24) if t not in(i,j))
    pk=prof(K)
    print('t',t,'off-t',off,'row t differs',K[t]!=G[t],'profile at t',pk[t]==pg[t],'multiset',Counter(pk)==Counter(pg),'K4 count G,K',kg,k4(K))
