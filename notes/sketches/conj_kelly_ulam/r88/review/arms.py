from rv import *
n,tau,E,Q,nm=load('../mostblind/d5tc_witness.txt'); A=adj(n,E); K=twist(A,tau,Q)
def odd(A):
    P=[[int(i==j) for j in range(n)] for i in range(n)]; o=[]
    for k in range(6): o.append([[P[x][y]-P[x][tau[y]] for y in range(n)] for x in range(n)]); P=mul(P,A)
    return o
g,k=odd(A),odd(K)
for l in (5,):
    for i in range(1,l): print('d5tc l=5 arm',i,'nonzero entries',sum(k[i][x][y]*k[l-i][x][y]!=g[i][x][y]*g[l-i][x][y] for x in range(n) for y in range(n)))
n,tau,E,Q,nm=load('../pinned/unpinned_n9.txt'); A=adj(n,E); W=[x for x in range(n) if x!=6]
print('n9 card 6 automorphism 5->7:',[f for f in isos(A,W,A,W) if f[5]==7])
