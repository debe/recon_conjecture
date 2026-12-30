from isolib import *
n,t,A=read('n3_fail.txt');B=twist(n,t,A,0,2);f=dict(isos(B,A,[x for x in range(n) if x])[0]);f[0]=0
g={z:(f[z] if z<2 else f[t[z]]) for z in range(n)}
mb=[2*j for j in range(1,6) if (A[0]>>2*j&1)!=(A[0]>>(2*j+1)&1)]
K=B
for j in mb: K=twist(n,t,K,0,j)
print('matching blocks at pair 0,1:',mb,' inverted:',all(g[t[g[z]]]==t[z] for z in range(n)),' card map for K prime:',all((K[x]>>y&1)==(A[g[x]]>>g[y]&1) for x in range(1,n) for y in range(1,n)))
