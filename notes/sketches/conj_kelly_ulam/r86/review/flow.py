"""flow_anti_two on the witnesses: dimension of the flow space, all flows tau-anti-invariant?"""
import sys
from sympy import Matrix
from isolib import *
for w in('d5','r4_1'):
    n,t,A=read('../../r85/blindloop/%s_witness.txt'%w);B=twist(n,t,A,0,2);R=[]
    for u in(0,2):
        f=dict(isos(B,A,[x for x in range(n) if x!=u])[0]);f[u]=u
        for c in cyc(f)+[(x,) for x in f if f[x]==x]: R.append([int(x in c) for x in range(n)])
    N=Matrix(R).nullspace();print(w,'flow dim',len(N),'all anti-invariant',all(v[t[x]]==-v[x] for v in N for x in range(n)))
