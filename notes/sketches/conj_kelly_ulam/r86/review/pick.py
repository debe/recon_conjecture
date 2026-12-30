"""For each candidate: H1 exact, K not iso G, all card maps at hole 0; which clauses hold for SOME map."""
import sys,glob
from isolib import *
for p in sorted(glob.glob('n?_fail.txt')):
    n,t,A=read(p);B=twist(n,t,A,0,2);F=isos(B,A,[x for x in range(n) if x],50);r=h1(n,t,A)
    pin=[f for f in F if f[1]==1];one=[f for f in pin if f[2]==3 or f[3]==2]
    N=[f for f in pin if all(f[t[z]]==t[f[z]] for z in range(2,n)) or all(f[t[f[z]]]==t[z] for z in range(2,n))]
    dl=lambda x,y:(A[x]>>y&1) and not(x<2 and y in(2,3) or y<2 and x in(2,3))
    row=[f for f in pin if all(bool(dl(0,f[z]))==bool(dl(0,z)) for z in range(2,n))]
    print(p,'H1',r[0]==r[1],'KisoG',bool(isos(B,A,range(n))),'maps',len(F),'pinned',len(pin),'one-step',len(one),'N3',len(N),'row-u kept',len(row),'all three',len([f for f in one if f in N]),cyc(F[0]))
