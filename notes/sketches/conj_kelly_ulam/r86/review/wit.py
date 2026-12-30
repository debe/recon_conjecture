import sys
from isolib import *
n,t,A=read(sys.argv[1]);a0,c0=map(int,sys.argv[2:4])
assert all(t[t[x]]==x for x in range(n)) and isaut(n,t,A)
B=twist(n,t,A,a0,c0);assert isaut(n,t,B) and A!=B
full=range(n);mv=[x for x in full if t[x]!=x]
print('n',n,'H1 rank/orbits',h1(n,t,A),'K iso G:',bool(isos(B,A,full)),'|Aut G|',len(isos(A,A,full)))
d=[bin(x).count('1') for x in A];print('deg',min(d),max(d))
M={(x,y) for x in mv for y in mv if y not in(x,t[x]) and (A[x]>>y&1)!=(A[x]>>t[y]&1)}
print('common M-nbrs of couple',[v for v in mv if (v,a0) in M and (v,c0) in M])
for u in full:
    V=[x for x in full if x!=u];F=isos(B,A,V)
    if not F: continue
    print('blind hole',u,'number of card maps',len(F))
    if t[u]==u: continue
    a=t[u]
    for f in F:
        f=dict(f);f[u]=u;off=[z for z in mv+[z for z in full if t[z]==z] if z not in(u,a)]
        com=all(f[t[z]]==t[f[z]] for z in off);inv=all(f[t[f[z]]]==t[z] for z in off)
        print('   pinned',f[a]==a,' commutes',com,' inverted',inv,' cycles',cyc(f))
        # partner pair of u in twisted block
        if u in(a0,t[a0],c0,t[c0]):
            q=c0 if u in(a0,t[a0]) else a0
            c=q if A[a]>>q&1 else t[q]   # a ~ c in G
            ok=(not A[a]>>t[c]&1) and ((B[a]>>c&1)==(A[a]>>t[c]&1))
            print('   a,c =',a,c,' hK1/hGac ok',ok,' f(tau c)=c:',f[t[c]]==c,' f(c)=tau c:',f[c]==t[c])
