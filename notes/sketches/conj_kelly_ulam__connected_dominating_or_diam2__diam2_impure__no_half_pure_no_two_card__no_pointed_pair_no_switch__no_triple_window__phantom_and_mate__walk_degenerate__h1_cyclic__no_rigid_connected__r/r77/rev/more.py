from ev import *
for nm_,s in [('TW4','PQYWOKB?~~~~roro}]^feKK{'),('DS8',sys.argv[1])]:
    G=g6(s); w=W(G); print(nm_,len(G),'WMF at',w.wmf(),flush=True)
    r=[]
    for x in range(len(G)):
        B,p=rowbasis(walkdeg(w.A,x)); 
        r.append((x,wr_witness(w.A,x) is None) if len(G)-len(p)<=16 else (x,'skip'))
    print('  WR at',[x for x,b in r if b is True],'skipped',[x for x,b in r if b=='skip'],flush=True)
