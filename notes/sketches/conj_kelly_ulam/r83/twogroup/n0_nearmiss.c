// R83: copy of r82 t4_pair_scan.c that also prints the near misses (every hole capable, no bijective sigma)
// T4. PAIR version of T2.  usage: t4 N name
// Normal form: any system inside a coset cA on a pair (G, K0) becomes, after K := f_{z0}^{-1} K0 and
// g_z := f_{z0}^{-1} f_z, a system inside the group A with g_{z0} = id, so K = G off the star of z0.
// A defect at z0 means K != G.  For every G (canonical under Stab_A(z0)), every orbit representative z0
// and every K != G that differs from G only in the row of z0 (same degree): is there, for every other
// hole z, some g in A with 0 != g(G) xor K inside the star of a target y, z = g^{-1}(y), such that
// z -> y is a bijection fixing z0?  Such (G, K, z0) is an ALIVE PAIR.  (T2 text below kept for the group table.)
// For every simple graph X on N vertices and every g != id in the chosen permutation group A:
// g is a defective card map at the hole z = g^{-1}(y) iff 0 != g(X) xor X lies in the star of y.
// Reports the histogram of the number of holes that have a defective card map inside A, whether
// some X is ALIVE (a defective map at every hole with z -> g_z(z) bijective), which sets of holes
// occur as the full capable set, and examples.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
#define MAXG 50000
static int N, NP; static int pidx[8][8]; static uint32_t star[8];
static int (*W)[8]; static int nW=0; static int (*inv)[8];
static uint32_t (*T)[4][128];
static int ngen=0; static int gens[16][8]; static int cent=0;
static void addgen(const char *s){ for(int i=0;i<N;i++) gens[ngen][i]=s[i]-'0'; ngen++; }
static int same(int *a,int *b){ for(int i=0;i<N;i++) if(a[i]!=b[i]) return 0; return 1; }
static void closure(void){
  for(int i=0;i<N;i++) W[0][i]=i; nW=1;
  for(int head=0; head<nW; head++) for(int s=0;s<ngen;s++){
    int h[8]; for(int i=0;i<N;i++) h[i]=gens[s][W[head][i]];
    int found=0; for(int k=0;k<nW;k++) if(same(W[k],h)){found=1;break;}
    if(!found){ if(nW>=MAXG){fprintf(stderr,"group too large\n"); exit(1);} memcpy(W[nW],h,sizeof h); nW++; } }
}
static int hasPM(const uint8_t *R){ uint8_t dp[256]; memset(dp,0,sizeof dp); dp[0]=1; int full=(1<<N)-1;
  for(int m=0;m<=full;m++) if(dp[m]){ int z=__builtin_popcount(m); if(z==N) return 1;
    uint8_t a=R[z]&~m; while(a){int b=__builtin_ctz(a); a&=a-1; dp[m|(1<<b)]=1;} }
  return dp[full]; }
int main(int argc,char**argv){
  N=atoi(argv[1]); const char *name=argv[2];
  W=malloc(sizeof(int[8])*MAXG); inv=malloc(sizeof(int[8])*MAXG); T=malloc(sizeof(uint32_t[4][128])*MAXG);
  if(!strcmp(name,"tree8")){ addgen("10234567");addgen("01324567");addgen("01235467");addgen("01234576");addgen("23014567");addgen("01236745");addgen("45670123"); }
  else if(!strcmp(name,"pairs8")){ addgen("10234567");addgen("01324567");addgen("01235467");addgen("01234576");addgen("23014567");addgen("01452367");addgen("01236745"); } // S2 wr S4
  else if(!strcmp(name,"pairs6")){ addgen("102345");addgen("013245");addgen("012354");addgen("230145");addgen("014523"); } // S2 wr S3
  else if(!strcmp(name,"pairs4")){ addgen("1023");addgen("0132");addgen("2301"); }
  else if(!strcmp(name,"pairs7")){ addgen("1023456");addgen("0132456");addgen("0123546");addgen("2301456");addgen("0145236"); } // S2 wr S3 x 1
  else if(!strcmp(name,"orb2_8")){ addgen("10234567");addgen("01324567");addgen("01235467");addgen("01234576"); } // (Z/2)^4
  else if(!strcmp(name,"triples6")){ addgen("120345");addgen("102345");addgen("012453");addgen("012435");addgen("345012"); } // S3 wr S2
  else if(!strcmp(name,"c3c3")){ addgen("120345");addgen("012453"); }
  else if(!strcmp(name,"c4c4")){ addgen("12304567");addgen("01235674"); }
  else if(!strcmp(name,"c2c4")){ addgen("103245");addgen("012345"); gens[1][2]=3;gens[1][3]=4;gens[1][4]=5;gens[1][5]=2; }
  else if(!strcmp(name,"sym")){ char a[9]="10234567", b[9]="12345670"; a[N]=0; for(int i=0;i<N;i++) b[i]='0'+(i+1)%N; addgen(a); addgen(b); }
  else if(!strcmp(name,"alt")){ char a[9]="12034567"; addgen(a); for(int s=3;s<N;s++){ char c[9]="01234567"; c[0]='1'; c[1]='0'+s; c[s]='0'; addgen(c);} } // 3-cycles (0 1 s)
  else if(!strcmp(name,"dih8")){ addgen("12345670"); addgen("07654321"); }
  else if(!strcmp(name,"dih7")){ addgen("1234560"); addgen("0654321"); }
  else if(!strcmp(name,"dih6")){ addgen("123450"); addgen("054321"); }
  else if(!strcmp(name,"dih5")){ addgen("12340"); addgen("04321"); }
  else if(!strcmp(name,"frob7_3")){ addgen("1234560"); addgen("0246135"); } // x->x+1, x->2x on Z/7
  else if(!strcmp(name,"agl17")){ addgen("1234560"); addgen("0362514"); } // x->3x
  else if(!strcmp(name,"agl15")){ addgen("12340"); addgen("02413"); }
  else if(!strcmp(name,"agl23")){ addgen("10325476");addgen("23016745");addgen("45670123");addgen("01326754");addgen("01452367"); } // partial AGL(3,2)
  else if(!strcmp(name,"q8")){ addgen("12305674"); addgen("46135720"); } // not nec. Q8; generic 2-generated
  else if(!strcmp(name,"orb2_6")){ addgen("102345");addgen("013245");addgen("012354"); }
  else if(!strcmp(name,"orb2_7")){ addgen("1023456");addgen("0132456");addgen("0123546"); }
  else if(!strcmp(name,"klein4")){ addgen("1032");addgen("2301"); }
  else if(!strcmp(name,"cyc")){ char b[9]; for(int i=0;i<N;i++) b[i]='0'+(i+1)%N; b[N]=0; addgen(b); }
  else if(!strcmp(name,"mix6")){ addgen("102453"); }
  else if(!strcmp(name,"mix7")){ addgen("1023564"); }
  else if(!strcmp(name,"s3reg")){ addgen("123450"); gens[0][0]=1;gens[0][1]=2;gens[0][2]=0;gens[0][3]=5;gens[0][4]=3;gens[0][5]=4; addgen("345012"); }
  else if(!strncmp(name,"cent",4)){ cent=atoi(name+4); }
  else { fprintf(stderr,"unknown group\n"); return 1; }
  NP=N*(N-1)/2;
  int k=0; for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ pidx[i][j]=pidx[j][i]=k++; }
  for(int i=0;i<N;i++){ star[i]=0; for(int j=0;j<N;j++) if(j!=i) star[i]|=1u<<pidx[i][j]; }
  if(cent){ int p[8]; for(int i=0;i<N;i++) p[i]=i; int c[8]; for(int i=0;i<N;i++) c[i]=(i<2*cent)?(i^1):i;
    int cnt[9]={0}; nW=1; for(int i=0;i<N;i++) W[0][i]=i; // enumerate all permutations by counting
    int idx[8]={0}; 
    // Heap-free enumeration: iterate over all N^N maps would be slow; use recursive std next_permutation
    int a[8]; for(int i=0;i<N;i++) a[i]=i;
    while(1){ int ok=1, isid=1; for(int i=0;i<N;i++){ if(a[c[i]]!=c[a[i]]) {ok=0;break;} }
      for(int i=0;i<N;i++) if(a[i]!=i) isid=0;
      if(ok && !isid){ memcpy(W[nW],a,sizeof(int)*8); nW++; }
      int i=N-2; while(i>=0 && a[i]>a[i+1]) i--; if(i<0) break; int j=N-1; while(a[j]<a[i]) j--; int t=a[i];a[i]=a[j];a[j]=t;
      for(int l=i+1,r=N-1;l<r;l++,r--){ t=a[l];a[l]=a[r];a[r]=t; } }
    (void)cnt; (void)idx; (void)p;
  } else closure();
  for(int g=0;g<nW;g++){ for(int i=0;i<N;i++) inv[g][W[g][i]]=i;
    uint32_t img[28]; memset(img,0,sizeof img); for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) img[pidx[i][j]]=1u<<pidx[W[g][i]][W[g][j]];
    for(int c=0;c<4;c++) for(int v=0;v<128;v++){ uint32_t r=0; for(int b=0;b<7;b++) if((v>>b&1) && 7*c+b<NP) r|=img[7*c+b]; T[g][c][v]=r; } }

  int tame = getenv("TAME") ? 1 : 0;
  long alivep=0, pairs_scanned=0; long hist[9]={0}; uint32_t exG[8], exK[8]; int exz[8]; int nex=0;
  // orbit representatives of A on points
  int rep[8]; for(int i=0;i<N;i++) rep[i]=1;
  for(int i=0;i<N;i++) if(rep[i]) for(int g=0;g<nW;g++) if(W[g][i]>i) rep[W[g][i]]=0;
  for(int z0=0; z0<N; z0++){ if(!rep[z0]) continue;
    // stabiliser of z0
    int *st=malloc(sizeof(int)*nW); int nst=0; for(int g=1;g<nW;g++) if(W[g][z0]==z0) st[nst++]=g;
    // row patterns: bit j of pattern <-> pair (z0, others[j])
    int others[8], no=0; for(int j=0;j<N;j++) if(j!=z0) others[no++]=j;
    uint32_t total=1u<<NP;
    #pragma omp parallel for schedule(dynamic,1024) reduction(+:alivep,pairs_scanned,hist[:9])
    for(uint32_t X=0; X<total; X++){
      int canon=1;
      for(int k=0;k<nst;k++){ int g=st[k];
        uint32_t gx = T[g][0][X&127]|T[g][1][(X>>7)&127]|T[g][2][(X>>14)&127]|T[g][3][(X>>21)&127];
        if(gx<X){canon=0;break;} }
      if(!canon) continue;
      uint32_t GX[MAXG>2000?2000:MAXG]; if(nW>2000) continue;
      for(int g=0;g<nW;g++) GX[g]=T[g][0][X&127]|T[g][1][(X>>7)&127]|T[g][2][(X>>14)&127]|T[g][3][(X>>21)&127];
      uint32_t row = X & star[z0]; int deg=__builtin_popcount(row);
      for(uint32_t pat=0; pat<(1u<<no); pat++){ if(__builtin_popcount(pat)!=deg) continue;
        uint32_t nr=0; for(int j=0;j<no;j++) if(pat>>j&1) nr|=1u<<pidx[z0][others[j]];
        if(nr==row) continue;
        uint32_t K=(X & ~star[z0])|nr; pairs_scanned++;
        uint8_t R[8]={0,0,0,0,0,0,0,0};
        for(int g=1;g<nW;g++){ uint32_t d=GX[g]^K; if(!d){ if(tame){ for(int z=0;z<N;z++) if(z!=z0 && W[g][z]!=z0) R[z]|=1u<<W[g][z]; } continue; }
          for(int y=0;y<N;y++) if(!(d & ~star[y])){ int z=inv[g][y]; if(z!=z0 && y!=z0) R[z]|=1u<<y; break; } }
        R[z0]=1u<<z0;
        int nc=0; for(int z=0;z<N;z++) if(R[z]) nc++;
        hist[nc]++;
        if(nc==N && !hasPM(R)){
          #pragma omp critical
          { printf("NEAR G=0x%07x K=0x%07x z0=%d R=",X,K,z0); for(int z=0;z<N;z++) printf("%02x ",R[z]); printf("\n"); } }
        if(nc==N && hasPM(R)){ alivep++;
          #pragma omp critical
          { if(nex<8){ exG[nex]=X; exK[nex]=K; exz[nex]=z0; nex++; } } }
      }
    }
    free(st);
  }
  printf("PAIR scan, group %s on %d points, order %d; (G, K, z0) triples scanned: %ld\n", name, N, nW, pairs_scanned);
  printf("histogram (#holes with a defective card map G-z -> K-y, hole z0 included : #triples):"); for(int i=0;i<=N;i++) printf(" %d:%ld", i, hist[i]); printf("\n");
  printf(tame ? "TAME mode (R = all card maps in A, defective or not): pairs with a full bijective system and a defect at z0: %ld\n" : "ALIVE PAIRS: %ld\n", alivep);
  for(int i=0;i<nex;i++) printf("  alive example G = 0x%07x K = 0x%07x z0 = %d\n", exG[i], exK[i], exz[i]);
  return 0;
}
