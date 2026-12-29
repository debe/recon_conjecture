// own pair scan: G on N pts, second graph K differs from G only in row z0; Sylow 2-group; no canonicity trick, brute row compare
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8; static u8 P[4096][8]; static int nP; static int N;
static u8 pm[512][256];
static int pres(int*b,u8*q){ // q preserves the dyadic block structure of the binary expansion of N, blocks fixed as sets
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){ if(b[i]!=b[j]){if(b[q[i]]==b[q[j]])return 0;continue;}
    if(b[q[i]]!=b[i])return 0; int d=i^j,e=q[i]^q[j]; int l=d?32-__builtin_clz(d):0,m=e?32-__builtin_clz(e):0; if(l!=m)return 0;} return 1;}
static void perms(int k,u8*q,int used,int*b){ if(k==N){ if(pres(b,q))memcpy(P[nP++],q,8);return;} for(int v=0;v<N;v++)if(!(used>>v&1)){q[k]=v;perms(k+1,q,used|1<<v,b);} }
int main(int c,char**v){ N=atoi(v[1]); int mut=c>2; int b[8]; int s=0,id=0; for(int k=3;k>=0;k--)if(N>>k&1){for(int i=s;i<s+(1<<k);i++)b[i]=id;s+=1<<k;id++;}
  u8 q[8]={0}; if(mut){ // positive control: full symmetric group
    for(int i=0;i<N;i++)b[i]=0; int idx[8];(void)idx; }
  if(mut){ // all perms
    u8 a[8]; for(int i=0;i<8;i++)a[i]=i; for(;;){ memcpy(P[nP++],a,8); int i=N-2; while(i>=0&&a[i]>a[i+1])i--; if(i<0)break; int j=N-1; while(a[j]<a[i])j--; u8 t=a[i];a[i]=a[j];a[j]=t; for(int l=i+1,r=N-1;l<r;l++,r--){t=a[l];a[l]=a[r];a[r]=t;} } }
  else perms(0,q,0,b);
  for(int g=0;g<nP;g++)for(int m=0;m<1<<N;m++){int r=0;for(int i=0;i<N;i++)if(m>>i&1)r|=1<<P[g][i];pm[g][m]=r;}
  long trip=0,allcap=0,alive=0; int rep[8]; for(int i=0;i<N;i++){rep[i]=1;for(int g=0;g<nP;g++)if(P[g][i]<i)rep[i]=0;}
  for(int z0=0;z0<N;z0++)if(rep[z0]){ int o[8],k=0; for(int i=0;i<N;i++)if(i!=z0)o[k++]=i; int st[512],ns=0; for(int g=0;g<nP;g++)if(P[g][z0]==z0)st[ns++]=g;
    unsigned E=1u<<((N-1)*(N-2)/2);
    #pragma omp parallel for schedule(dynamic,256) reduction(+:trip,allcap,alive)
    for(unsigned X=0;X<E;X++){ u8 R[8]={0}; int e=0; for(int i=0;i<N-1;i++)for(int j=i+1;j<N-1;j++,e++)if(X>>e&1){R[o[i]]|=1<<o[j];R[o[j]]|=1<<o[i];}
      // cheap symmetry: keep X only if lexicographically minimal (rows) under stabiliser
      int ok=1; for(int h=0;h<ns&&ok;h++){int g=st[h]; u8 S[8]; for(int i=0;i<N;i++)S[P[g][i]]=pm[g][R[i]]; int d=memcmp(S,R,N); if(d<0)ok=0;} if(!ok)continue;
      for(int ra=0;ra<1<<N;ra++){ if(ra>>z0&1)continue; for(int rb=0;rb<1<<N;rb++){ if((rb>>z0&1)||rb==ra||__builtin_popcount(ra)!=__builtin_popcount(rb))continue;
        trip++; u8 A[8],B[8]; for(int i=0;i<N;i++){A[i]=R[i]|((ra>>i&1)<<z0);B[i]=R[i]|((rb>>i&1)<<z0);} A[z0]=ra;B[z0]=rb;
        u8 can[8]={0}; can[z0]=1<<z0;
        for(int g=0;g<nP;g++){ int big=-1,bad=0,nz=0; int D[8]; for(int i=0;i<N&&!bad;i++){D[i]=pm[g][A[i]]^B[P[g][i]]; if(D[i])nz=1; if(__builtin_popcount(D[i])>1){if(big>=0)bad=1;big=i;}}
          if(bad||!nz)continue; if(big<0)continue; for(int i=0;i<N;i++)if(i!=big&&(D[i]&~(1<<P[g][big])))bad=1; if(!bad&&big!=z0&&P[g][big]!=z0)can[big]|=1<<P[g][big]; }
        int f=1;for(int z=0;z<N;z++)if(!can[z])f=0; if(!f)continue; allcap++;
        u8 dp[256]={0};dp[0]=1;for(int m=0;m<1<<N;m++)if(dp[m]){int z=__builtin_popcount(m);if(z<N)for(int y=0;y<N;y++)if((can[z]>>y&1)&&!(m>>y&1))dp[m|1<<y]=1;} if(dp[(1<<N)-1])alive++; }}}}
  printf("N=%d group %d triples %ld all-capable %ld alive %ld\n",N,nP,trip,allcap,alive);}
