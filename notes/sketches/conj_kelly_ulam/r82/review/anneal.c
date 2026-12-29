// hill climb for a counterexample to TwoGroupDead with K=G: all holes capable inside the Sylow 2-group of the block sizes given
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
static int N,nP; static uint8_t (*P)[16]; static uint16_t (*T)[2][256];
static void cap(uint16_t*A,uint16_t*can){ memset(can,0,32);
 for(int g=0;g<nP;g++){int big=-1,ok=1,nz=0;uint16_t D[16]; for(int i=0;i<N;i++){uint16_t d=(T[g][0][A[i]&255]|T[g][1][A[i]>>8])^A[P[g][i]];D[i]=d;if(d){nz=1;if(d&(d-1)){if(big>=0){ok=0;break;}big=i;}}}
  if(!ok||!nz||big<0)continue; uint16_t m=~(1<<P[g][big]);for(int i=0;i<N;i++)if(i!=big&&(D[i]&m)){ok=0;break;} if(ok)can[big]|=1<<P[g][big];}}
static uint64_t s;static uint64_t rn(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static int match(uint16_t*can){int mt[16];memset(mt,-1,sizeof mt);int r=0;for(int z=0;z<N;z++){int vis=0;int f(int u){for(int y=0;y<N;y++)if((can[u]>>y&1)&&!(vis>>y&1)){vis|=1<<y;if(mt[y]<0||f(mt[y])){mt[y]=u;return 1;}}return 0;} r+=f(z);}return r;}
int main(int c,char**v){int seed=atoi(v[1]);double secs=atof(v[2]);int nb=c-3,b[8],off=0;P=malloc(16*40000);nP=1;for(int i=0;i<16;i++)P[0][i]=i;
 for(int k=0;k<nb;k++){b[k]=atoi(v[3+k]); for(int sz=2;sz<=b[k];sz*=2)for(int st=0;st<b[k];st+=sz){int m=nP;for(int g=0;g<m;g++){memcpy(P[nP],P[g],16);for(int i=0;i<16;i++){int x=P[g][i]-off-st;if(x>=0&&x<sz)P[nP][i]=off+st+(x^(sz/2));}nP++;}} off+=b[k];} N=off;
 T=malloc(sizeof(*T)*nP);for(int g=0;g<nP;g++)for(int h=0;h<2;h++)for(int m=0;m<256;m++){int r=0;for(int i=0;i<8;i++)if((m>>i&1)&&h*8+i<N)r|=1<<P[g][h*8+i];T[g][h][m]=r;}
 s=88172645463325252ull*(seed*2+1)+seed;for(int i=0;i<20;i++)rn();uint16_t A[16],B[16],can[16];int best=0;uint16_t bA[16];long it=0;time_t t0=time(0);
 while(time(0)-t0<secs){ memset(A,0,32);int d=1+rn()%7;for(int i=0;i<N;i++)for(int j=0;j<i;j++)if((int)(rn()%8)<d){A[i]|=1<<j;A[j]|=1<<i;}
  cap(A,can);int cur=match(can);double Te=0.6;for(int k=0;k<4000&&time(0)-t0<secs;k++){it++;Te*=0.9993;memcpy(B,A,32);int f=1+rn()%3;while(f--){int i=rn()%N,j=rn()%N;if(i!=j){B[i]^=1<<j;B[j]^=1<<i;}}
   cap(B,can);int n=match(can);if(n>=cur||exp((n-cur)/Te)*1e6>rn()%1000000){memcpy(A,B,32);cur=n;}if(cur>best){best=cur;memcpy(bA,A,32);}if(best==N)goto done;}}
 done:printf("N=%d |P|=%d seed %d iters %ld best matched capable holes %d :",N,nP,seed,it,best);for(int i=0;i<N;i++)printf(" %x",bA[i]);puts("");}
