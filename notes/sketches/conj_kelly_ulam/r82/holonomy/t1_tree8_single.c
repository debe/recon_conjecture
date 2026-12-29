// T1. Kill test of the r81 "next missing statement" at 8 leaves (n = 3), single-graph form.
// For every simple graph X on the leaves {0..7} of the rooted binary tree (siblings {2i,2i+1},
// blocks {0..3},{4..7}) and every tree automorphism g != id: g is a defective card map at the hole
// z = g^{-1}(y) iff 0 != g(X) xor X is contained in the star of y.  X is ALIVE iff one can choose
// such a g_z for every hole z with z -> g_z(z) bijective.  Counts alive X (bit 0 fixed: complement symmetry).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
static int pidx[8][8];
static uint32_t star[8];
static int W[128][8]; static int nW = 0;
static uint32_t T[128][4][128];
static int same(int *a, int *b){ for(int i=0;i<8;i++) if(a[i]!=b[i]) return 0; return 1; }
static void closure(void){
  int gens[7][8] = {{1,0,2,3,4,5,6,7},{0,1,3,2,4,5,6,7},{0,1,2,3,5,4,6,7},{0,1,2,3,4,5,7,6},
                    {2,3,0,1,4,5,6,7},{0,1,2,3,6,7,4,5},{4,5,6,7,0,1,2,3}};
  for(int i=0;i<8;i++) W[0][i]=i; nW=1;
  for(int head=0; head<nW; head++) for(int s=0;s<7;s++){
    int h[8]; for(int i=0;i<8;i++) h[i]=gens[s][W[head][i]];
    int found=0; for(int k=0;k<nW;k++) if(same(W[k],h)){found=1;break;}
    if(!found){ memcpy(W[nW],h,sizeof h); nW++; }
  }
}
static int hasPM(const uint8_t *R){ // R[z] = bitmask of allowed targets
  uint8_t dp[256]; memset(dp,0,sizeof dp); dp[0]=1;
  for(int m=0;m<256;m++) if(dp[m]){ int z=__builtin_popcount(m); if(z==8) return 1;
    uint8_t a=R[z]&~m; while(a){int b=__builtin_ctz(a); a&=a-1; dp[m|(1<<b)]=1;} }
  return dp[255];
}
int main(void){
  int k=0; for(int i=0;i<8;i++) for(int j=i+1;j<8;j++){ pidx[i][j]=pidx[j][i]=k++; }
  for(int i=0;i<8;i++){ star[i]=0; for(int j=0;j<8;j++) if(j!=i) star[i]|=1u<<pidx[i][j]; }
  closure(); fprintf(stderr,"|W| = %d\n", nW);
  static int inv[128][8];
  for(int g=0;g<nW;g++){ for(int i=0;i<8;i++) inv[g][W[g][i]]=i;
    uint32_t img[28]; for(int i=0;i<8;i++) for(int j=i+1;j<8;j++) img[pidx[i][j]]=1u<<pidx[W[g][i]][W[g][j]];
    for(int c=0;c<4;c++) for(int v=0;v<128;v++){ uint32_t r=0; for(int b=0;b<7;b++) if(v>>b&1) r|=img[7*c+b]; T[g][c][v]=r; } }
  long alive=0, allcap=0; long hist[9]={0,0,0,0,0,0,0,0,0}; uint32_t ex[16]; int nex=0;
  #pragma omp parallel for schedule(dynamic,4096) reduction(+:alive,allcap,hist[:9])
  for(uint32_t half=0; half<(1u<<27); half++){
    uint32_t X = half<<1;
    uint8_t R[8]={0,0,0,0,0,0,0,0};
    for(int g=1;g<nW;g++){
      uint32_t gx = T[g][0][X&127]|T[g][1][(X>>7)&127]|T[g][2][(X>>14)&127]|T[g][3][(X>>21)&127];
      uint32_t d = gx^X; if(!d) continue;
      for(int y=0;y<8;y++) if(!(d & ~star[y])){ R[inv[g][y]] |= 1u<<y; break; }
    }
    int ok=1, nc=0; for(int z=0;z<8;z++) { if(!R[z]) ok=0; else nc++; } hist[nc]++;
    if(!ok) continue;
    allcap++;
    if(hasPM(R)){ alive++;
      #pragma omp critical
      { if(nex<16) ex[nex++]=X; } }
  }
  printf("graphs scanned: %u (bit 0 = 0; complements omitted)\n", 1u<<27);
  printf("graphs with every hole served by some defective tree card map: %ld\n", allcap);
  printf("ALIVE graphs (defective tree card map at every hole, z -> g_z(z) bijective): %ld\n", alive);
  printf("histogram of the number of holes with a defective tree card map:"); for(int i=0;i<9;i++) printf(" %d:%ld", i, hist[i]); printf("\n");
  for(int i=0;i<nex;i++) printf("example X = 0x%07x\n", ex[i]);
  return 0;
}
