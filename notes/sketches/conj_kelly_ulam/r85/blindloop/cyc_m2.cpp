// structured construction search: closed M-walk P0..P_{L-1} with one twisted block P0P1, card maps f_i prescribed at holes u_i.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; mt19937_64 R;
const u64 MOD=1000000007ULL; u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%MOD)if(e&1)r=r*a%MOD;return r;}
int n,I,F,t[40]; int par[1600]; int id(int x,int y){return x<y?x*40+y:y*40+x;} int fd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
int rnd(int k){return R()%k;}
int FORCE=0; // bit h: force a (2,2) five-cycle (z c w w' c') through the partner pair at hole h (r85 BLINDLOOP)
bool gen(int hole,int*f){ // permutation of V fixing u=2*hole ; mostly pinned
  int u=2*hole; for(int i=0;i<n;i++)f[i]=i; vector<int> ps,fs; int pp=1-hole, qq=-1; bool fc=(FORCE>>hole&1)&&hole<2;
  for(int i=0;i<I;i++)if(i!=hole&&!(fc&&i==pp))ps.push_back(i); for(int i=2*I;i<n;i++)fs.push_back(i);
  shuffle(ps.begin(),ps.end(),R);shuffle(fs.begin(),fs.end(),R);
  if(fc){ if(fs.empty()||ps.empty())return false; int z=fs.back();fs.pop_back(); qq=ps.back();ps.pop_back(); int s=rnd(2),s2=rnd(2);
    int cy[5]={z,2*pp+s,2*qq+s2,2*qq+1-s2,2*pp+1-s}; for(int j=0;j<5;j++)f[cy[j]]=cy[(j+1)%5]; }
  if(rnd(8)==0){fs.push_back(u+1);shuffle(fs.begin(),fs.end(),R);} int mode=fc?0:rnd(10);
  if(mode<8){ int moves=1+rnd(6);
   for(int k=0;k<moves;k++){ int c=rnd(2), o=(FORCE&4)?5:((FORCE&8)?(rnd(2)?5:3):(rnd(8)==0?5:3));
    if(c==0&&fs.size()&&(int)ps.size()>=(o-1)/2){vector<int> cy(o);cy[0]=fs.back();fs.pop_back();for(int j=1;j<=o/2;j++){int p=ps.back();ps.pop_back();int s=rnd(2);cy[j]=2*p+s;cy[o-j]=2*p+1-s;}for(int j=0;j<o;j++)f[cy[j]]=cy[(j+1)%o];}
    else if((int)ps.size()>=o){vector<int>x(o),y(o);for(int j=0;j<o;j++){int p=ps.back();ps.pop_back();int s=rnd(2);x[j]=2*p+s;y[(o-j)%o]=2*p+1-s;}for(int j=0;j<o;j++){f[x[j]]=x[(j+1)%o];f[y[j]]=y[(j+1)%o];}}
   } }
  else { int k=1+rnd(3); vector<int> v; for(int i=0;i<n;i++)if(i!=u&&(i!=u+1||rnd(8)==0))v.push_back(i); shuffle(v.begin(),v.end(),R); for(int j=0;j<k&&2*j+1<(int)v.size();j++){f[v[2*j]]=v[2*j+1];f[v[2*j+1]]=v[2*j];}}
  // compose with a random orbit switch
  if(rnd(2)){ for(int i=0;i<I;i++)if(i!=hole&&!(fc&&(i==pp||i==qq))&&rnd(3)==0)swap(f[2*i],f[2*i+1]); }
  return f[u]==u; }
int main(int c,char**v){ int seed=atoi(v[1]),L=atoi(v[2]); unsigned hs=atoi(v[3]); double T=atof(v[4]); if(c>5)FORCE=atoi(v[5]); R.seed(seed); auto t0=chrono::steady_clock::now(); long tr=0,feas=0,cols=0,h1=0,noniso=0; int best=0; map<int,int> rkdef;
 vector<int> holes; for(int i=0;i<8;i++)if(hs>>i&1)holes.push_back(i);
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ tr++; I=max(L,3)+rnd(8);F=rnd(7);n=2*I+F; if(n>30)continue; for(int i=0;i<I;i++){t[2*i]=2*i+1;t[2*i+1]=2*i;} for(int i=2*I;i<n;i++)t[i]=i;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)par[id(x,y)]=id(x,y);
  auto uni=[&](int a,int b){a=fd(a);b=fd(b);if(a!=b)par[a]=b;}; for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)uni(id(x,y),id(t[x],t[y]));
  auto tw=[&](int x,int y){int a=x/2,b=y/2; return x<2*I&&y<2*I&&((a==0&&b==1)||(a==1&&b==0));};
  bool ok=true; vector<vector<int>> FM; auto good=[&](){for(int i=0;i<L;i++){int j=(i+1)%L; if(fd(id(2*i,2*j))==fd(id(2*i,2*j+1)))return false;}return true;};
  for(int h:holes){int f[40];if(!gen(h,f)){ok=false;break;}int u=2*h; FM.push_back(vector<int>(f,f+n)); for(int x=0;x<n;x++)if(x!=u)for(int y=x+1;y<n;y++)if(y!=u){int y2=tw(x,y)?t[y]:y; uni(id(x,y2),id(f[x],f[y]));} if(!good()){ok=false;break;}}
  if(!ok)continue; feas++; {printf("SYS n=%d I=%d F=%d",n,I,F); for(size_t q=0;q<FM.size();q++){printf(" | hole %d :",2*holes[q]); for(int x=0;x<n;x++)printf(" %d",FM[q][x]);} puts("");}
  for(int q=0;q<12;q++){ static int col[1600]; for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)col[id(x,y)]=-1; bool g=true;
   for(int i=0;i<L&&g;i++){int j=(i+1)%L;int a=fd(id(2*i,2*j)),b=fd(id(2*i,2*j+1)); if(col[a]<0&&col[b]<0){col[a]=rnd(2);col[b]=1-col[a];}else if(col[a]<0)col[a]=1-col[b];else if(col[b]<0)col[b]=1-col[a];else if(col[a]==col[b])g=false;} if(!g)continue; cols++;
   static int A[40][40]; for(int x=0;x<n;x++){A[x][x]=0;for(int y=x+1;y<n;y++){int r=fd(id(x,y));if(col[r]<0)col[r]=rnd(2);A[x][y]=A[y][x]=col[r];}}
   int N=I+F; auto rep=[&](int o){return o<I?2*o:2*I+(o-I);}; vector<vector<u64>> M; vector<u64> w(n,1); vector<int>d(n);for(int x=0;x<n;x++)d[x]=accumulate(A[x],A[x]+n,0);
   for(int k=0;k<N;k++){vector<u64>r(N);for(int o=0;o<N;o++)r[o]=w[rep(o)];M.push_back(r);vector<u64>z(n,0);for(int x=0;x<n;x++){for(int y=0;y<n;y++)if(A[x][y])z[x]+=w[y];z[x]%=MOD;}w=z;}
   set<int>ds(d.begin(),d.end());for(int e:ds){vector<u64>r(N);for(int o=0;o<N;o++)r[o]=d[rep(o)]==e;M.push_back(r);}
   int rk=0;for(int cc=0;cc<N;cc++){int p=-1;for(int i=rk;i<(int)M.size();i++)if(M[i][cc]){p=i;break;}if(p<0)continue;swap(M[p],M[rk]);u64 iv=pw(M[rk][cc],MOD-2);for(int i=rk+1;i<(int)M.size();i++)if(M[i][cc]){u64 fct=M[i][cc]*iv%MOD;for(int j=cc;j<N;j++)M[i][j]=(M[i][j]+(MOD-fct)*M[rk][j])%MOD;}rk++;}
   rkdef[N-rk]++; if(rk==N){h1++; if(h1<=2){printf("H1 HIT n=%d I=%d F=%d edges:",n,I,F);for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x][y])printf("%d-%d ",x,y);puts("");fflush(stdout);}}
  }}
 printf("L=%d holes=%u seed=%d trials=%ld feasible=%ld coloured=%ld H1=%ld defect:",L,hs,seed,tr,feas,cols,h1);for(auto&p:rkdef)printf(" %d:%d",p.first,p.second);puts("");}
