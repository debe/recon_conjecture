// Round 86 review. Random blind holes under H1 with a card map that fails one normal-form clause.
// pairs (2i,2i+1), rest fixed; u=0,a=1 hole u; c'=2,c=3; G: a~c, not a~c'. K = block swapped.
// usage: nf mode couple n np secs seed ; mode 1 f(a)!=a ; 2 pinned+inverted, not one-step ; 3 pinned, neither ; couple 0/1 ; 4 any f
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll P=1000003; mt19937_64 R;
int n,np; int tau(int x){return x<2*np?x^1:x;}
int rnd(int k){return R()%k;}
int par[4096]; int fnd(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;} void uni(int a,int b){a=fnd(a);b=fnd(b);if(a!=b)par[a]=b;}
int S(int x,int y){return x<y?x*n+y:y*n+x;}
bool in(int x,int b){return x==b||x==(b^1);}
int tw(int x,int y){ if((in(x,0)&&in(y,2))||(in(x,2)&&in(y,0)))return S(x,y^1); return S(x,y);}
vector<int> subset(vector<int> must,int k,vector<int> forbid,bool closed){
  vector<int> T=must; int g=0; while((int)T.size()<k&&g++<100){int x=rnd(n); if(count(forbid.begin(),forbid.end(),x)||count(T.begin(),T.end(),x))continue; T.push_back(x); if(closed&&tau(x)!=x)T.push_back(tau(x));}
  return T;}
vector<int> invmap(vector<int> T,bool all3){ // f = tau s, s random involution on T
  vector<int>s(n),f(n);for(int i=0;i<n;i++)s[i]=tau(i);
  shuffle(T.begin(),T.end(),R);size_t i=0;for(int x:T)s[x]=x;
  while(i<T.size()){ if(i+1<T.size()&&rnd(5)){s[T[i]]=T[i+1];s[T[i+1]]=T[i];i+=2;}else{s[T[i]]=T[i];i++;}}
  for(int x=0;x<n;x++)f[x]=tau(s[x]);return f;}
vector<int> rperm(vector<int> T){vector<int>f(n);iota(f.begin(),f.end(),0);auto U=T;shuffle(U.begin(),U.end(),R);
  size_t i=0;while(i<U.size()){int L=min((int)(U.size()-i),1+rnd(5));for(int j=0;j<L;j++)f[U[i+j]]=U[i+(j+1)%L];i+=L;}return f;}

// structured: cycle of length L through c',c, tau-inverted; plus cycle pairs X,tauX of length r|L or L. style 0 inverted,1 commuting,2 X only
void addcyc(vector<int>&f,const vector<int>&c){for(size_t i=0;i<c.size();i++)f[c[i]]=c[(i+1)%c.size()];}
bool structured(vector<int>&f,int cp,int hp,int L,int nx,bool mixed,bool rev){ // cp=c' (c=cp^1), hp hole
  iota(f.begin(),f.end(),0); vector<char>us(n,0);us[hp]=us[hp^1]=us[cp]=us[cp^1]=1;
  auto fx=[&](){for(int g=0;g<50;g++){int x=2*np+rnd(n-2*np);if(!us[x]){us[x]=1;return x;}}return -1;};
  auto pr=[&](){for(int g=0;g<80;g++){int x=rnd(2*np);if(!us[x]){us[x]=us[x^1]=1;return x;}}return -1;};
  // cycle: c', A..., c, B...  each arc interior tau-reversed palindromic
  int p=rnd(L-1);if(p>L-2)return 0;int q=L-2-p;
  auto arc=[&](int k,vector<int>&c){vector<int>v(k);for(int i=0;i<k/2;i++){int x=pr();if(x<0)return false;v[i]=x;v[k-1-i]=x^1;}if(k&1){int x=fx();if(x<0)return false;v[k/2]=x;}for(int x:v)c.push_back(x);return true;};
  vector<int>c={cp};if(!arc(p,c))return 0;c.push_back(cp^1);if(!arc(q,c))return 0;if(rev)reverse(c.begin(),c.end());addcyc(f,c);
  for(int i=0;i<nx;i++){vector<int>X,Y;int r=L;if(L==4&&rnd(3)==0)r=2;if(L==6)r=(rnd(2)?3:6);for(int j=0;j<r;j++){int x=pr();if(x<0)return 0;X.push_back(x);Y.push_back(x^1);}
    int st=mixed?rnd(3):0; addcyc(f,X); if(st==0)reverse(Y.begin(),Y.end()); if(st<2)addcyc(f,Y);}
  return 1;}
vector<int> regular(vector<int> must,vector<int> forbid,int r,int m){auto T=subset(must,r*m,forbid,false);vector<int>f(n);iota(f.begin(),f.end(),0);if((int)T.size()!=r*m)return f;shuffle(T.begin(),T.end(),R);for(int i=0;i<m;i++)addcyc(f,vector<int>(T.begin()+i*r,T.begin()+i*r+r));return f;}
int rk(vector<vector<ll>>&M){int r=0;int C=M[0].size();for(int c=0;c<C;c++){int p=-1;for(size_t i=r;i<M.size();i++)if(M[i][c]){p=i;break;}if(p<0)continue;swap(M[r],M[p]);ll b=M[r][c],e=P-2,iv=1;while(e){if(e&1)iv=iv*b%P;b=b*b%P;e>>=1;}
  for(size_t i=r+1;i<M.size();i++)if(M[i][c]){ll q=M[i][c]*iv%P;for(int j=c;j<C;j++)M[i][j]=(M[i][j]+(P-q)*M[r][j])%P;}r++;}return r;}
int main(int ac,char**av){int mode=atoi(av[1]),cp=atoi(av[2]);n=atoi(av[3]);np=atoi(av[4]);double secs=atof(av[5]);R.seed(atoi(av[6]));
 auto t0=chrono::steady_clock::now();ll tr=0,cons=0,h1=0,nb=0;map<int,ll>def;int found=0;int orb=np+n-2*np;
 while(found<3){ if((tr&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)break; tr++;
  vector<int>f(n),h(n);
  if(mode==1){ iota(f.begin(),f.end(),0);
     int L=2+rnd(6); vector<int>pool;for(int x=4;x<n;x++)pool.push_back(x);shuffle(pool.begin(),pool.end(),R);size_t pi=0;bool bad=0;
     auto take=[&](){if(pi>=pool.size()){bad=1;return 4;}return pool[pi++];};
     if(rnd(2)&&L>=3){int kk=1+rnd(L-1);if(2*kk==L)continue;vector<int>c(L,-1);c[0]=1;c[kk]=2;c[L-kk]=3;for(int&x:c)if(x<0)x=take();if(bad)continue;addcyc(f,c);}
     else {L=2+rnd(3);vector<int>c(L);c[0]=1;for(int j=1;j<L;j++)c[j]=take();int mm=2+rnd(2);vector<int>d(L*mm,-1);d[0]=2;d[L*(1+rnd(mm-1))]=3;for(int&x:d)if(x<0)x=take();if(bad)continue;addcyc(f,c);addcyc(f,d);if(rnd(2))L*=mm;}
     int ex=rnd(4);for(int e=0;e<ex;e++){int l=L;for(int t=2;t<L;t++)if(L%t==0&&rnd(3)==0)l=t;if(pi+l>pool.size())break;vector<int>c;for(int j=0;j<l;j++)c.push_back(take());addcyc(f,c);}}
  else if(mode==2){if(!structured(f,2,0,4+rnd(3),1+rnd(2),false,rnd(2)))continue;if(f[2]==3||f[3]==2)continue;}
  else if(mode==5){if(!structured(f,2,0,3,1+rnd(2),false,rnd(2)))continue;}
  else {int r=2+rnd(4),m=1+rnd(4);if(rnd(2)){if(r*m<2)continue;f=regular({2,3},{0,1},r,m);}else if(!structured(f,2,0,3+rnd(2),1+rnd(2),true,rnd(2)))continue;
     bool com=1,inv=1;for(int z=2;z<n;z++){com&=f[tau(z)]==tau(f[z]);inv&=f[tau(f[z])]==tau(z);} if(com||inv)continue;}
  if(cp){ if(!structured(h,0,2,3+(rnd(3)==0),rnd(3)?1:2,rnd(2),rnd(2)))continue; }
  for(int x=0;x<n*n;x++)par[x]=x;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){uni(S(x,y),S(tau(x),tau(y)));if(x&&y)uni(S(f[x],f[y]),tw(x,y));if(cp&&x!=2&&y!=2)uni(S(h[x],h[y]),tw(x,y));}
  if(fnd(S(1,3))==fnd(S(1,2)))continue; cons++;
  vector<int> roots;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(fnd(S(x,y))==S(x,y))roots.push_back(S(x,y));
  if((int)roots.size()<orb/2)continue;
  vector<char>col(n*n);
  for(int rep=0;rep<12;rep++){ for(int r:roots)col[r]=R()&1; col[fnd(S(1,3))]=1;col[fnd(S(1,2))]=0;
   vector<vector<int>>A(n,vector<int>(n));vector<int>d(n);for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(col[fnd(S(x,y))]){A[x][y]=A[y][x]=1;d[x]++;d[y]++;}
   if(*min_element(d.begin(),d.end())<2||*max_element(d.begin(),d.end())>n-3)continue;
   // nonbridge
   vector<int>vis(np);vector<int>q={0};vis[0]=1;while(q.size()){int i=q.back();q.pop_back();for(int j=0;j<np;j++)if(!vis[j]&&!(i+j==1)&&A[2*i][2*j]!=A[2*i][2*j+1]){vis[j]=1;q.push_back(j);}} if(!vis[1])continue; nb++;
   vector<int>o;for(int i=0;i<np;i++)o.push_back(2*i);for(int i=2*np;i<n;i++)o.push_back(i);
   vector<vector<ll>>M;vector<ll>w(n,1);for(int t=0;t<orb;t++){vector<ll>r;for(int x:o)r.push_back(w[x]);M.push_back(r);vector<ll>z(n);for(int x=0;x<n;x++){for(int y=0;y<n;y++)if(A[x][y])z[x]+=w[y];z[x]%=P;}w=z;}
   set<int>D(d.begin(),d.end());for(int e:D){vector<ll>r;for(int x:o)r.push_back(d[x]==e);M.push_back(r);}
   int rr=rk(M);def[orb-rr]++; static map<int,int> dumped; if(rr<orb&&orb-rr<=2&&ac>7&&dumped[orb-rr]<4){dumped[orb-rr]++;char nm[200];sprintf(nm,"%s_def%d_%d.txt",av[7],orb-rr,dumped[orb-rr]);ofstream F(nm);F<<"n "<<n<<"\ntau";for(int x=0;x<n;x++)F<<" "<<tau(x);F<<"\nedges";for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x][y])F<<" "<<x<<"-"<<y;F<<"\n";}if(rr<orb)continue; h1++; 
   char nm[200];sprintf(nm,"cand_m%d_c%d_n%d_s%s_%d.txt",mode,cp,n,av[6],found);ofstream F(nm);F<<"n "<<n<<"\ntau";for(int x=0;x<n;x++)F<<" "<<tau(x);F<<"\nedges";for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x][y])F<<" "<<x<<"-"<<y;F<<"\n";found++;break;}
 }
 printf("mode %d couple %d n %d np %d draws %lld consistent %lld H1 %lld nonbridge %lld defects:",mode,cp,n,np,tr,cons,h1,nb);for(auto&p:def)printf(" %d:%lld",p.first,p.second);puts("");}
