// lsearch.c — targeted local search for fixed-endpoint counterexamples (n<=16).
// State: graph G with delta(G) >= ceil(n/2).  Objective (to minimise), lexicographic:
//   f(G) = ( -max_b comps(R_b(G)),  min_b gap_b(G) )
// where gap_b is an estimate of the spectral gap of the lazy random walk on R_b(G)
// (power iteration, fixed number of steps; a SMALL gap = R_b close to disconnecting).
// Moves: (1) edge swap ab,cd -> ac,bd ; (2) delete an edge between two vertices of degree > ceil(n/2)
//        and add a random non-edge ; (3) delete a removable edge (keeps delta) ;
// acceptance: simulated annealing on log(gap).  Any graph with comps>1 is printed as FOUND.
// usage: lsearch n steps seed [maxpaths] [iters]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define MAXN 16
typedef uint64_t u64;
static int n; static unsigned adj[MAXN];
static u64 rs=0x9E3779B97F4A7C15ULL; static u64 rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}
static u64*paths; static size_t np,cap,maxp=4000000; static int tmp[MAXN]; static int toobig;
static void push(void){u64 c=0;for(int i=n-1;i>=0;i--)c=(c<<4)|(u64)tmp[i]; if(np==cap){cap=cap?cap*2:1<<16;paths=realloc(paths,cap*8);} paths[np++]=c; if(np>maxp)toobig=1;}
static void dfs(int d,unsigned used){ if(toobig)return; if(d==n){push();return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|1u<<w);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
static uint32_t*nbr; static size_t nbrcap; static uint32_t*off; static size_t offcap;
static double*x,*y,*sq; static size_t veccap; static int ITERS=40;
// returns comps (exact, via BFS on CSR) and gap estimate in *gap
static long eval_b(int b,double*gap){
  np=0; toobig=0; tmp[0]=b; dfs(1,1u<<b); if(toobig) return -1; if(np==0){*gap=1;return 0;}
  qsort(paths,np,8,cmpu);
  if(offcap<np+1){offcap=np+1;off=realloc(off,offcap*4);}
  size_t m=0; off[0]=0;
  for(size_t id=0;id<np;id++){ u64 c=paths[id]; int q[MAXN]; for(int i=0;i<n;i++)q[i]=(c>>(4*i))&15; int f=q[n-1];
    for(int k=3;k<=n;k++){ int wk=q[n-k]; if(!((adj[f]>>wk)&1))continue;
      u64 cc=c&(((u64)1<<(4*(n-k+1)))-1); for(int j=1;j<=k-1;j++)cc|=(u64)q[n-j]<<(4*(n-k+j));
      long j2=findc(cc); if(j2<0){fprintf(stderr,"BUG\n");exit(2);} if(m>=nbrcap){nbrcap=nbrcap?nbrcap*2:1<<20;nbr=realloc(nbr,nbrcap*4);} nbr[m++]=(uint32_t)j2; }
    off[id+1]=(uint32_t)m; }
  // components
  if(veccap<np){veccap=np;x=realloc(x,np*8);y=realloc(y,np*8);sq=realloc(sq,np*8);}
  uint32_t*comp=(uint32_t*)y; for(size_t i=0;i<np;i++)comp[i]=0xffffffffu; // reuse y temporarily
  uint32_t*qq=(uint32_t*)x; long comps=0;
  for(size_t s=0;s<np;s++){ if(comp[s]!=0xffffffffu)continue; size_t h=0,t=0; qq[t++]=s; comp[s]=comps; while(h<t){uint32_t u=qq[h++]; for(uint32_t e=off[u];e<off[u+1];e++){uint32_t w=nbr[e]; if(comp[w]==0xffffffffu){comp[w]=comps;qq[t++]=w;}}} comps++; }
  if(comps>1){*gap=0;return comps;}
  // spectral gap estimate of lazy walk: S = D^-1/2 A D^-1/2, M=(I+S)/2, top vector sqrt(d)
  double nrm=0; for(size_t i=0;i<np;i++){ sq[i]=sqrt((double)(off[i+1]-off[i])); nrm+=sq[i]*sq[i]; } nrm=sqrt(nrm); for(size_t i=0;i<np;i++)sq[i]/=nrm;
  for(size_t i=0;i<np;i++) x[i]=urand()-0.5;
  double lam=0;
  for(int it=0;it<ITERS;it++){
    double d=0; for(size_t i=0;i<np;i++)d+=x[i]*sq[i]; double s2=0; for(size_t i=0;i<np;i++){x[i]-=d*sq[i]; s2+=x[i]*x[i];} s2=sqrt(s2); for(size_t i=0;i<np;i++)x[i]/=s2;
    for(size_t i=0;i<np;i++){ double acc=0; double di=off[i+1]-off[i]; for(uint32_t e=off[i];e<off[i+1];e++){uint32_t w=nbr[e]; acc+=x[w]/sqrt(di*(off[w+1]-off[w]));} y[i]=0.5*(x[i]+acc); }
    double num=0; for(size_t i=0;i<np;i++)num+=x[i]*y[i]; lam=num; double*t=x;x=y;y=t; }
  *gap=1-lam; return 1;
}
static int t_req;
static int deg(int v){return __builtin_popcount(adj[v]);}
static int ok_deg(void){for(int v=0;v<n;v++)if(deg(v)<t_req)return 0;return 1;}
static void g6out(char*s){int k=0; s[0]=n+63; int pos=1,acc=0,bits=0; for(int j=1;j<n;j++)for(int i=0;i<j;i++){acc=(acc<<1)|((adj[i]>>j)&1); bits++; if(bits==6){s[pos++]=acc+63;acc=0;bits=0;} k++;} if(bits){acc<<=(6-bits); s[pos++]=acc+63;} s[pos]=0;}
static double evalG(long*worstc,int*worstb,size_t*mp){ double best=1e9; *worstc=1; *worstb=-1; *mp=0;
  for(int b=0;b<n;b++){ double g; long c=eval_b(b,&g); if(np>*mp)*mp=np; if(c<0) return -1; if(c==0) return -2; if(c>*worstc){*worstc=c;*worstb=b;} if(g<best){best=g; if(*worstc==1)*worstb=b;} }
  return best; }
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;} n=atoi(argv[1]); long steps=atol(argv[2]); rs^=strtoull(argv[3],0,10)*0x2545F4914F6CDD1DULL; if(argc>4)maxp=strtoull(argv[4],0,10); if(argc>5)ITERS=atoi(argv[5]);
  t_req=(n+1)/2; if(argc>6)t_req=atoi(argv[6]);
  // initial: random graph pushed to delta = t_req, then thinned
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(urand()<0.5){adj[i]|=1u<<j;adj[j]|=1u<<i;}
  for(int v=0;v<n;v++) while(deg(v)<t_req){int u=rnd()%n; if(u!=v&&!((adj[v]>>u)&1)){adj[v]|=1u<<u;adj[u]|=1u<<v;}}
  for(int r=0;r<200;r++){int a=rnd()%n,b=rnd()%n; if(a!=b&&((adj[a]>>b)&1)&&deg(a)>t_req&&deg(b)>t_req){adj[a]&=~(1u<<b);adj[b]&=~(1u<<a);}}
  long wc; int wb; size_t mp; double cur=evalG(&wc,&wb,&mp); double T=0.3; char s[64];
  while(cur<0){ // too many paths: thin more
    int a=rnd()%n,b=rnd()%n; if(a!=b&&((adj[a]>>b)&1)&&deg(a)>t_req&&deg(b)>t_req){adj[a]&=~(1u<<b);adj[b]&=~(1u<<a);} cur=evalG(&wc,&wb,&mp);}
  g6out(s); printf("START %s gap=%.6g maxpaths=%zu\n",s,cur,mp); fflush(stdout);
  double bestv=cur; unsigned bestadj[MAXN]; memcpy(bestadj,adj,sizeof adj);
  for(long st=0;st<steps;st++){
    unsigned save[MAXN]; memcpy(save,adj,sizeof adj);
    int mv=rnd()%3;
    if(mv==0){ int a=rnd()%n,b=rnd()%n,c=rnd()%n,d=rnd()%n; if(a==b||c==d||a==c||a==d||b==c||b==d)continue;
      if(!((adj[a]>>b)&1)||!((adj[c]>>d)&1)||((adj[a]>>c)&1)||((adj[b]>>d)&1))continue;
      adj[a]&=~(1u<<b);adj[b]&=~(1u<<a);adj[c]&=~(1u<<d);adj[d]&=~(1u<<c); adj[a]|=1u<<c;adj[c]|=1u<<a;adj[b]|=1u<<d;adj[d]|=1u<<b; }
    else if(mv==1){ int a=rnd()%n,b=rnd()%n,c=rnd()%n,d=rnd()%n; if(a==b||c==d)continue; if(!((adj[a]>>b)&1)||((adj[c]>>d)&1))continue;
      adj[a]&=~(1u<<b);adj[b]&=~(1u<<a); adj[c]|=1u<<d;adj[d]|=1u<<c; }
    else { int a=rnd()%n,b=rnd()%n; if(a==b||!((adj[a]>>b)&1))continue; adj[a]&=~(1u<<b);adj[b]&=~(1u<<a); }
    if(!ok_deg()){memcpy(adj,save,sizeof adj);continue;}
    long c2; int b2; size_t mp2; double v=evalG(&c2,&b2,&mp2);
    if(v==-1){memcpy(adj,save,sizeof adj);continue;} // too big
    g6out(s);
    if(c2>1){ printf("FOUND %s b=%d comps=%ld\n",s,b2,c2); fflush(stdout); memcpy(bestadj,adj,sizeof adj); bestv=0; break; }
    double acc = (v<=cur)?1.0:exp((log(cur)-log(v))/T);
    if(urand()<acc){ cur=v; if(v<bestv){bestv=v; memcpy(bestadj,adj,sizeof adj); printf("BEST step=%ld %s gap=%.6g worstb=%d paths<=%zu\n",st,s,v,b2,mp2); fflush(stdout);} }
    else memcpy(adj,save,sizeof adj);
    T*=0.999; if(T<0.02)T=0.02;
  }
  memcpy(adj,bestadj,sizeof adj); g6out(s); printf("FINAL %s gap=%.6g\n",s,bestv); return 0;
}
