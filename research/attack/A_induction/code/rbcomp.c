// rbconn.c — fixed-endpoint conjecture checker.  stdin: graph6 lines (n<=16).
// For every vertex b decide whether R_b(G) (Ham paths with endpoint b, Posa rotations
// at the other end) is connected.
// Pruning (optional, -s): skip (G,b) if G contains a spanning skeleton J with b mapped to
// a vertex verified "good" for J by bforce.c (all orderings ending at b reach one fixed
// J-path via J-adding front backbites).  Skeletons used:
//   SQ : square path P_n^2 with b at position 0,1,2 (or symmetric end)  [good for n=7..12, see logs]
//   C13: circulant C_n(1,3), any vertex (vertex-transitive)              [good for n=7..12, see logs]
// -x : disable pruning (exhaustive for every b)   -v : print component sizes for failures
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 16
typedef uint64_t u64;
static int n; static unsigned adj[MAXN];
static int use_sq=1,use_c13=1,verbose=0,onlyb=-1; static size_t maxpaths=(size_t)1<<62; static int toobig;
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
#define E(a,b) ((adj[a]>>(b))&1)
// ---- square path extension: last two a,b used
static int sq_ext(int a,int b,unsigned used,int cnt){ if(cnt==n)return 1; unsigned c=adj[a]&adj[b]&~used; while(c){int w=__builtin_ctz(c);c&=c-1; if(sq_ext(b,w,used|1u<<w,cnt+1))return 1;} return 0;}
static int has_sq_anchored(int b){ // b at position 0,1 or 2 of a spanning P_n^2
  unsigned nb=adj[b];
  for(unsigned x1=nb;x1;x1&=x1-1){int x=__builtin_ctz(x1);
    for(unsigned y1=nb&adj[x];y1;y1&=y1-1){int y=__builtin_ctz(y1);
      unsigned u=(1u<<b)|(1u<<x)|(1u<<y);
      if(sq_ext(x,y,u,3))return 1;   // b,x,y,...
      if(sq_ext(b,y,u,3))return 1;   // x,b,y,...
      if(sq_ext(x,b,u,3))return 1;   // y,x,b,...  (positions x,b swapped variants covered by loops)
    }}
  return 0;}
// ---- C_n(1,3) with v0=b
static int cv[MAXN];
static int c13_dfs(int d,unsigned used){
  if(d==n){ // closing edges: v_{n-1}v_0, v_{n-3}v_0, v_{n-2}v_1, v_{n-1}v_2
    return E(cv[n-1],cv[0])&&E(cv[n-3],cv[0])&&E(cv[n-2],cv[1])&&E(cv[n-1],cv[2]);}
  unsigned c=adj[cv[d-1]]&~used; if(d>=3)c&=adj[cv[d-3]];
  while(c){int w=__builtin_ctz(c);c&=c-1;cv[d]=w;if(c13_dfs(d+1,used|1u<<w))return 1;} return 0;}
static int has_c13_at(int b){ if(n<7)return 0; cv[0]=b; return c13_dfs(1,1u<<b);}
// ---- exhaustive R_b
static u64*paths; static size_t np,cap; static int tmp[MAXN],B;
static void push(void){u64 c=0;for(int i=n-1;i>=0;i--)c=(c<<4)|(u64)tmp[i]; if(np==cap){cap=cap?cap*2:1<<16;paths=realloc(paths,cap*8);} paths[np++]=c;}
// encoding: nibble i = position n-1-i read from front... simpler: code = sum tmp[i]<<(4*i) where tmp[0]=B (back end), tmp[n-1]=front
static void dfs(int d,unsigned used){ if(toobig)return; if(d==n){push(); if(np>maxpaths)toobig=1; return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|1u<<w);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
static uint8_t*vis; static size_t viscap; static uint32_t*queue; static size_t qcap;
static long comps_last; static size_t compsize[64]; static unsigned comppred[64], compfront[64];
// returns number of components (capped report), exact count
static long rb_components(int b){
  np=0; toobig=0; B=b; tmp[0]=b; dfs(1,1u<<b); if(toobig) return -1; if(np==0) return 0;
  qsort(paths,np,8,cmpu);
  if(viscap<np){viscap=np;vis=realloc(vis,np);} memset(vis,0,np);
  if(qcap<np){qcap=np;queue=realloc(queue,np*4);}
  long comps=0;
  for(size_t s=0;s<np;s++){ if(vis[s])continue; comps++; size_t h=0,t=0; queue[t++]=s; vis[s]=1;
    while(h<t){ u64 c=paths[queue[h++]]; int q[MAXN]; for(int i=0;i<n;i++){q[i]=(c>>(4*i))&15;} // q[0]=b ... q[n-1]=front
      // front is q[n-1]; in front-reading w_1=q[n-1], w_k=q[n-k]; need k>=3, w1~wk; result: w_{k-1}..w_1 w_k..w_n
      int f=q[n-1];
      for(int k=3;k<=n;k++){ int wk=q[n-k]; if(!E(f,wk))continue;
        // new front-reading: w_{k-1},...,w_1,w_k,...,w_n. In q-indexing (back to front): positions 0..n-k unchanged, then w_1..w_{k-1} i.e. q[n-1]..q[n-k+1] placed so that front is w_{k-1}
        u64 cc=c & ((k==n+0&&0)?0:((n-k+1)>=16?~0ULL:((1ULL<<(4*(n-k+1)))-1)));
        for(int j=1;j<=k-1;j++){ // w_j = q[n-j]; new back-to-front index of w_j: n-k+j
          cc|=(u64)q[n-j]<<(4*(n-k+j)); }
        long id=findc(cc); if(id<0){fprintf(stderr,"BUG missing path\n");exit(2);}
        if(!vis[id]){vis[id]=1;queue[t++]=id;} }
    }
    if(comps<=64){compsize[comps-1]=t; unsigned pr=0,fr=0; for(size_t i=0;i<t;i++){u64 cc=paths[queue[i]]; pr|=1u<<((cc>>4)&15); fr|=1u<<((cc>>(4*(n-1)))&15);} comppred[comps-1]=pr; compfront[comps-1]=fr;}
  }
  return comps;
}
static int hamcyc_dfs(int v,unsigned used,int cnt){ if(cnt==n) return E(v,0); unsigned c=adj[v]&~used; while(c){int w=__builtin_ctz(c);c&=c-1; if(hamcyc_dfs(w,used|1u<<w,cnt+1))return 1;} return 0;}
static int is_ham(void){ return hamcyc_dfs(0,1u,1); }
int main(int argc,char**argv){
  int prune=1; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-x"))prune=0; else if(!strcmp(argv[i],"-v"))verbose=1; else if(!strcmp(argv[i],"-vv"))verbose=2; else if(!strcmp(argv[i],"-nosq"))use_sq=0; else if(!strcmp(argv[i],"-noc13"))use_c13=0; else if(!strcmp(argv[i],"-b"))onlyb=atoi(argv[++i]); else if(!strcmp(argv[i],"-m"))maxpaths=strtoull(argv[++i],0,10);}
  char line[256]; long graphs=0,bad=0,pairs=0,skip_sq=0,skip_c13=0,direct=0,nohp=0; size_t maxp=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0]||line[0]=='>')continue; if(parse_g6(line)<0)continue; graphs++;
    int gbad=0;
    for(int b=0;b<n;b++){ if(onlyb>=0&&b!=onlyb)continue; pairs++;
      if(prune){ if(use_sq&&has_sq_anchored(b)){skip_sq++;continue;} if(use_c13&&has_c13_at(b)){skip_c13++;continue;} }
      direct++; long c=rb_components(b); if(c<0){printf("TOOBIG %s b=%d\n",line,b);fflush(stdout);continue;} if(np>maxp)maxp=np; if(c==0){nohp++;continue;}
      if(verbose>1&&c==1){printf("OK %s b=%d paths=%zu\n",line,b,np);fflush(stdout);}
      if(c>1){ gbad=1; printf("FAIL %s b=%d deg_b=%d ham=%d paths=%zu comps=%ld",line,b,__builtin_popcount(adj[b]),is_ham(),np,c); if(verbose){printf(" comps[size:pred:front]:");for(int i=0;i<c&&i<64;i++)printf(" %zu:%x:%x",compsize[i],comppred[i],compfront[i]);} printf("\n"); fflush(stdout);} }
    bad+=gbad; }
  printf("SUMMARY graphs=%ld pairs=%ld skip_sq=%ld skip_c13=%ld direct=%ld no_hampath=%ld max_paths=%zu failing_graphs=%ld\n",graphs,pairs,skip_sq,skip_c13,direct,nohp,maxp,bad);
  return 0;}
