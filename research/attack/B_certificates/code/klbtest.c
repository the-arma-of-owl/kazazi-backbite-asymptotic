// klbtest.c -- vertex-level tests of the anchored reduction (own code).
// For each graph F (graph6, n<=12), each b, each non-edge e=uv (mode -b: only v=b),
// each Hamiltonian path P of J=F+e ending at b that uses e, check:
//  (T1) P has an anchored exit (Lemma 3_b), and every anchored exit is a Ham path of F ending at b;
//  (T2) for every front move P->P' in J keeping e (incl. j=2), every anchored exit of P and of P'
//       lie in the same component of R_b(F)  [anchored Key Lemma, vertex level].
// Option -dsum: instead of Dirac input, test Lemma 3_b for all pairs with d(u)+d(v)>=n (any graph).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXN 13
static int n; static unsigned adj[MAXN], jadj[MAXN];
#define E(a,b) ((adj[a]>>(b))&1)
#define J(a,b) ((jadj[a]>>(b))&1)
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static u64 enc(const int*w){u64 c=0;for(int i=0;i<n;i++)c|=(u64)w[i]<<(4*i);return c;} // w[0]=front
static void dec(u64 c,int*w){for(int i=0;i<n;i++)w[i]=(c>>(4*i))&15;}
static u64*fp; static size_t nfp,capf; static int*comp;
static int tmp[MAXN];
static void dfsF(int d,unsigned used){ if(d==n){int w[MAXN];for(int i=0;i<n;i++)w[i]=tmp[n-1-i]; if(nfp==capf){capf=capf?capf*2:1<<16;fp=realloc(fp,capf*8);} fp[nfp++]=enc(w); return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int x=__builtin_ctz(c);c&=c-1;tmp[d]=x;dfsF(d+1,used|1u<<x);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findF(u64 c){size_t lo=0,hi=nfp;while(lo<hi){size_t m=(lo+hi)/2;if(fp[m]<c)lo=m+1;else hi=m;}return(lo<nfp&&fp[lo]==c)?(long)lo:-1;}
static long ncomp;
static void components(void){ comp=realloc(comp,nfp*sizeof(int)); for(size_t i=0;i<nfp;i++)comp[i]=-1; static uint32_t*q; q=realloc(q,nfp*4); ncomp=0;
  for(size_t s=0;s<nfp;s++){ if(comp[s]>=0)continue; size_t h=0,t=0; q[t++]=s; comp[s]=ncomp;
    while(h<t){ int w[MAXN],z[MAXN]; dec(fp[q[h++]],w); for(int k=3;k<=n;k++){ if(!E(w[0],w[k-1]))continue; for(int x=0;x<k-1;x++)z[x]=w[k-2-x]; for(int x=k-1;x<n;x++)z[x]=w[x]; long id=findF(enc(z)); if(id<0){fprintf(stderr,"BUG\n");exit(2);} if(comp[id]<0){comp[id]=ncomp;q[t++]=id;} } }
    ncomp++; } }
// anchored exits of P (front-reading p[0..n-1], p[n-1]=b) w.r.t. e at positions m-1,m (0-based m-1,m)
static int exits(const int*p,int m,u64*out){ // m: 1-based index of x=p[m-1], y=p[m]
  int cnt=0; int x=p[m-1], y=p[m]; int z[MAXN];
  for(int c=0;c<=n-1;c++){ if(c==m)continue;
    if(c<m){ if(!E(y,p[c]))continue; if(c>=1&&!E(x,p[c-1]))continue; int t=0; for(int i=0;i<c;i++)z[t++]=p[i]; for(int i=m-1;i>=c;i--)z[t++]=p[i]; for(int i=m;i<n;i++)z[t++]=p[i]; out[cnt++]=enc(z); }
    else { if(!E(x,p[c-1]))continue; if(c<=n-1 && !E(y,p[c]))continue; int t=0; for(int i=0;i<m;i++)z[t++]=p[i]; for(int i=c-1;i>=m;i--)z[t++]=p[i]; for(int i=c;i<n;i++)z[t++]=p[i]; out[cnt++]=enc(z); } }
  return cnt; }
static long cfgs=0, nonex=0, badexit=0, klfail=0, paths_e=0;
static int eu,ev,B;
static int pth[MAXN];
static void check_path(void){ // pth[0..n-1] front..b, uses e
  paths_e++;
  int m=-1; for(int i=0;i+1<n;i++){ if((pth[i]==eu&&pth[i+1]==ev)||(pth[i]==ev&&pth[i+1]==eu)){m=i+1;break;} }
  u64 ex[MAXN+2]; int ne=exits(pth,m,ex);
  if(ne==0){ nonex++; return; }
  for(int i=0;i<ne;i++){ if(findF(ex[i])<0){ badexit++; } }
  if(getenv("ONLYEXIT")) return;
  int c0=comp[findF(ex[0])];
  // front moves keeping e, plus j=2
  int p2[MAXN];
  for(int j=2;j<=n;j++){ if(j==m+1)continue; if(!E(pth[0],pth[j-1]))continue; // p1~pj in F (j=2: path edge, must be F-edge)
    for(int x=0;x<j-1;x++)p2[x]=pth[j-2-x]; for(int x=j-1;x<n;x++)p2[x]=pth[x];
    int m2=-1; for(int i=0;i+1<n;i++){ if((p2[i]==eu&&p2[i+1]==ev)||(p2[i]==ev&&p2[i+1]==eu)){m2=i+1;break;} }
    u64 ex2[MAXN+2]; int ne2=exits(p2,m2,ex2);
    for(int i=0;i<ne2;i++){ long id=findF(ex2[i]); if(id<0){badexit++;continue;} cfgs+=ne; if(comp[id]!=c0) klfail++; }
    for(int i=1;i<ne;i++){ if(comp[findF(ex[i])]!=c0) klfail++; }
  }
}
static void dfsJ(int d,unsigned used){ // build from back: tmp[0]=b
  if(d==n){ for(int i=0;i<n;i++)pth[i]=tmp[n-1-i]; // check uses e
    int uses=0; for(int i=0;i+1<n;i++) if((tmp[i]==eu&&tmp[i+1]==ev)||(tmp[i]==ev&&tmp[i+1]==eu)) uses=1;
    if(uses) check_path(); return; }
  unsigned c=jadj[tmp[d-1]]&~used; while(c){int x=__builtin_ctz(c);c&=c-1;tmp[d]=x;dfsJ(d+1,used|1u<<x);} }
int main(int argc,char**argv){
  int onlyb=0, dsum=0; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-b"))onlyb=1; if(!strcmp(argv[i],"-dsum"))dsum=1; }
  char line[256]; long graphs=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    for(B=0;B<n;B++){ nfp=0; tmp[0]=B; dfsF(1,1u<<B); qsort(fp,nfp,8,cmpu); components();
      for(int u=0;u<n;u++) for(int v=u+1;v<n;v++){ if(E(u,v))continue; if(onlyb && u!=B && v!=B)continue;
        if(dsum && __builtin_popcount(adj[u])+__builtin_popcount(adj[v])<n) continue;
        eu=u; ev=v; memcpy(jadj,adj,sizeof adj); jadj[u]|=1u<<v; jadj[v]|=1u<<u;
        tmp[0]=B; dfsJ(1,1u<<B); } } }
  printf("SUMMARY graphs=%ld J-paths-using-e=%ld no_exit=%ld bad_exit=%ld configs=%ld KL_fail=%ld\n",graphs,paths_e,nonex,badexit,cfgs,klfail);
  return 0; }
