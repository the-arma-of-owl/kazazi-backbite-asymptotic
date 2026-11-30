// ucheck.c — universal-anchor lemma check: for every graph H (graph6, n<=9):
//   #components of R(H) (Kazazi: Ham paths up to reversal, backbites at both ends)
//   == #components of R_c(K_1 v H) (FE graph at a universal anchor c).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>15)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static u64*P; static size_t np,cap; static int t[16];
static u64 enc(const int*a,int m){u64 c=0; for(int i=m-1;i>=0;i--) c=(c<<4)|(u64)a[i]; return c;}
static void push(u64 c){ if(np==cap){cap=cap?cap*2:1<<12;P=realloc(P,cap*8);} P[np++]=c; }
static void dfs(int d,unsigned used,int m,unsigned*A){ if(d==m){push(enc(t,m));return;} unsigned c=(d==0)?((1u<<m)-1):(A[t[d-1]]&~used); while(c){int w=__builtin_ctz(c);c&=c-1;t[d]=w;dfs(d+1,used|1u<<w,m,A);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(P[m]<c)lo=m+1;else hi=m;}return(lo<np&&P[lo]==c)?(long)lo:-1;}
// generic component count where neighbours of an oriented sequence are produced by gen()
static long comps(int m, unsigned*A, int mode){ // mode 0: R(H) on oriented paths (both-end backbites + reversal);  mode 1: R_c with c=last fixed
  np=0; if(mode==0) dfs(0,0,m,A); else { // paths ending at vertex m-1
    // enumerate sequences with t[m-1]=m-1: build from back
    np=0; int c=m-1; // reuse dfs from c backwards: sequences w_1..w_m with w_m=c ; store as array a[0..m-1] = w_1..w_m
    // simple: enumerate all oriented Ham paths and keep those ending at c
    size_t keep=0; dfs(0,0,m,A); for(size_t i=0;i<np;i++){ int last=(P[i]>>(4*(m-1)))&15; if(last==c) P[keep++]=P[i]; } np=keep; }
  qsort(P,np,8,cmpu); uint8_t*vis=calloc(np,1); uint32_t*q=malloc(np*4); long cc=0;
  for(size_t s=0;s<np;s++){ if(vis[s])continue; cc++; size_t h=0,tl=0; q[tl++]=s; vis[s]=1;
    while(h<tl){ u64 code=P[q[h++]]; int a[16]; for(int i=0;i<m;i++) a[i]=(code>>(4*i))&15;
      int b[16];
      for(int side=0; side<(mode==0?2:1); side++){ int w[16]; for(int i=0;i<m;i++) w[i]= side? a[m-1-i] : a[i]; // w[0] = moving end
        for(int k=2;k<m;k++){ if(!((A[w[0]]>>w[k])&1)) continue; // target w[k] (0-based), k>=2
          for(int i=0;i<k;i++) b[i]=w[k-1-i]; for(int i=k;i<m;i++) b[i]=w[i];
          int out[16]; for(int i=0;i<m;i++) out[i]= side? b[m-1-i] : b[i];
          long id=findc(enc(out,m)); if(id<0){fprintf(stderr,"BUG\n");exit(2);} if(!vis[id]){vis[id]=1;q[tl++]=id;} } }
      if(mode==0){ int r[16]; for(int i=0;i<m;i++) r[i]=a[m-1-i]; long id=findc(enc(r,m)); if(id>=0&&!vis[id]){vis[id]=1;q[tl++]=id;} } } }
  free(vis); free(q); return cc; }
int main(void){ char line[256]; long graphs=0,bad=0,tested=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    long r=comps(n,adj,0); unsigned A2[16]; memcpy(A2,adj,sizeof A2); A2[n]=(1u<<n)-1; for(int i=0;i<n;i++) A2[i]|=1u<<n;
    long rc=comps(n+1,A2,1); if(r>0||rc>0) tested++; if(r!=rc){bad++; printf("MISMATCH %s R=%ld Rc=%ld\n",line,r,rc);} }
  printf("SUMMARY graphs=%ld with_paths=%ld mismatches=%ld\n",graphs,tested,bad); return 0; }
