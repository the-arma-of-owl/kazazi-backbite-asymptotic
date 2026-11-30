// oddphi.c — odd order, delta>=h, Hamiltonian, closure (thr N+1) incomplete: classify failing pairs by type
// of their endpoints in the closure C: T (deg>=h+2), M (deg=h+1), L (deg=h). Prints counts per type pair and
// examples of pairs involving L.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static uint16_t *HP; static unsigned ham[16];
static void hampairs(void){ unsigned full=(1u<<n)-1; size_t sz=((size_t)1<<n)*16; memset(HP,0,sz*2);
  for(int s=0;s<n;s++) HP[((size_t)1<<s)*16+s]=1u<<s;
  for(unsigned mask=1;mask<=full;mask++){ for(unsigned e=mask;e;e&=e-1){int v=__builtin_ctz(e); uint16_t st=HP[(size_t)mask*16+v]; if(!st)continue;
      unsigned nb=adj[v]&~mask; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; HP[(size_t)(mask|1u<<w)*16+w]|=st;}}}
  for(int v=0;v<n;v++) ham[v]=HP[(size_t)full*16+v]&~(1u<<v); }
int main(int argc,char**argv){ int ex=argc>1; HP=malloc(((size_t)1<<16)*16*2); char line[256]; long cnt[3][3]; memset(cnt,0,sizeof cnt); long graphs=0,hamg=0,withphi=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int h=(n-1)/2; unsigned full=(1u<<n)-1; unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1;
    while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
    int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp) continue;
    hampairs(); int isham=0; for(int v=0;v<n;v++) if(((adj[0]>>v)&1) && ((HP[(size_t)full*16+v])&1u)) isham=1; if(!isham) continue; hamg++;
    int ty[16]; for(int v=0;v<n;v++){ int d=__builtin_popcount(c[v]); ty[v]= d>=h+2?0:(d==h+1?1:2); }
    int any=0; for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(!((ham[u]>>v)&1)){ any=1; int a=ty[u],b=ty[v]; if(a>b){int t=a;a=b;b=t;} cnt[a][b]++; if(ex && (b==2 || (a==0&&b==1))) printf("LPAIR %s %d-%d types %d%d\n",line,u,v,ty[u],ty[v]); }
    if(any) withphi++; }
  printf("SUMMARY graphs=%ld ham_closure_incomplete=%ld with_phi=%ld failing pairs by type (0=T,1=M,2=L): TT=%ld TM=%ld TL=%ld MM=%ld ML=%ld LL=%ld\n",graphs,hamg,withphi,cnt[0][0],cnt[0][1],cnt[0][2],cnt[1][1],cnt[1][2],cnt[2][2]); return 0; }
