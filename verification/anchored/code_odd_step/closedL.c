// closedL.c — odd order N=2h+1, delta>=h.  C = (N+1)-closure of H, L = {deg_C = h}.
// For Hamiltonian H check: (C2) every pair in L x L has a Ham path in H;
//                          (C1) every vertex v not in L that is an end has a Ham-path partner in L (if L nonempty).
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
int main(void){ HP=malloc(((size_t)1<<16)*16*2); char line[256]; long graphs=0,checked=0,f2=0,f1=0,nonham=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int h=(n-1)/2; unsigned full=(1u<<n)-1; unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1;
    while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
    int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp) continue;
    hampairs(); int isham=0; for(int v=0;v<n;v++) if(((adj[0]>>v)&1) && ((HP[(size_t)full*16+v])&1u)) isham=1;
    if(!isham){nonham++; continue;} checked++;
    unsigned L=0; for(int v=0;v<n;v++) if(__builtin_popcount(c[v])==h) L|=1u<<v;
    int bad2=0,bad1=0;
    for(unsigned e=L;e;e&=e-1){int x=__builtin_ctz(e); if((ham[x]&L)!=(L&~(1u<<x))) bad2=1;}
    if(L) for(int v=0;v<n;v++) if(!((L>>v)&1) && ham[v] && !(ham[v]&L)) bad1=1;
    if(bad2){f2++; printf("C2_FAIL %s L=%x\n",line,L);} if(bad1){f1++; printf("C1_FAIL %s L=%x\n",line,L);} fflush(stdout); }
  printf("SUMMARY graphs=%ld closure_incomplete_ham=%ld nonham=%ld C2_fail=%ld C1_fail=%ld\n",graphs,checked,nonham,f2,f1); return 0; }
