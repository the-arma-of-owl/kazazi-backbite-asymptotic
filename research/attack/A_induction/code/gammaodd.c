// gammaodd.c — odd-order Gamma check.  H of order N=2h+1, delta>=h.  D = {deg = h}.
// For every S ⊇ D with |S| >= h+1, let S* = {p in S : some Ham path of H ends at p}.
// Check Gamma_H[S*] connected (or S* empty).  Fast path: (N+1)-closure complete => Ham-connected.
// Also reports separately graphs that are Hamiltonian vs not.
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
static int hamcycle(void){ unsigned full=(1u<<n)-1; // need a Ham path from 0 ending at a neighbour of 0
  unsigned starts0 = 0; for(int v=0;v<n;v++) if((adj[0]>>v)&1) if((HP[(size_t)full*16+v]>>0)&1) return 1; return 0; }
int main(void){ HP=malloc(((size_t)1<<16)*16*2);
  char line[256]; long graphs=0,fast=0,slow=0,bad_ham=0,bad_nonham=0,nonham=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int h=(n-1)/2; unsigned full=(1u<<n)-1;
    { unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1; while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
      int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp){fast++;continue;} }
    slow++; hampairs(); int isham=hamcycle(); if(!isham) nonham++;
    unsigned D=0, ends=0; for(int v=0;v<n;v++){ if(__builtin_popcount(adj[v])==h) D|=1u<<v; if(ham[v]) ends|=1u<<v; }
    unsigned rest=full&~D; int fail=0; unsigned failS=0;
    for(unsigned sub=rest;;sub=(sub-1)&rest){ unsigned S=D|sub; if(__builtin_popcount(S)>=h+1){ unsigned Ss=S&ends; if(Ss){
          int s0=__builtin_ctz(Ss); unsigned seen=1u<<s0, fr=seen; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=ham[v]&Ss&~seen; seen|=nw; fr|=nw;}
          if(seen!=Ss){fail=1;failS=S;break;} } }
      if(sub==0)break; }
    if(fail){ if(isham)bad_ham++; else bad_nonham++; printf("GAMMAODD_FAIL %s ham=%d S=%x D=%x ends=%x\n",line,isham,failS,D,ends); fflush(stdout);} }
  printf("SUMMARY graphs=%ld closure_complete=%ld dp=%ld nonham=%ld fail_ham=%ld fail_nonham=%ld\n",graphs,fast,slow,nonham,bad_ham,bad_nonham); return 0; }
