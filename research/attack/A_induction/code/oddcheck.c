// oddcheck.c — odd order N=2h+1, delta>=h.  Checks
//  (E) endpoint lemma: v is an end of some Ham path  <=>  not[ H=K1 v 2K_h with v the centre ]
//                                                    and not[ H has an independent (h+1)-set avoiding v ]
//  (G) Gamma_odd: for all S ⊇ D (deg-h vertices), |S|>=h+1: Gamma_H[S ∩ Ends] connected.
// Fast path: (N+1)-closure complete => Hamilton-connected (all pairs good, all vertices ends).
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
static int hamcyc(void){ unsigned full=(1u<<n)-1; for(int v=0;v<n;v++) if(((adj[0]>>v)&1) && ((HP[(size_t)full*16+v]>>0)&1)) return 1; return 0; }
static int is_clique(unsigned S){ for(unsigned e=S;e;e&=e-1){int v=__builtin_ctz(e); if((adj[v]&S)!=(S&~(1u<<v)))return 0;} return 1;}
int main(void){ HP=malloc(((size_t)1<<16)*16*2);
  char line[256]; long graphs=0,fast=0,slow=0,emis=0,gfail=0,cleanfail=0,nwfail=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int h=(n-1)/2; unsigned full=(1u<<n)-1;
    { unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1; while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
      int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp){fast++;continue;} }
    slow++; hampairs();
    unsigned ends=0; for(int v=0;v<n;v++) if(ham[v]) ends|=1u<<v;
    // predicted non-ends
    unsigned nonend=0;
    for(int z=0;z<n;z++) if(__builtin_popcount(adj[z])==n-1){ unsigned R=full&~(1u<<z); int a=__builtin_ctz(R); unsigned C1=1u<<a,fr=C1; while(fr){int x=__builtin_ctz(fr);fr&=fr-1; unsigned nw=adj[x]&R&~C1; C1|=nw; fr|=nw;} unsigned C2=R&~C1;
      if(C2 && __builtin_popcount(C1)==h && __builtin_popcount(C2)==h && is_clique(C1) && is_clique(C2) && !(adj[a]&C2)) { int ok=1; for(unsigned e=C1;e;e&=e-1){int x=__builtin_ctz(e); if(adj[x]&C2) ok=0;} if(ok) nonend|=1u<<z; } }
    for(unsigned I=0;I<=full;I++){ if(__builtin_popcount(I)!=h+1)continue; int ind=1; for(unsigned e=I;e;e&=e-1){int z=__builtin_ctz(e); if(adj[z]&I){ind=0;break;}} if(ind) nonend|=full&~I; }
    if((full&~ends)!=nonend){ emis++; printf("ENDPOINT_MISMATCH %s ends=%x pred_nonend=%x\n",line,ends,nonend); }
    unsigned D=0; for(int v=0;v<n;v++) if(__builtin_popcount(adj[v])==h) D|=1u<<v;
    int alpha_big=0; for(unsigned I=0;I<=full;I++){ if(__builtin_popcount(I)!=h+1)continue; int ind=1; for(unsigned e=I;e;e&=e-1){int z=__builtin_ctz(e); if(adj[z]&I){ind=0;break;}} if(ind){alpha_big=1;break;} }
    int k1v2k = 0; for(int z=0;z<n;z++) if((nonend>>z)&1) if(!alpha_big) k1v2k=1;
    { int ham=hamcyc(); int pred_nonham = alpha_big || k1v2k; if(ham==pred_nonham){ nwfail++; printf("NW_FAIL %s ham=%d alpha_big=%d k1v2k=%d\n",line,ham,alpha_big,k1v2k);} }
    if(!alpha_big) for(int p=0;p<n;p++){ if(adj[p]&D) continue; /* p clean */ if(ham[p]!=(full&~(1u<<p))){ cleanfail++; printf("CLEAN_NOT_UNIVERSAL %s p=%d\n",line,p);} }
    unsigned rest=full&~D; int fail=0; unsigned failS=0;
    for(unsigned sub=rest;;sub=(sub-1)&rest){ unsigned S=D|sub; if(__builtin_popcount(S)>=h+1){ unsigned Ss=S&ends; if(Ss){
          int s0=__builtin_ctz(Ss); unsigned seen=1u<<s0, fr=seen; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=ham[v]&Ss&~seen; seen|=nw; fr|=nw;}
          if(seen!=Ss){fail=1;failS=S;break;} } }
      if(sub==0)break; }
    if(fail){ gfail++; printf("GAMMAODD_FAIL %s S=%x\n",line,failS); }
    fflush(stdout); }
  printf("SUMMARY graphs=%ld closure_complete=%ld dp=%ld endpoint_mismatch=%ld gammaodd_fail=%ld clean_not_universal=%ld nw_fail=%ld\n",graphs,fast,slow,emis,gfail,cleanfail,nwfail); return 0; }
