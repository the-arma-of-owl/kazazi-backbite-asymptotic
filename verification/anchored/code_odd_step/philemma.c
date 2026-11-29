// philemma.c — exhaustive check of the Phi-lemma (even order m=2h, delta>=h):
//   no Ham u-v path  <=>  (A) G'-{u,v} = 2K_{h-1} and every other vertex is adjacent to u and v
//                      or (B) G' has an independent set W, |W|=h, with u,v not in W.
// Also checks the corollary: biclique number of Phi <= h, and the "type" classification of Phi.
// stdin graph6.  Prints MISMATCH lines; SUMMARY at end.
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
static int is_clique(unsigned S){ for(unsigned e=S;e;e&=e-1){int v=__builtin_ctz(e); if((adj[v]&S)!=(S&~(1u<<v)))return 0;} return 1;}
static unsigned comp_of(int v,unsigned S){ unsigned seen=1u<<v,fr=seen; while(fr){int x=__builtin_ctz(fr);fr&=fr-1; unsigned nw=adj[x]&S&~seen; seen|=nw; fr|=nw;} return seen;}
static unsigned CN[1<<16];
int main(int argc,char**argv){ HP=malloc(((size_t)1<<16)*16*2); int fastpath=0; long closurecomplete=0; FILE*dump=0; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-f"))fastpath=1; else if(!strcmp(argv[i],"-d"))dump=fopen(argv[++i],"w"); }
  char line[256]; long graphs=0,mism=0,withphi=0,typeA=0,typeB=0,typeKhh=0,mixed=0; int maxbeta=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int h=n/2; unsigned full=(1u<<n)-1;
    if(fastpath){ unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1; while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
      int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp){ closurecomplete++; continue; } if(dump) fprintf(dump,"%s\n",line); }
    hampairs();
    unsigned phi[16]; for(int v=0;v<n;v++) phi[v]=full&~ham[v]&~(1u<<v);
    // predicted
    unsigned pred[16]; memset(pred,0,sizeof pred); int nA=0,nI=0;
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++){ unsigned W=full&~(1u<<u)&~(1u<<v); int ok=1;
      for(unsigned e=W;e;e&=e-1){int z=__builtin_ctz(e); if(!((adj[z]>>u)&1)||!((adj[z]>>v)&1)){ok=0;break;}}
      if(ok){ int z0=__builtin_ctz(W); unsigned C1=comp_of(z0,W); unsigned C2=W&~C1; if(C2 && __builtin_popcount(C1)==h-1 && __builtin_popcount(C2)==h-1 && is_clique(C1)&&is_clique(C2) && comp_of(__builtin_ctz(C2),W)==C2){ pred[u]|=1u<<v; pred[v]|=1u<<u; nA++; } } }
    // independent h-sets
    for(unsigned I=0;I<=full;I++){ if(__builtin_popcount(I)!=h)continue; int ind=1; for(unsigned e=I;e;e&=e-1){int z=__builtin_ctz(e); if(adj[z]&I){ind=0;break;}} if(!ind)continue; nI++;
      unsigned R=full&~I; for(unsigned e=R;e;e&=e-1){int u=__builtin_ctz(e); pred[u]|=R&~(1u<<u);} }
    int bad=0; for(int v=0;v<n;v++) if(pred[v]!=phi[v]) bad=1;
    if(bad){ mism++; printf("MISMATCH %s\n",line); fflush(stdout); }
    int any=0; for(int v=0;v<n;v++) if(phi[v]) any=1;
    if(any){ withphi++; if(nA&&nI) mixed++; else if(nA) typeA++; else if(nI>=2) typeKhh++; else if(nI==1) typeB++; }
    if(any){ int beta=0; CN[0]=full; for(unsigned A=1;A<=full;A++){ int a=__builtin_ctz(A); CN[A]=CN[A&(A-1)]&phi[a]; if(!CN[A])continue; int k=__builtin_popcount(A)+__builtin_popcount(CN[A]); if(k>beta)beta=k;} if(beta>maxbeta)maxbeta=beta; if(beta>h){printf("BETA_FAIL %s %d\n",line,beta);} }
  }
  printf("SUMMARY closure_complete=%ld graphs=%ld mismatches=%ld with_phi=%ld typeA_only=%ld typeB_unique_W=%ld Khh=%ld mixed=%ld maxbeta=%d\n",closurecomplete,graphs,mism,withphi,typeA,typeB,typeKhh,mixed,maxbeta); return 0; }
