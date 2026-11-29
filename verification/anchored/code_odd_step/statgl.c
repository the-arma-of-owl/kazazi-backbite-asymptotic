// statgl.c — static gluing lemma test for the two-level reduction.
// H odd order 2h+1, delta>=h.  For each p: H' = H-p (order 2h).  Test (G1): Gamma_{H'}[N_H(p) ∩ Ends(H')] connected.
// Also report whether H is Hamiltonian and whether p is clean.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int N0; static unsigned A0[16]; static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;N0=nn;memset(A0,0,sizeof A0);p++;int k=0;for(int j=1;j<N0;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){A0[i]|=1u<<j;A0[j]|=1u<<i;}k++;}return N0;}
static uint16_t *HP; static unsigned ham[16];
static void hampairs(void){ unsigned full=(1u<<n)-1; size_t sz=((size_t)1<<n)*16; memset(HP,0,sz*2);
  for(int s=0;s<n;s++) HP[((size_t)1<<s)*16+s]=1u<<s;
  for(unsigned mask=1;mask<=full;mask++){ for(unsigned e=mask;e;e&=e-1){int v=__builtin_ctz(e); uint16_t st=HP[(size_t)mask*16+v]; if(!st)continue;
      unsigned nb=adj[v]&~mask; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; HP[(size_t)(mask|1u<<w)*16+w]|=st;}}}
  for(int v=0;v<n;v++) ham[v]=HP[(size_t)full*16+v]&~(1u<<v); }
int main(void){ HP=malloc(((size_t)1<<16)*16*2); char line[256]; long pairs=0,fail_ham=0,fail_nonham=0,fail_ham_dirty=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue;
    int h=(N0-1)/2; n=N0; memcpy(adj,A0,sizeof adj); hampairs(); unsigned fullH=(1u<<N0)-1; int isham=0; for(int v=0;v<N0;v++) if(((A0[0]>>v)&1)&&((HP[(size_t)fullH*16+v])&1u)) isham=1;
    unsigned D=0; for(int v=0;v<N0;v++) if(__builtin_popcount(A0[v])==h) D|=1u<<v;
    for(int p=0;p<N0;p++){ pairs++; int clean=!(A0[p]&D);
      // build H-p compactly
      int idx[16],lab[16]; n=0; for(int v=0;v<N0;v++) if(v!=p){idx[v]=n;lab[n]=v;n++;}
      for(int i=0;i<n;i++){ adj[i]=0; unsigned nb=A0[lab[i]]&~(1u<<p); while(nb){int w=__builtin_ctz(nb);nb&=nb-1; adj[i]|=1u<<idx[w];} }
      { unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1; while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
        int comp=1; for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) comp=0; if(comp) continue; }
      hampairs(); unsigned S=0; for(int i=0;i<n;i++) if(((A0[p]>>lab[i])&1) && ham[i]) S|=1u<<i;
      if(!S) continue; int s0=__builtin_ctz(S); unsigned seen=1u<<s0,fr=seen; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=ham[v]&S&~seen; seen|=nw; fr|=nw;}
      if(seen!=S){ if(isham){fail_ham++; if(!clean) fail_ham_dirty++; printf("G1_FAIL %s p=%d ham=1 clean=%d\n",line,p,clean);} else fail_nonham++; } }
  }
  printf("SUMMARY pairs=%ld G1_fail_ham=%ld (dirty %ld) G1_fail_nonham=%ld\n",pairs,fail_ham,fail_ham_dirty,fail_nonham); return 0; }
