// gamma.c — Lemma Gamma check (odd step n = m+1 from m).
// stdin: graph6 graphs G' on m vertices with delta >= m/2.
// Gamma(G'): pairs {p,f} joined by a Hamiltonian p-f path in G'.
// Checks: for every S with S ⊇ D (= vertices of degree exactly ceil(m/2)... i.e. degree < (m+2)/2,
// which a new vertex c must be adjacent to so that G'+c has delta >= (m+2)/2) and |S| >= m/2+1,
// the graph Gamma[S] is connected.  (Then, given FE(m), R_c(G'+c) is connected; see RESULTS.md.)
// Fast path: if the (m+1)-closure of G' (Bondy-Chvatal) is complete, G' is Hamiltonian-connected.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static int closure_complete(void){ unsigned c[16]; memcpy(c,adj,sizeof c); int ch=1;
  while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!((c[u]>>v)&1) && __builtin_popcount(c[u])+__builtin_popcount(c[v])>=n+1){c[u]|=1u<<v;c[v]|=1u<<u;ch=1;}}
  for(int u=0;u<n;u++) if(__builtin_popcount(c[u])!=n-1) return 0; return 1;}
// DP: R[mask] = bitset of endpoints v such that a path starting at p covers exactly mask and ends at v
static unsigned R[1<<16];
static unsigned hamends(int p){ int full=(1<<n)-1; memset(R,0,sizeof(unsigned)*(1u<<n)); R[1u<<p]=1u<<p;
  for(int mask=0;mask<=full;mask++){ unsigned e=R[mask]; if(!e)continue; while(e){int v=__builtin_ctz(e);e&=e-1; unsigned nb=adj[v]&~mask; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; R[mask|1u<<w]|=1u<<w;}}}
  return R[full]; }
int main(void){ char line[256]; long graphs=0,fast=0,slow=0,bad=0,withbadpairs=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    if(closure_complete()){fast++;continue;} slow++;
    unsigned G[16]; for(int p=0;p<n;p++) G[p]=hamends(p)&~(1u<<p);
    int any=0; for(int p=0;p<n;p++) if(G[p]!=(((1u<<n)-1)&~(1u<<p))) any=1;
    if(!any) continue; withbadpairs++;
    int need=(n+2+1)/2; // new vertex c needs degree >= ceil((n+1)/2) in G'+c (order n+1)
    // We check the STRONGER statement: Gamma[S] connected for EVERY S with |S| >= m/2+1
    // (no requirement that S contain the degree-m/2 vertices).
    unsigned D=0;
    int smin=need; int fail=0; unsigned failS=0;
    // enumerate S ⊇ D, |S|>=smin ; check Gamma[S] connected
    unsigned rest=((1u<<n)-1)&~D;
    for(unsigned sub=rest;;sub=(sub-1)&rest){ unsigned S=D|sub; if(__builtin_popcount(S)>=smin){
        int s0=__builtin_ctz(S); unsigned seen=1u<<s0, fr=seen; while(fr){int v=__builtin_ctz(fr);fr&=fr-1; unsigned nw=G[v]&S&~seen; seen|=nw; fr|=nw;}
        if(seen!=S){fail=1;failS=S;break;} }
      if(sub==0)break; }
    if(fail){bad++; printf("GAMMA_FAIL %s S=%x\n",line,failS); fflush(stdout);} }
  printf("SUMMARY graphs=%ld closure_complete=%ld dp=%ld with_bad_pairs=%ld gamma_fail=%ld\n",graphs,fast,slow,withbadpairs,bad); return 0;}
