// Structural filter for counterexamples to weighted (BL-star) built from OB traps and pair traps.
// OB trap at centre a: nonempty core C*(a) (greatest C in V\N[a] with N(k)\C independent for all k in C).
// Pair structure (k;p,q): N(k) = {p,q}, p~q, and every vertex j != k is adjacent to exactly one of p,q.
//   It can trap a centre a only if k notin N[a] (so w_k = 0 at the star); the star must also satisfy two
//   weight-dependent inequalities (checked later by LP).
// Output graphs (with pair structures listed) in which every centre is OB-trapped or has a candidate pair.
// Also require the pair property (every two vertices have a common neighbour).
#include <stdio.h>
#include <string.h>
static int h; static unsigned adj[32];
static int parse_g6(const char*s){ h=s[0]-63; if(h<1||h>16) return -1; for(int i=0;i<h;i++)adj[i]=0; int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<h;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return 0; }
static int indep(unsigned S){ for(int x=0;x<h;x++) if(S>>x&1) if(adj[x]&S) return 0; return 1; }
static unsigned core(int a){ unsigned all=(1u<<h)-1; unsigned C=all & ~adj[a] & ~(1u<<a); int ch=1;
  while(ch){ ch=0; for(int k=0;k<h;k++) if(C>>k&1){ unsigned X=adj[k]&~C; if(!indep(X)){ C&=~(1u<<k); ch=1; } } } return C; }
int main(void){ char line[256]; long n=0,hit=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line))continue; n++;
    int pair=1; for(int x=0;x<h&&pair;x++) for(int y=x+1;y<h;y++) if(!(adj[x]&adj[y])){pair=0;break;}
    if(!pair) continue;
    int pk[64],pp[64],pq[64],np=0;
    for(int k=0;k<h;k++){ if(__builtin_popcount(adj[k])!=2) continue; int p=__builtin_ctz(adj[k]); int q=31-__builtin_clz(adj[k]);
      if(!(adj[p]>>q&1)) continue; int ok=1; for(int j=0;j<h&&ok;j++){ if(j==k) continue; int c=((adj[j]>>p)&1)+((adj[j]>>q)&1); if(c!=1) ok=0; }
      if(ok){ pk[np]=k; pp[np]=p; pq[np]=q; np++; } }
    int allcov=1; int obt[32];
    for(int a=0;a<h&&allcov;a++){ obt[a]= core(a)!=0; if(obt[a]) continue; int c=0; for(int t=0;t<np;t++){ int k=pk[t]; if(k!=a && !((adj[a]>>k)&1)) c=1; } if(!c) allcov=0; }
    if(allcov){ hit++; printf("%s OB:",line); for(int a=0;a<h;a++) printf("%d",obt[a]); printf(" pairs:"); for(int t=0;t<np;t++) printf(" %d-%d-%d",pk[t],pp[t],pq[t]); printf("\n"); }
  }
  fprintf(stderr,"graphs=%ld covered=%ld\n",n,hit); return 0; }
