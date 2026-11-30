// For each graph (graph6 on stdin, h <= 16): compute for every vertex a the OB-core C*(a): the greatest
// C subset of V \ N[a] such that every k in C has N(k)\C independent.  Print the graph if EVERY vertex has a
// nonempty core (all centres OB-trapped).  Optionally (argv[1]=1) print per-vertex cores for all graphs.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int h; static unsigned adj[32];
static int parse_g6(const char*s){ h=s[0]-63; if(h<1||h>16) return -1; for(int i=0;i<h;i++)adj[i]=0; int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<h;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return 0; }
static int indep(unsigned S){ for(int x=0;x<h;x++) if(S>>x&1) if(adj[x]&S) return 0; return 1; }
static unsigned core(int a){ unsigned all=(1u<<h)-1; unsigned C=all & ~adj[a] & ~(1u<<a); int ch=1;
  while(ch){ ch=0; for(int k=0;k<h;k++) if(C>>k&1){ unsigned X=adj[k]&~C; if(!indep(X)){ C&=~(1u<<k); ch=1; } } } return C; }
int main(int argc,char**argv){ int verbose=argc>1?atoi(argv[1]):0; char line[256]; long n=0,hit=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line))continue; n++;
    int allt=1; unsigned cs[32]; for(int a=0;a<h;a++){ cs[a]=core(a); if(!cs[a]) allt=0; }
    if(allt && argc>2){ for(int x=0;x<h&&allt;x++) for(int y=x+1;y<h;y++) if(!(adj[x]&adj[y])){allt=0;break;} }
    if(allt||verbose){ hit+=allt; printf("%s%s",line,allt?" ALLTRAPPED":""); if(verbose){ for(int a=0;a<h;a++) printf(" %x",cs[a]); } printf("\n"); }
  }
  fprintf(stderr,"graphs=%ld alltrapped=%ld\n",n,hit); return 0; }
