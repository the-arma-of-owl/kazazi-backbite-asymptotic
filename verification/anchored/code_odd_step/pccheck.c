// pccheck.c — Lemma 2.3 check: F r-regular on N=2r+s vertices (s>=2): pc(F) <= s-1
// unless r=0 or (s=2 and F=2K_{r+1}).  stdin graph6 of F; args: s.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static uint16_t *E; // E[mask] = set of possible end vertices of a path covering exactly mask (any start)
static unsigned char *PC;
int main(int argc,char**argv){ int s=atoi(argv[1]); E=malloc(((size_t)1<<16)*2); PC=malloc((size_t)1<<16);
  char line[256]; long graphs=0,bad=0,exc=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    unsigned full=(1u<<n)-1; memset(E,0,((size_t)1<<n)*2);
    for(int v=0;v<n;v++) E[1u<<v]=1u<<v;
    for(unsigned m=1;m<=full;m++){ unsigned e=E[m]; while(e){int v=__builtin_ctz(e);e&=e-1; unsigned nb=adj[v]&~m; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; E[m|1u<<w]|=1u<<w;}}}
    // min path cover via DP over masks: PC[m] = min #paths covering m
    PC[0]=0; for(unsigned m=1;m<=full;m++){ int best=99; // choose the path containing lowest vertex
      int low=__builtin_ctz(m); unsigned rest=m&~(1u<<low);
      for(unsigned sub=rest;;sub=(sub-1)&rest){ unsigned P=sub|(1u<<low); if(E[P]){ int c=1+PC[m&~P]; if(c<best)best=c; } if(sub==0)break; }
      PC[m]=best; }
    int pc=PC[full]; int r=__builtin_popcount(adj[0]);
    int is2K=0; if(s==2){ /* two disjoint cliques of size r+1 */ unsigned C=1u|adj[0]; int ok=(__builtin_popcount(C)==r+1); for(unsigned e=C;e;e&=e-1){int v=__builtin_ctz(e); if((adj[v]|(1u<<v))!=C) ok=0;} is2K=ok; }
    int exception = (r==0) || (s==2 && is2K);
    if(exception){ exc++; if(pc!=s){bad++; printf("EXC_WRONG %s pc=%d\n",line,pc);} }
    else if(pc>s-1){ bad++; printf("BAD %s r=%d s=%d pc=%d\n",line,r,s,pc); } }
  printf("SUMMARY s=%d graphs=%ld exceptions=%ld bad=%ld\n",s,graphs,exc,bad); return 0; }
