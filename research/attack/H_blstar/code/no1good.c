// For each graph (graph6 on stdin): is there a 1-good vertex a (every k notin N[a] has an edge inside N(k) cap N(a))?
// Print graphs with NO 1-good vertex that also have the pair property (every two vertices have a common neighbour),
// a necessary condition for game value > 1/2.
#include <stdio.h>
#include <string.h>
static int h; static unsigned adj[32];
static int parse_g6(const char*s){ h=s[0]-63; if(h<1||h>16) return -1; for(int i=0;i<h;i++)adj[i]=0; int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<h;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return 0; }
static int hasedge(unsigned S){ for(int x=0;x<h;x++) if(S>>x&1) if(adj[x]&S) return 1; return 0; }
int main(void){ char line[256]; long n=0,hit=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line))continue; n++;
    int pair=1; for(int x=0;x<h&&pair;x++) for(int y=x+1;y<h;y++) if(!(adj[x]&adj[y])){pair=0;break;}
    if(!pair) continue;
    int any=0;
    for(int a=0;a<h&&!any;a++){ int ok=1; for(int k=0;k<h&&ok;k++){ if(k==a||(adj[a]>>k&1))continue; if(!hasedge(adj[k]&adj[a])) ok=0; } if(ok) any=1; }
    if(!any){ hit++; printf("%s\n",line); }
  }
  fprintf(stderr,"graphs=%ld no1good_with_pairprop=%ld\n",n,hit); return 0; }
