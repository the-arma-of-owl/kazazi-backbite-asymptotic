// phi.c — failure graph Phi of Hamiltonian-path pairs.
// stdin: graph6 (n<=16).  For each graph: Ham(s,v) for all pairs via one DP over (mask,end) -> set of starts.
// Phi = {u!=v : no Ham u-v path}.  Reports the biclique number beta(Phi) = max |A|+|B| over disjoint nonempty
// A,B with A x B ⊆ Phi  (Gamma[S] is disconnected for some S with |S|=k  iff  beta >= k).
// Options: -p print Phi edges for graphs with Phi nonempty;  -h H : flag graphs with beta > H (default floor(n/2)).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n; static unsigned adj[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static uint16_t *HP; // HP[mask*16+v] = set of starts s with an s..v path covering exactly mask
static unsigned ham[16]; // ham[v] = set of u with Ham u-v path
static void hampairs(void){ unsigned full=(1u<<n)-1; size_t sz=((size_t)1<<n)*16; memset(HP,0,sz*2);
  for(int s=0;s<n;s++) HP[((size_t)1<<s)*16+s]=1u<<s;
  for(unsigned mask=1;mask<=full;mask++){ for(unsigned e=mask;e;e&=e-1){int v=__builtin_ctz(e); uint16_t st=HP[(size_t)mask*16+v]; if(!st)continue;
      unsigned nb=adj[v]&~mask; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; HP[(size_t)(mask|1u<<w)*16+w]|=st;}}}
  for(int v=0;v<n;v++) ham[v]=HP[(size_t)full*16+v]&~(1u<<v); }
static unsigned CN[1<<16];
int main(int argc,char**argv){ int pr=0,H=-1; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-p"))pr=1; else if(!strcmp(argv[i],"-h"))H=atoi(argv[++i]); }
  HP=malloc(((size_t)1<<16)*16*2);
  char line[256]; long graphs=0,withphi=0,bad=0; int maxbeta=0; long hist[17]={0};
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    hampairs(); unsigned full=(1u<<n)-1; unsigned phi[16]; int any=0;
    for(int v=0;v<n;v++){ phi[v]=full&~ham[v]&~(1u<<v); if(phi[v])any=1; }
    if(!any){hist[0]++;continue;} withphi++;
    int beta=0; unsigned bestA=0,bestB=0; CN[0]=full;
    for(unsigned A=1;A<=full;A++){ int a=__builtin_ctz(A); CN[A]=CN[A&(A-1)]&phi[a]; unsigned B=CN[A]; if(!B)continue; int k=__builtin_popcount(A)+__builtin_popcount(B); if(k>beta){beta=k;bestA=A;bestB=B;} }
    hist[beta]++; if(beta>maxbeta)maxbeta=beta;
    int hh=(H>=0)?H:n/2; if(beta>hh){bad++; printf("BETA_FAIL %s beta=%d A=%x B=%x\n",line,beta,bestA,bestB);}
    if(pr){ printf("PHI %s beta=%d A=%x B=%x deg:",line,beta,bestA,bestB); for(int v=0;v<n;v++)printf(" %d",__builtin_popcount(adj[v])); printf(" |"); for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if((phi[u]>>v)&1) printf(" %d-%d",u,v); printf("\n"); }
  }
  printf("SUMMARY graphs=%ld with_phi=%ld maxbeta=%d beta_gt_h=%ld hist:",graphs,withphi,maxbeta,bad); for(int k=0;k<=16;k++) if(hist[k]) printf(" %d:%ld",k,hist[k]); printf("\n"); return 0; }
