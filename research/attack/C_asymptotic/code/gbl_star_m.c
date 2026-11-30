// Region-level bootstrap (BL) exhaustive test.
// Input: graph6 lines (graphs F on r <= 12 vertices).  For every triangle T of F, BFS over integer weight
// vectors w (start 1_T * a), feeding a region i only when 2*(sum_{j in N(i)} w_j) > |w| (strict majority,
// no self-loops).  Success = a state where every region is addable ("typical").  Bound: |w| <= WMAX.
// Usage: gbl WMAX a [loops]   (loops=1: region i also sees its own weight, i.e. clique regions)
// Output per graph: g6, #triangles, #triangles that succeed, max total weight needed.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
static int n; static unsigned adj[16];
static void parse_g6(const char*s){ n=s[0]-63; for(int i=0;i<n;i++)adj[i]=0; int k=0,bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; } }
// state packing: 6 bits per region (max 63), n<=10
#define HBITS 24
static uint64_t *H; static uint64_t HSZ;
static int hins(uint64_t key){ uint64_t h=(key*0x9E3779B97F4A7C15ULL)>>(64-HBITS); while(H[h]){ if(H[h]==key+1)return 0; h=(h+1)&(HSZ-1);} H[h]=key+1; return 1; }
static uint64_t *Q; static uint64_t QSZ;
int main(int argc,char**argv){
  int WMAX=argc>1?atoi(argv[1]):40; int MARG=argc>4?atoi(argv[4]):1; int A=argc>2?atoi(argv[2]):1; int loops=argc>3?atoi(argv[3]):0;
  HSZ=1ULL<<HBITS; H=calloc(HSZ,8); QSZ=1ULL<<HBITS; Q=malloc(QSZ*8);
  char line[256]; long ng=0, nfailg=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; parse_g6(line); ng++;
    if(n>10){fprintf(stderr,"n>10\n");return 1;}
    int ntri=0, nok=0, worst=0;
    for(int a=0;a<n;a++){ int b=0,c=0; (void)b;(void)c;
      ntri++;
      memset(H,0,HSZ*8); uint64_t qh=0,qt=0;
      uint64_t s0=0; int dg=__builtin_popcount(adj[a]); s0|=(uint64_t)(A*dg)<<(6*a); for(int j=0;j<n;j++) if(adj[a]>>j&1) s0|=(uint64_t)A<<(6*j);
      hins(s0); Q[qt++]=s0; int found=0, foundW=0;
      while(qh<qt && !found){ uint64_t s=Q[qh++]; int w[16],tot=0; for(int i=0;i<n;i++){w[i]=(s>>(6*i))&63;tot+=w[i];}
        int addable[16],all=1;
        for(int i=0;i<n;i++){ int m=0; for(int j=0;j<n;j++) if(adj[i]>>j&1) m+=w[j]; if(loops) m+=w[i]; addable[i]=(2*m>=tot+MARG); if(!addable[i])all=0; }
        if(all){found=1;foundW=tot;break;}
        if(tot>=WMAX)continue;
        for(int i=0;i<n;i++) if(addable[i] && w[i]<63){ uint64_t t=s+((uint64_t)1<<(6*i)); if(hins(t)){ if(qt>=QSZ){fprintf(stderr,"queue full\n");return 2;} Q[qt++]=t; } }
      }
      if(found){nok++; if(foundW>worst)worst=foundW; if(getenv("FIRSTOK")) break;}
    }
    if(nok<ntri) nfailg++;
    printf("%s tri=%d ok=%d maxW=%d%s\n", line, ntri, nok, worst, nok<ntri?" FAILSOME":"");
    fflush(stdout);
  }
  fprintf(stderr,"graphs=%ld with_failing_triangle=%ld\n",ng,nfailg);
  return 0;
}
