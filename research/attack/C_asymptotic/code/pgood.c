// pgood.c -- anchored (Posa) forcing tester, independent implementation (attack C).
// Input: graph6 lines on stdin.  Usage: pgood [mode] [b] [mask]
//   mode 0 (default): for each vertex b (or only b if given >=0): is b "Posa-good" in J?
//        i.e. from EVERY ordering of V(J) ending at b, J-adding front backbites reach ONE fixed J-path ending at b.
//        Equivalently: backward BFS from a fixed J-path P0 reaches all (n-1)! orderings.
//   mode 1: reach-test: from every ordering ending at b, can J-adding front moves reach an ordering whose
//        FRONT lies in mask (bitmask of vertices)?  (multi-source backward BFS)
//   mode 2: reach-test for "last edge good with predecessor in mask": sigma_{n-1} in mask.
//   mode 3: reach-test for "beta = 0" (some J-path), no connectivity requirement.
// Forward move on S=s_1..s_n (s_n=b): pick 3<=k<=n with s_1 s_k in J; result s_{k-1}..s_1 s_k..s_n.
// Backward: predecessors of S are rev(s_1..s_{k-1}) s_k..s_n for 3<=k<=n with s_{k-1}s_k in J.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n,m; static unsigned adj[32]; static uint64_t fact[20];
static int lab[32], inv_[32];
static inline uint32_t rankp(const int *p){ unsigned used=0; uint64_t r=0;
  for(int i=0;i<m;i++){int x=p[i]; int c=x-__builtin_popcount(used&((1u<<x)-1)); r+=(uint64_t)c*fact[m-1-i]; used|=1u<<x;} return (uint32_t)r;}
static inline void unrankp(uint32_t r,int *p){ unsigned used=0; for(int i=0;i<m;i++){uint64_t f=fact[m-1-i]; int c=(int)(r/f); r%=f;
  int x=0; for(;;x++){ if(used>>x&1)continue; if(c==0)break; c--; } p[i]=x; used|=1u<<x;}}
static int path[32]; static int found;
static void dfs(int d,unsigned used){ if(found)return; if(d==n){found=1;return;} unsigned c=adj[path[d-1]]&~used;
  while(c&&!found){int w=__builtin_ctz(c);c&=c-1;path[d]=w;dfs(d+1,used|1u<<w);} }
static int parse_g6(const char*line){ const unsigned char*p=(const unsigned char*)line; n=p[0]-63; p++; int k=0; memset(adj,0,sizeof adj);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63; if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++;} return n;}
int main(int argc,char**argv){
  int mode=argc>1?atoi(argv[1]):0; int bonly=argc>2?atoi(argv[2]):-1; unsigned mask=argc>3?(unsigned)strtoul(argv[3],0,0):0;
  fact[0]=1; for(int i=1;i<20;i++)fact[i]=fact[i-1]*i;
  char line[512];
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; parse_g6(line); m=n-1;
    if(n>13){printf("n too big\n");continue;}
    uint64_t N=fact[m]; uint8_t*vis=calloc(N/8+1,1); uint32_t*q=malloc(N*4); int good=0, tested=0;
    for(int b=0;b<n;b++){ if(bonly>=0&&b!=bonly)continue; tested++;
      int t=0; for(int v=0;v<n;v++) if(v!=b){lab[t]=v;inv_[v]=t;t++;}
      memset(vis,0,N/8+1); size_t h=0,tl=0; int x[32],y[32];
      if(mode==0){ found=0; path[0]=b; dfs(1,1u<<b); if(!found){printf("b=%d: no J-Ham path ending at b BAD\n",b); continue;}
        int s[32]; for(int i=0;i<m;i++) s[i]=inv_[path[n-1-i]]; uint32_t r0=rankp(s); vis[r0>>3]|=1<<(r0&7); q[tl++]=r0; }
      else { // multi-source
        for(uint64_t r=0;r<N;r++){ unrankp((uint32_t)r,x); int ok=0;
          if(mode==1) ok=(mask>>lab[x[0]])&1;
          else if(mode==2) ok=(mask>>lab[x[m-1]])&1;
          else if(mode==3){ ok=1; for(int i=0;i+1<m;i++) if(!((adj[lab[x[i]]]>>lab[x[i+1]])&1)){ok=0;break;} if(ok&&!((adj[lab[x[m-1]]]>>b)&1))ok=0; }
          if(ok){vis[r>>3]|=1<<(r&7); q[tl++]=(uint32_t)r;} }
        if(tl==0){printf("b=%d: no target states BAD\n",b); continue;} }
      while(h<tl){ uint32_t r=q[h++]; unrankp(r,x);
        for(int j=2;j<=m;j++){ int u=lab[x[j-1]]; int w=(j==m)?b:lab[x[j]]; if(!((adj[u]>>w)&1))continue;
          for(int i=0;i<j;i++)y[i]=x[j-1-i]; for(int i=j;i<m;i++)y[i]=x[i];
          uint32_t rr=rankp(y); if(!(vis[rr>>3]>>(rr&7)&1)){vis[rr>>3]|=1<<(rr&7); q[tl++]=rr;} } }
      int ok=(tl==N); good+=ok;
      printf("b=%d reached=%zu/%llu %s",b,tl,(unsigned long long)N,ok?"GOOD":"BAD");
      if(!ok){ for(uint64_t r=0;r<N;r++) if(!(vis[r>>3]>>(r&7)&1)){unrankp((uint32_t)r,x); printf(" unreached:"); for(int i=0;i<m;i++)printf(" %d",lab[x[i]]); printf(" %d",b); break;} }
      printf("\n"); fflush(stdout);
    }
    printf("SUMMARY %s mode=%d good=%d/%d\n",line,mode,good,tested); fflush(stdout); free(vis); free(q);
  }
  return 0; }
