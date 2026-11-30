// rbc.c -- R_c(G) connectivity (anchored at c, front backbites only).  Independent implementation (attack C).
// Input lines: "<graph6> <c>"  (c = anchor vertex).  Output: "<graph6> <c> paths=<P> comps=<K>".
// Enumerates all Hamiltonian paths ending at c (stored as rank of the permutation of the other n-1 vertices in a
// hash table), then BFS with front moves: w_1..w_n, k>=3, w_1 w_k in E  ->  w_{k-1}..w_1 w_k..w_n.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n; static unsigned adj[32];
static int parse_g6(const char*s){ const unsigned char*p=(const unsigned char*)s; n=p[0]-63; p++; int k=0; memset(adj,0,sizeof adj);
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63; if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++;} return n;}
// hash table of paths: key = packed 4-bit sequence of w_1..w_{n-1} (n<=16)
typedef unsigned long long u64;
static u64 *keys; static int *ids; static size_t cap, cnt; static u64 *plist;
static size_t hsh(u64 x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return (size_t)x; }
static long find(u64 key){ size_t h=hsh(key)&(cap-1); while(ids[h]>=0){ if(keys[h]==key) return ids[h]; h=(h+1)&(cap-1);} return -1; }
static void insert(u64 key){ size_t h=hsh(key)&(cap-1); while(ids[h]>=0){ if(keys[h]==key) return; h=(h+1)&(cap-1);} keys[h]=key; ids[h]=(int)cnt; plist[cnt++]=key; }
static int path[32], c;
static void dfs(int d, unsigned used){ // build path backwards from c: path[n-1]=c, fill positions n-2..0
  if(d<0){ u64 key=0; for(int i=0;i<n-1;i++) key|=(u64)path[i]<<(4*i); insert(key); return; }
  unsigned cand=adj[path[d+1]]&~used; while(cand){ int w=__builtin_ctz(cand); cand&=cand-1; path[d]=w; dfs(d-1,used|1u<<w);} }
static size_t maxpaths=20000000;
int main(int argc,char**argv){ char line[512];
  if(argc>1) maxpaths=strtoull(argv[1],0,10);
  cap=1; while(cap<2*maxpaths) cap<<=1;
  keys=malloc(cap*8); ids=malloc(cap*sizeof(int)); plist=malloc(maxpaths*8);
  int *comp=malloc(maxpaths*sizeof(int)); int *queue=malloc(maxpaths*sizeof(int));
  while(fgets(line,sizeof line,stdin)){ char g[256]; int cc; if(sscanf(line,"%255s %d",g,&cc)!=2) continue; parse_g6(g); c=cc;
    if(n>16){printf("%s %d n-too-big\n",g,c); continue;}
    memset(ids,-1,cap*sizeof(int)); cnt=0; path[n-1]=c; dfs(n-2,1u<<c);
    if(cnt>=maxpaths){printf("%s %d too-many\n",g,c); fflush(stdout); continue;}
    for(size_t i=0;i<cnt;i++) comp[i]=-1;
    int K=0; int w[32], y[32];
    for(size_t s=0;s<cnt;s++){ if(comp[s]>=0) continue; comp[s]=K; size_t h=0,t=0; queue[t++]=(int)s;
      while(h<t){ int id=queue[h++]; u64 key=plist[id]; for(int i=0;i<n-1;i++) w[i]=(key>>(4*i))&15; w[n-1]=c;
        for(int k=2;k<n;k++){ // 0-indexed target position k (>=2)
          if(!((adj[w[0]]>>w[k])&1)) continue;
          for(int i=0;i<k;i++) y[i]=w[k-1-i]; for(int i=k;i<n;i++) y[i]=w[i];
          u64 nk=0; for(int i=0;i<n-1;i++) nk|=(u64)y[i]<<(4*i);
          long j=find(nk); if(j<0){fprintf(stderr,"BUG: move result not a path\n"); exit(1);} if(comp[j]<0){comp[j]=K; queue[t++]=(int)j;} } }
      K++; }
    printf("%s %d paths=%zu comps=%d\n",g,c,cnt,K); fflush(stdout); }
  return 0; }
