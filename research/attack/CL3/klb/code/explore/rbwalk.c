// rbwalk.c: BFS in R_b(G) (front backbites, b = last vertex fixed) from path P0 to path P1.
// stdin: n, adjacency rows (n strings of 0/1), then P0 (n ints), then P1 (n ints). b = P0[n-1] = P1[n-1].
// usage: rbwalk cap   -> prints distance and the walk (or "unreachable; component size").
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 32
static int n; static uint32_t adj[MAXN];
typedef struct { uint8_t v[MAXN]; } path_t;
static path_t *st; static uint32_t *ht, *par; static uint64_t hmask, nst, cap;
static uint64_t hsh(const uint8_t *p){ uint64_t h=1469598103934665603ULL; for(int i=0;i<n;i++){h^=p[i]; h*=1099511628211ULL;} return h; }
static int64_t li(const uint8_t *p, int *isnew, uint32_t parent){
  uint64_t h=hsh(p)&hmask;
  while(ht[h]){ uint32_t id=ht[h]-1; if(!memcmp(st[id].v,p,n)){*isnew=0;return id;} h=(h+1)&hmask; }
  if(nst>=cap){*isnew=-1;return -1;}
  memcpy(st[nst].v,p,n); par[nst]=parent; ht[h]=(uint32_t)(nst+1); *isnew=1; return nst++; }
int main(int argc,char**argv){
  cap=strtoull(argv[1],0,10);
  if(scanf("%d",&n)!=1) return 1; char row[64];
  for(int i=0;i<n;i++){ if(scanf("%63s",row)!=1) return 1; adj[i]=0; for(int j=0;j<n;j++) if(row[j]=='1') adj[i]|=1u<<j; }
  uint8_t p0[MAXN], p1[MAXN]; for(int i=0;i<n;i++){int x; if(scanf("%d",&x)!=1) return 1; p0[i]=x;} for(int i=0;i<n;i++){int x; if(scanf("%d",&x)!=1) return 1; p1[i]=x;}
  uint64_t hs=1; while(hs<2*cap) hs<<=1; hmask=hs-1;
  st=malloc(sizeof(path_t)*cap); par=malloc(4*cap); ht=calloc(hs,4);
  int isn; li(p0,&isn,0xffffffffu); uint64_t head=0; int64_t hit=-1;
  if(!memcmp(p0,p1,n)) hit=0;
  uint8_t p[MAXN], q[MAXN];
  while(head<nst && hit<0){
    memcpy(p,st[head].v,n); uint32_t me=head; head++;
    int w1=p[0];
    for(int k=2;k<n;k++){ if(!((adj[w1]>>p[k])&1)) continue;
      for(int i=0;i<k;i++) q[i]=p[k-1-i]; for(int i=k;i<n;i++) q[i]=p[i];
      int64_t id=li(q,&isn,me); if(isn<0){ printf("cap reached\n"); return 2; }
      if(isn==1 && !memcmp(q,p1,n)){ hit=id; break; } }
  }
  if(hit<0){ printf("unreachable; component size %llu\n",(unsigned long long)nst); return 0; }
  uint32_t chain[100000]; int L=0; uint32_t c=hit; while(c!=0xffffffffu){ chain[L++]=c; c=par[c]; }
  printf("dist %d explored %llu\n", L-1, (unsigned long long)nst);
  for(int i=L-1;i>=0;i--){ for(int j=0;j<n;j++) printf("%d%c", st[chain[i]].v[j], j==n-1?'\n':' '); }
  return 0; }
