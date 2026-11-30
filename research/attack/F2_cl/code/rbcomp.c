// rbcomp.c: BFS in R_b(G) (front backbites, end b fixed) from a start path; reports which cut paths
// F_x / B_x (x in S) of the reference cycle C = (0..N-1) lie in the explored component.
// Input (stdin): n, then adjacency matrix rows as 0/1 strings (n rows), b = n-1, cycle C = 0..n-2.
// Usage: rbcomp startx [cap]   (start = F_startx)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 32
static int n, N, b; static uint32_t adj[MAXN];
typedef struct { uint8_t v[MAXN]; } path_t;
static path_t *st; static uint32_t *ht; static uint64_t hmask, nst, cap;
static uint64_t hsh(const uint8_t *p){ uint64_t h=1469598103934665603ULL; for(int i=0;i<n;i++){h^=p[i]; h*=1099511628211ULL;} return h; }
static int64_t lookup_insert(const uint8_t *p, int *isnew){
    uint64_t h=hsh(p)&hmask;
    while(ht[h]){ uint32_t id=ht[h]-1; if(!memcmp(st[id].v,p,n)){*isnew=0;return id;} h=(h+1)&hmask; }
    if(nst>=cap){*isnew=-1;return -1;}
    memcpy(st[nst].v,p,n); ht[h]=(uint32_t)(nst+1); *isnew=1; return nst++;
}
int main(int argc,char**argv){
    int sx=atoi(argv[1]); cap = argc>2? strtoull(argv[2],0,10): 50000000ULL;
    if(scanf("%d",&n)!=1) return 1; b=n-1; N=n-1;
    char row[64];
    for(int i=0;i<n;i++){ if(scanf("%63s",row)!=1) return 1; adj[i]=0; for(int j=0;j<n;j++) if(row[j]=='1') adj[i]|=1u<<j; }
    uint64_t hs=1; while(hs<2*cap) hs<<=1; hmask=hs-1;
    st=malloc(sizeof(path_t)*cap); ht=calloc(hs,sizeof(uint32_t)); if(!st||!ht){fprintf(stderr,"oom\n");return 1;}
    // start F_sx = (sx+1, ..., sx, b)
    uint8_t p[MAXN], q[MAXN]; for(int i=0;i<N;i++) p[i]=(sx+1+i)%N; p[N]=b;
    int isn; lookup_insert(p,&isn);
    uint64_t head=0; int overflow=0;
    while(head<nst){
        memcpy(p,st[head].v,n); head++;
        int w1=p[0];
        for(int k=2;k<n;k++){ // target index k (0-based), position k+1 >= 3
            if(!((adj[w1]>>p[k])&1)) continue;
            // new path: p[k-1],...,p[0], p[k],...
            for(int i=0;i<k;i++) q[i]=p[k-1-i];
            for(int i=k;i<n;i++) q[i]=p[i];
            lookup_insert(q,&isn); if(isn<0){overflow=1;}
        }
        if(overflow) break;
    }
    printf("start F_%d: component size %llu%s\n", sx, (unsigned long long)nst, overflow?" (CAP REACHED, partial)":"");
    // which F_x, B_x present
    printf("S:"); for(int x=0;x<N;x++) if((adj[b]>>x)&1) printf(" %d",x); printf("\n");
    printf("F present:"); for(int x=0;x<N;x++) if((adj[b]>>x)&1){ for(int i=0;i<N;i++) p[i]=(x+1+i)%N; p[N]=b; uint64_t h=hsh(p)&hmask; int found=0; while(ht[h]){ if(!memcmp(st[ht[h]-1].v,p,n)){found=1;break;} h=(h+1)&hmask;} if(found) printf(" %d",x);} printf("\n");
    printf("B present:"); for(int x=0;x<N;x++) if((adj[b]>>x)&1){ for(int i=0;i<N;i++) p[i]=(x-1-i+2*N)%N; p[N]=b; uint64_t h=hsh(p)&hmask; int found=0; while(ht[h]){ if(!memcmp(st[ht[h]-1].v,p,n)){found=1;break;} h=(h+1)&hmask;} if(found) printf(" %d",x);} printf("\n");
    return 0;
}
