// rbpath.c: BFS in R_b(G) from F_sx with parent pointers; stop at the first path that is F_y or B_y with y in TARGET set.
// Input as rbcomp. Usage: rbpath sx cap y1,y2,...   prints the walk (each path) from F_sx to the target.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 32
static int n, N, b; static uint32_t adj[MAXN];
typedef struct { uint8_t v[MAXN]; } path_t;
static path_t *st; static uint32_t *ht, *par; static uint64_t hmask, nst, cap;
static uint64_t hsh(const uint8_t *p){ uint64_t h=1469598103934665603ULL; for(int i=0;i<n;i++){h^=p[i]; h*=1099511628211ULL;} return h; }
static int64_t li(const uint8_t *p, int *isnew, uint32_t parent){
    uint64_t h=hsh(p)&hmask;
    while(ht[h]){ uint32_t id=ht[h]-1; if(!memcmp(st[id].v,p,n)){*isnew=0;return id;} h=(h+1)&hmask; }
    if(nst>=cap){*isnew=-1;return -1;}
    memcpy(st[nst].v,p,n); par[nst]=parent; ht[h]=(uint32_t)(nst+1); *isnew=1; return nst++;
}
static int istarget(const uint8_t *p, int *tg){
    // F_y: p = (y+1, y+2, ..., y, b);  B_y: p = (y-1, y-2, ..., y, b)
    int y=p[N-1]; if(!tg[y]) return 0;
    int f=1, bb=1; for(int i=0;i<N;i++){ if(p[i]!=(y+1+i)%N) f=0; if(p[i]!=(y-1-i+2*N)%N) bb=0; }
    return f?1:(bb?2:0);
}
int main(int argc,char**argv){
    int sx=atoi(argv[1]); cap=strtoull(argv[2],0,10); int tg[MAXN]={0};
    char *s=argv[3]; while(*s){ tg[atoi(s)]=1; while(*s && *s!=',') s++; if(*s==',') s++; }
    if(scanf("%d",&n)!=1) return 1; b=n-1; N=n-1; char row[64];
    for(int i=0;i<n;i++){ if(scanf("%63s",row)!=1) return 1; adj[i]=0; for(int j=0;j<n;j++) if(row[j]=='1') adj[i]|=1u<<j; }
    uint64_t hs=1; while(hs<2*cap) hs<<=1; hmask=hs-1;
    st=malloc(sizeof(path_t)*cap); par=malloc(4*cap); ht=calloc(hs,4);
    uint8_t p[MAXN], q[MAXN]; for(int i=0;i<N;i++) p[i]=(sx+1+i)%N; p[N]=b;
    int isn; li(p,&isn,0xffffffffu);
    uint64_t head=0; int64_t hit=-1;
    while(head<nst && hit<0){
        memcpy(p,st[head].v,n); uint32_t me=head; head++;
        int w1=p[0];
        for(int k=2;k<n;k++){ if(!((adj[w1]>>p[k])&1)) continue;
            for(int i=0;i<k;i++) q[i]=p[k-1-i]; for(int i=k;i<n;i++) q[i]=p[i];
            int64_t id=li(q,&isn,me); if(isn<0){ fprintf(stderr,"cap\n"); return 2; }
            if(isn==1 && istarget(q,tg)){ hit=id; break; } }
    }
    if(hit<0){ printf("no target reached; component size %llu\n",(unsigned long long)nst); return 0; }
    // reconstruct
    uint32_t chain[4096]; int L=0; uint32_t c=hit; while(c!=0xffffffffu){ chain[L++]=c; c=par[c]; }
    printf("walk length %d (states explored %llu)\n", L-1, (unsigned long long)nst);
    for(int i=L-1;i>=0;i--){ for(int j=0;j<n;j++) printf("%d%c", st[chain[i]].v[j], j==n-1?'\n':' '); }
    return 0;
}
