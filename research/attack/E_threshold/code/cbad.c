// cbad.c -- bad orderings of a skeleton J (default: the cycle C_n on 0..n-1).
// An ordering (permutation of [n], read as a Hamiltonian path of K_n) is GOOD if some sequence of
// backbites, each ADDING an edge of J, reaches a Hamiltonian path of J; otherwise BAD.
// Reverse BFS over all n! permutations from the directed Hamiltonian paths of J.
// Predecessor rule: q was produced from P by a J-adding front backbite iff for some 1<=j<=n-2,
// q[j]q[j+1] in E(J) and P = rev(q[0..j]) q[j+1..n-1]; symmetrically at the back end.
// Usage: cbad n [edgefile|-] [outfile]   (edgefile lines "a b"; '-' or omitted = cycle)
// Output: number of bad orderings; outfile gets the bad ones with q[0]<q[n-1] (one per reversal class).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
static int n; static uint32_t adj[16]; static uint64_t fact[17];
static inline uint64_t rank_perm(const int *p){
    uint32_t unused=(1u<<n)-1; uint64_t r=0;
    for(int i=0;i<n;i++){ int c=__builtin_popcount(unused&((1u<<p[i])-1)); r=r*(n-i)+c; unused&=~(1u<<p[i]); }
    return r;
}
static inline void unrank_perm(uint64_t r,int *p){
    int dg[16]; for(int i=n-1;i>=0;i--){ dg[i]=r%(n-i); r/=(n-i); }
    uint32_t unused=(1u<<n)-1;
    for(int i=0;i<n;i++){ uint32_t u=unused; for(int t=0;t<dg[i];t++) u&=u-1; int v=__builtin_ctz(u); p[i]=v; unused&=~(1u<<v); }
}
static uint64_t *vis,*cur,*nxt;
static inline int tb(uint64_t *b,uint64_t i){return (b[i>>6]>>(i&63))&1;}
static inline int sba(uint64_t *b,uint64_t i){uint64_t m=1ULL<<(i&63); uint64_t o=__atomic_fetch_or(&b[i>>6],m,__ATOMIC_RELAXED); return !(o&m);}
static uint64_t ntarget=0;
static void dfs(int *p,int len,uint32_t used){
    if(len==n){ uint64_t r=rank_perm(p); sba(vis,r); sba(cur,r); ntarget++; return; }
    uint32_t c=(len==0)?((1u<<n)-1):(adj[p[len-1]]&~used);
    while(c){int v=__builtin_ctz(c); c&=c-1; p[len]=v; dfs(p,len+1,used|(1u<<v));}
}
int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: cbad n [edgefile|-] [out]\n");return 1;}
    n=atoi(argv[1]);
    if(argc>2 && strcmp(argv[2],"-")){ FILE*f=fopen(argv[2],"r"); int a,b; while(fscanf(f,"%d %d",&a,&b)==2){adj[a]|=1u<<b; adj[b]|=1u<<a;} fclose(f); }
    else for(int i=0;i<n;i++){ int j=(i+1)%n; adj[i]|=1u<<j; adj[j]|=1u<<i; }
    fact[0]=1; for(int i=1;i<=16;i++) fact[i]=fact[i-1]*i;
    uint64_t N=fact[n], W=(N+63)/64;
    vis=calloc(W,8); cur=calloc(W,8); nxt=calloc(W,8);
    int p[16]; dfs(p,0,0);
    uint64_t total=ntarget; int level=0;
    for(;;){
        uint64_t added=0;
        #pragma omp parallel for schedule(dynamic,4096) reduction(+:added)
        for(uint64_t w=0;w<W;w++){
            uint64_t word=cur[w];
            while(word){
                int bt=__builtin_ctzll(word); word&=word-1;
                uint64_t idx=w*64+bt; int q[16],P[16]; unrank_perm(idx,q);
                for(int j=1;j<=n-2;j++){ if(!((adj[q[j]]>>q[j+1])&1)) continue;
                    for(int t=0;t<=j;t++) P[t]=q[j-t]; for(int t=j+1;t<n;t++) P[t]=q[t];
                    uint64_t r=rank_perm(P); if(!tb(vis,r) && sba(vis,r)){ sba(nxt,r); added++; } }
                for(int j=0;j<=n-3;j++){ if(!((adj[q[j]]>>q[j+1])&1)) continue;
                    for(int t=0;t<=j;t++) P[t]=q[t]; for(int t=j+1;t<n;t++) P[t]=q[n-1-(t-j-1)];
                    uint64_t r=rank_perm(P); if(!tb(vis,r) && sba(vis,r)){ sba(nxt,r); added++; } }
            }
        }
        level++; total+=added; if(!added) break;
        uint64_t*t=cur; cur=nxt; nxt=t; memset(nxt,0,W*8);
    }
    uint64_t bad=N-total;
    printf("n=%d targets=%llu n!=%llu reached=%llu bad=%llu (mod reversal %llu) levels=%d\n",n,(unsigned long long)ntarget,
        (unsigned long long)N,(unsigned long long)total,(unsigned long long)bad,(unsigned long long)(bad/2),level);
    if(argc>3){ FILE*o=fopen(argv[3],"w"); int q[16]; uint64_t cnt=0;
        for(uint64_t i=0;i<N;i++) if(!tb(vis,i)){ unrank_perm(i,q); if(q[0]<q[n-1]){ cnt++; for(int t=0;t<n;t++) fprintf(o,"%d%c",q[t],t==n-1?'\n':' '); } }
        fclose(o); fprintf(stderr,"wrote %llu\n",(unsigned long long)cnt); }
    return 0;
}
