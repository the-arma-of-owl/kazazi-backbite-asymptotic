// cbadrot.c -- bad orderings of the cycle C_n, using the rotation symmetry of C_n.
// The set of good orderings (from which C-adding backbites reach a Hamiltonian path of C_n) is invariant
// under relabelling v -> v+r (mod n).  We store only orderings with q[0]=0 (one per rotation class):
// rank = rank of (q[1..n-1]) as a permutation of {1..n-1}; (n-1)! states.
// Reverse BFS exactly as in cbad.c, normalising each predecessor by rotation.
// Output (optional): all bad orderings with q[0]=0 (directed; reversal NOT identified here).
// Usage: cbadrot n [outfile]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
static int n; static uint64_t fact[17];
static inline int isC(int a,int b){ int d=a-b; if(d<0) d=-d; return d==1 || d==n-1; }
static inline uint64_t rank_norm(const int *p){ // p[0]=0 assumed; rank p[1..n-1] among perms of {1..n-1}
    uint32_t unused=((1u<<n)-1)&~1u; uint64_t r=0;
    for(int i=1;i<n;i++){ int c=__builtin_popcount(unused&((1u<<p[i])-1)&~1u); r=r*(n-i)+c; unused&=~(1u<<p[i]); }
    return r;
}
static inline void unrank_norm(uint64_t r,int *p){
    int dg[16]; for(int i=n-1;i>=1;i--){ dg[i]=r%(n-i); r/=(n-i); }
    uint32_t unused=((1u<<n)-1)&~1u; p[0]=0;
    for(int i=1;i<n;i++){ uint32_t u=unused; for(int t=0;t<dg[i];t++) u&=u-1; int v=__builtin_ctz(u); p[i]=v; unused&=~(1u<<v); }
}
static inline uint64_t rank_any(const int *P){ int q[16]; int s=P[0]; for(int i=0;i<n;i++){ q[i]=P[i]-s; if(q[i]<0) q[i]+=n; } return rank_norm(q); }
static uint64_t *vis,*cur,*nxt;
static inline int tb(uint64_t *b,uint64_t i){return (b[i>>6]>>(i&63))&1;}
static inline int sba(uint64_t *b,uint64_t i){uint64_t m=1ULL<<(i&63); uint64_t o=__atomic_fetch_or(&b[i>>6],m,__ATOMIC_RELAXED); return !(o&m);}
int main(int argc,char**argv){
    n=atoi(argv[1]); fact[0]=1; for(int i=1;i<=16;i++) fact[i]=fact[i-1]*i;
    uint64_t N=fact[n-1], W=(N+63)/64;
    vis=calloc(W,8); cur=calloc(W,8); nxt=calloc(W,8);
    if(!vis||!cur||!nxt){fprintf(stderr,"oom\n"); return 1;}
    // targets: Hamiltonian paths of C_n starting at 0: 0,1,2,...,n-1 and 0,n-1,...,1 ; plus paths with 0 in
    // other positions are rotations of these, but we store only q[0]=0, so targets with q[0]=0 are exactly:
    // the directed Ham paths of C_n that start at 0: two of them.
    int p[16]; uint64_t ntarget=0;
    for(int i=0;i<n;i++) p[i]=i; { uint64_t r=rank_norm(p); sba(vis,r); sba(cur,r); ntarget++; }
    p[0]=0; for(int i=1;i<n;i++) p[i]=n-i; { uint64_t r=rank_norm(p); sba(vis,r); sba(cur,r); ntarget++; }
    uint64_t total=ntarget; int level=0;
    for(;;){
        uint64_t added=0;
        #pragma omp parallel for schedule(dynamic,4096) reduction(+:added)
        for(uint64_t w=0;w<W;w++){
            uint64_t word=cur[w];
            while(word){
                int bt=__builtin_ctzll(word); word&=word-1;
                uint64_t idx=w*64+bt; int q[16],P[16]; unrank_norm(idx,q);
                for(int j=1;j<=n-2;j++){ if(!isC(q[j],q[j+1])) continue;
                    for(int t=0;t<=j;t++) P[t]=q[j-t]; for(int t=j+1;t<n;t++) P[t]=q[t];
                    uint64_t r=rank_any(P); if(!tb(vis,r) && sba(vis,r)){ sba(nxt,r); added++; } }
                for(int j=0;j<=n-3;j++){ if(!isC(q[j],q[j+1])) continue;
                    for(int t=0;t<=j;t++) P[t]=q[t]; for(int t=j+1;t<n;t++) P[t]=q[n-1-(t-j-1)];
                    uint64_t r=rank_any(P); if(!tb(vis,r) && sba(vis,r)){ sba(nxt,r); added++; } }
            }
        }
        level++; total+=added; fprintf(stderr,"level %d added %llu total %llu\n",level,(unsigned long long)added,(unsigned long long)total);
        if(!added) break;
        uint64_t*t=cur; cur=nxt; nxt=t; memset(nxt,0,W*8);
    }
    uint64_t bad=N-total;
    printf("n=%d states(q0=0)=%llu reached=%llu bad(q0=0, directed)=%llu  => bad directed orderings total=%llu, mod reversal=%llu levels=%d\n",
        n,(unsigned long long)N,(unsigned long long)total,(unsigned long long)bad,(unsigned long long)(bad*n),(unsigned long long)(bad*n/2),level);
    if(argc>2){ FILE*o=fopen(argv[2],"w"); int q[16];
        for(uint64_t i=0;i<N;i++) if(!tb(vis,i)){ unrank_norm(i,q); for(int t=0;t<n;t++) fprintf(o,"%d%c",q[t],t==n-1?'\n':' '); }
        fclose(o); }
    return 0;
}
