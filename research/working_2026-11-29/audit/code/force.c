// Independent forcing checker (audit). Exact, deterministic.
// Usage: force n edgefile [dumpfile]
// edgefile: lines "a b" (0-based vertices). Computes the set of orderings
// (permutations of [n]) from which a Hamiltonian path of J is reachable by
// backbites that each ADD an edge of J. Reverse BFS over all n! permutations.
// Prints the number of permutations that cannot reach (and that /2, mod reversal).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static int n;
static uint32_t adj[16];
static uint64_t fact[17];

static inline uint64_t rank_perm(const int *p){
    uint32_t unused=(1u<<n)-1; uint64_t r=0;
    for(int i=0;i<n;i++){
        int c=__builtin_popcount(unused & ((1u<<p[i])-1));
        r = r*(n-i)+c; unused &= ~(1u<<p[i]);
    }
    return r;
}
static inline void unrank_perm(uint64_t r,int *p){
    int digits[16];
    for(int i=n-1;i>=0;i--){ digits[i]=r%(n-i); r/=(n-i);}
    uint32_t unused=(1u<<n)-1;
    for(int i=0;i<n;i++){
        int c=digits[i]; uint32_t u=unused;
        for(int t=0;t<c;t++) u&=u-1;
        int v=__builtin_ctz(u); p[i]=v; unused&=~(1u<<v);
    }
}
static uint64_t *vis,*cur,*nxt;
static inline int testbit(uint64_t *b,uint64_t i){return (b[i>>6]>>(i&63))&1;}
static inline int setbit_atomic(uint64_t *b,uint64_t i){
    uint64_t m=1ULL<<(i&63);
    uint64_t old=__atomic_fetch_or(&b[i>>6],m,__ATOMIC_RELAXED);
    return !(old&m);
}
static uint64_t ntarget=0;
static void dfs(int *p,int len,uint32_t used){
    if(len==n){ uint64_t r=rank_perm(p); setbit_atomic(vis,r); setbit_atomic(cur,r); ntarget++; return;}
    uint32_t c = (len==0)? ((1u<<n)-1) : (adj[p[len-1]] & ~used);
    while(c){int v=__builtin_ctz(c); c&=c-1; p[len]=v; dfs(p,len+1,used|(1u<<v));}
}
int main(int argc,char**argv){
    if(argc<3){fprintf(stderr,"usage\n");return 1;}
    n=atoi(argv[1]);
    FILE*f=fopen(argv[2],"r"); int a,b,ne=0;
    while(fscanf(f,"%d %d",&a,&b)==2){adj[a]|=1u<<b; adj[b]|=1u<<a; ne++;}
    fclose(f);
    fact[0]=1; for(int i=1;i<=16;i++) fact[i]=fact[i-1]*i;
    uint64_t N=fact[n], W=(N+63)/64;
    vis=calloc(W,8); cur=calloc(W,8); nxt=calloc(W,8);
    int p[16]; dfs(p,0,0);
    printf("n=%d edges=%d targets(directed Ham paths of J)=%llu\n",n,ne,(unsigned long long)ntarget);
    uint64_t total=ntarget; int level=0;
    while(1){
        uint64_t added=0;
        #pragma omp parallel for schedule(dynamic,4096) reduction(+:added)
        for(uint64_t w=0;w<W;w++){
            uint64_t word=cur[w];
            while(word){
                int bt=__builtin_ctzll(word); word&=word-1;
                uint64_t idx=w*64+bt; int q[16],P[16];
                unrank_perm(idx,q);
                // front predecessors: j (0-based index of the J-edge q[j]q[j+1]) with j>=1, j+1<=n-1
                for(int j=1;j<=n-2;j++){
                    if(!((adj[q[j]]>>q[j+1])&1)) continue;
                    for(int t=0;t<=j;t++) P[t]=q[j-t];
                    for(int t=j+1;t<n;t++) P[t]=q[t];
                    uint64_t r=rank_perm(P);
                    if(!testbit(vis,r) && setbit_atomic(vis,r)){ setbit_atomic(nxt,r); added++; }
                }
                // back predecessors: edge q[j]q[j+1] with j+1<=n-2
                for(int j=0;j<=n-3;j++){
                    if(!((adj[q[j]]>>q[j+1])&1)) continue;
                    for(int t=0;t<=j;t++) P[t]=q[t];
                    for(int t=j+1;t<n;t++) P[t]=q[n-1-(t-j-1)];
                    uint64_t r=rank_perm(P);
                    if(!testbit(vis,r) && setbit_atomic(vis,r)){ setbit_atomic(nxt,r); added++; }
                }
            }
        }
        level++; total+=added;
        if(!added) break;
        uint64_t*t=cur; cur=nxt; nxt=t; memset(nxt,0,W*8);
        fprintf(stderr,"level %d added %llu total %llu\n",level,(unsigned long long)added,(unsigned long long)total);
    }
    uint64_t bad=N-total;
    printf("n!=%llu reached=%llu unreachable=%llu (mod reversal %llu) levels=%d\n",
        (unsigned long long)N,(unsigned long long)total,(unsigned long long)bad,(unsigned long long)(bad/2),level);
    printf(bad==0?"FORCING(ii) HOLDS\n":"FORCING(ii) FAILS\n");
    if(argc>3 && bad){
        FILE*o=fopen(argv[3],"w"); int q[16];
        for(uint64_t i=0;i<N;i++) if(!testbit(vis,i)){
            unrank_perm(i,q); // print canonical orientation only
            if(q[0]<q[n-1]){ for(int t=0;t<n;t++) fprintf(o,"%d%c",q[t],t==n-1?'\n':' ');}
        }
        fclose(o);
    }
    return 0;
}
