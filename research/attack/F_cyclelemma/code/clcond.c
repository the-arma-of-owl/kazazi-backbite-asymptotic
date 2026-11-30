// clfail.c: for each graph (graph6 on stdin) and each b, compute R_b(G) components;
// if disconnected, enumerate Hamiltonian cycles C of G-b and test CL
// (all F_x, x in N(b), in one component). Prints failures.
// Usage: clfail [maxprint]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 16
typedef uint64_t u64;
static int n; static unsigned adj[MAXN];
static int parse_g6(const char *s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static u64 *paths; static size_t np, cap; static int tmp[MAXN]; static int B;
static inline u64 enc(const int *q){u64 c=0;for(int i=0;i<n;i++)c=(c<<4)|(u64)q[i];return c;}
static void push(void){int q[MAXN];for(int i=0;i<n;i++)q[i]=tmp[n-1-i];if(np==cap){cap=cap?cap*2:65536;paths=realloc(paths,cap*8);}paths[np++]=enc(q);}
static void dfs(int d, unsigned used){
    if(d==n){push();return;}
    unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|(1u<<w));}
}
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
static uint32_t *par; static uint32_t f(uint32_t x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
static void dec(u64 c,int*q){for(int i=n-1;i>=0;i--){q[i]=c&15;c>>=4;}}
static long maxprint=20, printed=0;
static int condmask=7; // bit0: d(b)>=need ; bit1: T-degrees >= need ; bit2: S-degrees >= need
static int needA, needT, needS;
static int condok(int b){
    int db=__builtin_popcount(adj[b]);
    if((condmask&1) && db<needA) return 0;
    for(int v=0;v<n;v++){ if(v==b)continue; int d=__builtin_popcount(adj[v]);
        if((adj[b]>>v)&1){ if((condmask&4) && d<needS) return 0; }
        else { if((condmask&2) && d<needT) return 0; } }
    return 1;
}

int main(int argc,char**argv){
    if(argc>1)maxprint=atol(argv[1]); if(argc>2)condmask=atoi(argv[2]);
    char line[256]; long graphs=0, febad=0, clbad=0, clbadpairs=0, fepairs=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]||line[0]=='>')continue; if(parse_g6(line)<0)continue; graphs++; needA=needT=needS=(n+1)/2; if(argc>3)needA=atoi(argv[3]); if(argc>4)needT=atoi(argv[4]); if(argc>5)needS=atoi(argv[5]);
        int gfe=0,gcl=0;
        for(B=0;B<n;B++){ if(!condok(B))continue;
            np=0; tmp[0]=B; dfs(1,1u<<B); if(np==0)continue;
            qsort(paths,np,8,cmpu);
            par=realloc(par,np*4); for(size_t i=0;i<np;i++)par[i]=i;
            int q[MAXN],t[MAXN];
            for(size_t id=0;id<np;id++){
                dec(paths[id],q);
                for(int k=2;k<n;k++){ if(!((adj[q[0]]>>q[k])&1))continue;
                    int m=0; for(int i=k-1;i>=0;i--)t[m++]=q[i]; for(int i=k;i<n;i++)t[m++]=q[i];
                    long j=findc(enc(t)); if(j<0){fprintf(stderr,"err\n");return 2;}
                    uint32_t a=f(id),b=f((uint32_t)j); if(a!=b)par[a]=b; }
            }
            long comps=0; for(size_t i=0;i<np;i++) if(f(i)==i)comps++;
            if(comps<=1)continue;
            gfe=1; fepairs++;
            // enumerate cycle cuts: paths with q[0] ~ q[n-2]; each cycle C of G-b with x=q[n-2] in S
            // CL fails for cycle C iff two F_x on C lie in different comps. A cycle-cut path P=(w1..w_{n-1},b), w1~w_{n-1}
            // is C - {w_{n-1}, w_1}, ending at w_{n-1}. For a fixed cycle, all its cuts at S-touching edges, both ends.
            // We group cycle-cut paths by canonical cycle (as bitmask of edges) and check components agree.
            // canonical: set of edges of cycle as sorted array of pairs encoded -> use u64 hash of edge set (n<=16: 120 edges -> use 2 u64)
            int ncyc=0, nbadcyc=0; int firstbad=1;
            typedef struct {u64 e0,e1; uint32_t comp; } CE;
            CE *ce=malloc(sizeof(CE)*np); size_t nce=0;
            for(size_t id=0;id<np;id++){
                dec(paths[id],q); int N=n-1;
                if(!((adj[q[0]]>>q[N-1])&1))continue;
                u64 e0=0,e1=0;
                for(int i=0;i<N;i++){int a=q[i],b=q[(i+1)%N]; if(a>b){int z=a;a=b;b=z;} int ix=a*16+b; if(ix<64)e0|=1ull<<ix; else e1|=1ull<<(ix-64);} 
                ce[nce].e0=e0;ce[nce].e1=e1;ce[nce].comp=f(id);nce++;
            }
            // sort by edge set
            int cmpce(const void*a,const void*b){const CE*x=a,*y=b; if(x->e0!=y->e0)return x->e0<y->e0?-1:1; if(x->e1!=y->e1)return x->e1<y->e1?-1:1; return x->comp<y->comp?-1:x->comp>y->comp;}
            qsort(ce,nce,sizeof(CE),cmpce);
            for(size_t i=0;i<nce;){
                size_t j=i; int bad=0; while(j<nce&&ce[j].e0==ce[i].e0&&ce[j].e1==ce[i].e1){ if(ce[j].comp!=ce[i].comp)bad=1; j++; }
                ncyc++; if(bad){nbadcyc++; if(printed<maxprint&&firstbad){ // print cycle
                        printf("CLFAIL %s b=%d comps=%ld ", line,B,comps);
                        // reconstruct the cycle from a path with this edge set
                        for(size_t id=0;id<np;id++){dec(paths[id],q); int N=n-1; if(!((adj[q[0]]>>q[N-1])&1))continue;
                            u64 e0=0,e1=0; for(int a2=0;a2<N;a2++){int a=q[a2],b=q[(a2+1)%N]; if(a>b){int z=a;a=b;b=z;} int ix=a*16+b; if(ix<64)e0|=1ull<<ix; else e1|=1ull<<(ix-64);} 
                            if(e0==ce[i].e0&&e1==ce[i].e1){printf("C=(");for(int a2=0;a2<N;a2++)printf("%d%s",q[a2],a2<N-1?",":")");break;}}
                        printf(" S={"); for(int v=0;v<n;v++) if((adj[B]>>v)&1)printf("%d,",v); printf("}\n"); printed++; firstbad=0; }}
                i=j;
            }
            free(ce);
            if(nbadcyc){gcl=1; clbadpairs++;}
            printf("FEFAIL %s b=%d comps=%ld cycles=%d clbadcycles=%d\n",line,B,comps,ncyc,nbadcyc);
        }
        if(gfe)febad++; if(gcl)clbad++;
    }
    printf("SUMMARY graphs=%ld fe_bad_graphs=%ld fe_bad_pairs=%ld cl_bad_graphs=%ld cl_bad_pairs=%ld\n",graphs,febad,fepairs,clbad,clbadpairs);
    return 0;
}
