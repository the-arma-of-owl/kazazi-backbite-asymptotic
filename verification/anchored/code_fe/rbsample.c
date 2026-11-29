// rbsample.c — sampling / steering test of the fixed-endpoint property for larger n (n<=32).
// Usage: rbsample [-s samples] [-c cap] [-r seed] [-b vertex|-1] [-x exactH] [-B branch] < graph6 lines
// For each graph and each b (or the given b):
//   * draw `samples` random Hamiltonian paths ending at b (randomised Posa extension+rotation);
//   * T = first sample; for every other sample P try to CONNECT P to T inside R_b(G):
//       suffix-matching search.  P and T are brought (by BFS inside the sub-reconfiguration graph
//       that keeps their common suffix fixed) to states with a longer common suffix; the next
//       suffix vertex is chosen among those reachable on both sides (fewest remaining neighbours
//       first, limited backtracking).  When the free prefix has <= exactH vertices the sub-problem
//       is solved exactly (full BFS).  Every reported connection is an exact reachability fact.
//   * if CONNECT fails, BFS the whole component of P with cap `cap`; if it closes without
//       containing T, that is an exact certificate of disconnection (DISCONNECTED).
// Output per (graph,b): OK / UNRESOLVED / DISCONNECTED lines.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 32
typedef uint32_t u32; typedef uint64_t u64;
static int n; static u32 adj[MAXN];
#define E(a,b) ((adj[a]>>(b))&1u)
static u64 rng_s=88172645463325252ULL;
static u64 rnd(void){rng_s^=rng_s<<13;rng_s^=rng_s>>7;rng_s^=rng_s<<17;return rng_s;}
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}

// ---------- random Hamiltonian path ending at b, front at index 0 ----------
// stored as w[0..n-1], w[n-1]=b.
static int rand_hampath(int b,int *w){
  for(int attempt=0;attempt<200;attempt++){
    int q[MAXN]; int len=1; q[0]=b; u32 used=1u<<b; // q[len-1] is front, q[0]=b
    int stall=0;
    while(len<n && stall<50*n){
      int f=q[len-1]; u32 c=adj[f]&~used;
      if(c){ int cnt=__builtin_popcount(c); int r=rnd()%cnt; while(r--)c&=c-1; int x=__builtin_ctz(c); q[len++]=x; used|=1u<<x; stall=0; continue; }
      // rotate: front f adjacent to q[j], j<=len-3 ; new path: q[0..j], q[len-1], q[len-2], ..., q[j+1]
      int opts[MAXN],no=0; for(int j=0;j<=len-3;j++) if(E(f,q[j])) opts[no++]=j;
      if(!no) break;
      int j=opts[rnd()%no]; for(int a=j+1,z=len-1;a<z;a++,z--){int t=q[a];q[a]=q[z];q[z]=t;}
      stall++;
    }
    if(len==n){ for(int i=0;i<n;i++) w[i]=q[n-1-i]; return 1; }
  }
  return 0;
}

// ---------- hash set of prefixes (length h, bytes) ----------
static unsigned char *pool; static size_t pool_n, pool_cap; static int H; // current prefix length
static u32 *tab; static size_t tab_sz; // stores index+1
static u64 hashp(const unsigned char*p){u64 h=1469598103934665603ULL; for(int i=0;i<H;i++){h^=p[i];h*=1099511628211ULL;} h^=h>>29; return h;}
static void hs_reset(size_t cap){ if(pool_cap<cap*H){pool_cap=cap*H;pool=realloc(pool,pool_cap);} pool_n=0; size_t want=1; while(want<2*cap+16)want<<=1; if(tab_sz!=want){free(tab);tab=calloc(want,4);tab_sz=want;} else memset(tab,0,tab_sz*4);}
// returns index if inserted (new) else -1-idx_of_existing
static long hs_insert(const unsigned char*p){ u64 h=hashp(p)&(tab_sz-1); while(tab[h]){ u32 id=tab[h]-1; if(!memcmp(pool+(size_t)id*H,p,H)) return -1-(long)id; h=(h+1)&(tab_sz-1);} memcpy(pool+pool_n*H,p,H); tab[h]=(u32)pool_n+1; return (long)pool_n++; }
static long hs_find(const unsigned char*p){ u64 h=hashp(p)&(tab_sz-1); while(tab[h]){ u32 id=tab[h]-1; if(!memcmp(pool+(size_t)id*H,p,H)) return id; h=(h+1)&(tab_sz-1);} return -1; }

// BFS in sub-reconfiguration graph: prefix pre[0..h-1] (front pre[0]), anchor s = vertex after prefix.
// Records for each vertex x a witness prefix with pre[h-1]==x.  Returns number of states, *closed=1 if exhausted.
static size_t SOFT=5000; static unsigned char wit[MAXN][MAXN]; static int haswit[MAXN];
static size_t bfs_sub(const int *pre0,int h,int s,size_t cap,int *closed,const int *target){
  { size_t f=1; for(int i=2;i<=h&&f<cap;i++)f*=i; if(f<cap)cap=f; }
  H=h; hs_reset(cap+n+2); memset(haswit,0,sizeof haswit);
  unsigned char p[MAXN],q[MAXN]; for(int i=0;i<h;i++)p[i]=(unsigned char)pre0[i];
  hs_insert(p); size_t head=0; *closed=0; int found_target=0; int nwit=0; size_t last_new=0; int maxwit=0; for(int i=0;i<h;i++) if(E(s,pre0[i])) maxwit++;
  unsigned char tp[MAXN]; if(target) for(int i=0;i<h;i++)tp[i]=(unsigned char)target[i];
  while(head<pool_n){
    memcpy(p,pool+head*H,H); head++;
    int last=p[h-1]; if(!haswit[last]){haswit[last]=1; memcpy(wit[last],p,h); last_new=head; if(!target && ++nwit==maxwit) break;}
    if(!target && head-last_new>SOFT) break;
    if(target && !memcmp(p,tp,h)){found_target=1; break;}
    int f=p[0];
    for(int k=3;k<=h+1;k++){ int wk=(k<=h)?p[k-1]:s; if(!E(f,wk))continue;
      for(int i=0;i<k-1;i++)q[i]=p[k-2-i]; for(int i=k-1;i<h;i++)q[i]=p[i];
      if(pool_n>=cap){ goto out; }
      hs_insert(q); }
  }
  if(!found_target) *closed=1;
out:
  if(target) return found_target? (size_t)-2 : pool_n; // -2 signals target reached
  return pool_n;
}

static size_t CAP=400000; static int EXACTH=9, BRANCH=2; static long budget;
static int nodes_used;
// P,T full paths (front index 0, b at n-1) sharing suffix of length L.
static int solve(const int *P,const int *T,int L,int depth){
  if(--budget<0) return 0;
  int h=n-L; if(h<=2){ return !memcmp(P,T,sizeof(int)*n); }
  // extend common suffix greedily if already equal
  if(P[h-1]==T[h-1]) return solve(P,T,L+1,depth);
  int s=P[h];
  int closed;
  if(h<=EXACTH){ size_t r=bfs_sub(P,h,s,40000000,&closed,T); if(r==(size_t)-2) return 1;
    // sub-problem disconnected: retry with 1 and 2 more free positions (exact, larger state space)
    for(int up=1;up<=2&&h+up<=n-1;up++){ size_t r2=bfs_sub(P,h+up,P[h+up],60000000,&closed,T); if(r2==(size_t)-2) return 1; }
    return 0; }
  // BFS from P side
  size_t nP=bfs_sub(P,h,s,CAP,&closed,NULL); (void)nP;
  unsigned char wP[MAXN][MAXN]; int hP[MAXN]; memcpy(wP,wit,sizeof wit); memcpy(hP,haswit,sizeof hP);
  size_t nT=bfs_sub(T,h,s,CAP,&closed,NULL); (void)nT;
  // candidates
  u32 rem=0; for(int i=0;i<h;i++) rem|=1u<<P[i];
  int cand[MAXN],nc=0; for(int x=0;x<n;x++) if(hP[x]&&haswit[x]) cand[nc++]=x;
  // sort by remaining degree ascending
  for(int i=0;i<nc;i++)for(int j=i+1;j<nc;j++){int dx=__builtin_popcount(adj[cand[i]]&rem), dy=__builtin_popcount(adj[cand[j]]&rem); if(dy<dx){int t=cand[i];cand[i]=cand[j];cand[j]=t;}}
  int lim = depth<3? BRANCH+1 : BRANCH; if(lim<1)lim=1;
  unsigned char wT[MAXN][MAXN]; memcpy(wT,wit,sizeof wit);
  for(int c=0;c<nc&&c<lim;c++){ int x=cand[c];
    int P2[MAXN],T2[MAXN]; for(int i=0;i<h;i++){P2[i]=wP[x][i];T2[i]=wT[x][i];} for(int i=h;i<n;i++){P2[i]=P[i];T2[i]=T[i];}
    if(solve(P2,T2,L+1,depth+1)) return 1; }
  return 0;
}

// full-component BFS from P (cap); returns size, closed flag, and whether T reached
static size_t comp_bfs(const int *P,const int *T,size_t cap,int *closed,int *hitT){
  int pre[MAXN]; for(int i=0;i<n-1;i++)pre[i]=P[i];
  size_t r=bfs_sub(pre,n-1,P[n-1],cap,closed,T);
  if(r==(size_t)-2){*hitT=1; *closed=0; return 0;}
  *hitT=0; return r;
}

int main(int argc,char**argv){
  int S=40,onlyb=-1; size_t compcap=20000000; long bud=20000;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"-s"))S=atoi(argv[++i]); else if(!strcmp(argv[i],"-c"))CAP=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-r"))rng_s=strtoull(argv[++i],0,10)*2654435761ULL+12345;
    else if(!strcmp(argv[i],"-b"))onlyb=atoi(argv[++i]); else if(!strcmp(argv[i],"-x"))EXACTH=atoi(argv[++i]);
    else if(!strcmp(argv[i],"-B"))BRANCH=atoi(argv[++i]); else if(!strcmp(argv[i],"-C"))compcap=strtoull(argv[++i],0,10);
    else if(!strcmp(argv[i],"-u"))bud=atol(argv[++i]); else if(!strcmp(argv[i],"-S"))SOFT=strtoull(argv[++i],0,10); }
  char line[512]; long graphs=0,ok=0,unres=0,disc=0,nohp=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0]||line[0]=='>')continue; if(parse_g6(line)<0)continue; graphs++;
    int gstat=0;
    for(int b=0;b<n;b++){ if(onlyb>=0&&b!=onlyb)continue;
      static int paths[512][MAXN]; int got=0;
      for(int t=0;t<S&&t<512;t++){ if(rand_hampath(b,paths[got]))got++; }
      if(!got){nohp++; printf("NOHP %s b=%d\n",line,b); continue;}
      int fails=0,cert=0; size_t certsize=0;
      for(int t=1;t<got;t++){
        budget=bud; if(solve(paths[t],paths[0],1,0)) continue;
        // try the other direction (reversibility: same question, different search)
        budget=bud; if(solve(paths[0],paths[t],1,0)) continue;
        fails++;
        int closed,hit; size_t sz=comp_bfs(paths[t],paths[0],compcap,&closed,&hit);
        if(hit) { fails--; continue; }
        if(closed){ cert=1; certsize=sz; printf("DISCONNECTED %s b=%d component_of_sample%d_size=%zu (closed, excludes T) P=",line,b,t,sz); for(int i=0;i<n;i++)printf("%d%c",paths[t][i],i<n-1?',':'\n'); break; }
        // also BFS from T
        sz=comp_bfs(paths[0],paths[t],compcap,&closed,&hit);
        if(closed&&!hit){ cert=1; certsize=sz; printf("DISCONNECTED %s b=%d component_of_T_size=%zu (closed, excludes sample%d)\n",line,b,sz,t); break; }
      }
      (void)certsize;
      if(cert){disc++; gstat=2;}
      else if(fails){unres++; if(gstat<1)gstat=1; printf("UNRESOLVED %s b=%d failed=%d/%d\n",line,b,fails,got-1);}
      else ok++;
      fflush(stdout);
    }
    printf("GRAPH %s status=%s\n",line,gstat==2?"DISCONNECTED":gstat==1?"UNRESOLVED":"OK"); fflush(stdout);
  }
  printf("SUMMARY graphs=%ld pairs_ok=%ld unresolved=%ld disconnected=%ld nohp=%ld\n",graphs,ok,unres,disc,nohp);
  return 0;}
