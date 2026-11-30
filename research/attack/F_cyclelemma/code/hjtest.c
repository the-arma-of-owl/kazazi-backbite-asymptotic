// hjtest.c: for graphs (graph6 stdin), each b satisfying a degree condition, each Hamiltonian cycle C of G-b
// (up to CAP per (G,b); CAP=0 means all), test whether the generalized local join graph H_J on S=N(b) is connected.
// Joins: F_x~B_x; consecutive S-vertices (F_x~B_{x+}); Lemma J: x,y in S, W=(x+..y-) nonempty, exists u in [y,x-]
// with y- ~ u and x+ ~ u+  => F_x ~ B_y; and the mirror (reverse orientation: B_x ~ F_y with x-,y+ roles).
// Optional: JMODE=0 -> only B's three local joins (u=y or u=x- cases); JMODE=1 -> full Lemma J.
// Usage: hjtest cond needb needT needS cap jmode maxprint
//   cond bitmask: 1: d(b)>=needb, 2: d(t)>=needT for t not in N[b], 4: d(s)>=needS for s in N(b)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 20
static int n; static unsigned adj[MAXN];
static int parse_g6(const char *s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static int cond, needb, needT, needS, jmode; static long cap, maxprint, printed;
static int B, N; static int cyc[MAXN]; static long ncyc; static int stop;
static long tot_cycles, tot_multi, tot_bad; static long bad_this;
static int par[2*MAXN];
static int fnd(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
static void uni(int a,int b){a=fnd(a);b=fnd(b);if(a!=b)par[a]=b;}
static const char *curline;
static void test_cycle(void){
    // positions 0..N-1, cyc[i] vertex. S mask positions.
    int inS[MAXN]; int ns=0; int pos[MAXN];
    for(int i=0;i<N;i++){pos[cyc[i]]=i; inS[i]=(adj[B]>>cyc[i])&1; ns+=inS[i];}
    // count runs
    int runs=0; for(int i=0;i<N;i++) if(inS[i] && !inS[(i+N-1)%N]) runs++;
    tot_cycles++;
    if(runs<=1) return;
    tot_multi++;
    // nodes: F at position i -> 2i, B at i -> 2i+1
    for(int i=0;i<2*N;i++)par[i]=i;
    // neighbor masks in position space
    unsigned A[MAXN]; for(int i=0;i<N;i++){unsigned m=0; unsigned a=adj[cyc[i]]; for(int j=0;j<N;j++) if((a>>cyc[j])&1) m|=1u<<j; A[i]=m;}
    for(int i=0;i<N;i++) if(inS[i]){ uni(2*i,2*i+1); }
    for(int o=0;o<2;o++){
        // orientation o=0: forward (succ = i+1), F nodes 2i, B nodes 2i+1; o=1: reversed, roles of F,B swapped
        for(int xi=0;xi<N;xi++) if(inS[xi]) for(int yi=0;yi<N;yi++) if(inS[yi] && yi!=xi){
            int d = o==0 ? (yi-xi+N)%N : (xi-yi+N)%N; // steps from x to y in orientation
            int Fx = o==0 ? 2*xi : 2*xi+1; int By = o==0 ? 2*yi+1 : 2*yi;
            if(d==1){ uni(Fx,By); continue; }
            if(jmode==2){ // only consecutive-run transitions: x last of its run, y first of next run, all between in T
                int ok2=1; int z = o==0 ? (xi+1)%N : (xi+N-1)%N; while(z!=yi){ if(inS[z]){ok2=0;break;} z = o==0 ? (z+1)%N : (z+N-1)%N; }
                if(!ok2) continue; }
            int xp = o==0 ? (xi+1)%N : (xi+N-1)%N; int ym = o==0 ? (yi+N-1)%N : (yi+1)%N;
            // u ranges over arc from y to x- (in orientation), u+ = next
            int u=yi; int found=0;
            while(u!=xi){ int up = o==0 ? (u+1)%N : (u+N-1)%N;
                if(jmode==0 && !(u==yi || up==xi)) { u=up; continue; }
                if(((A[ym]>>u)&1) && ((A[xp]>>up)&1)){found=1;break;}
                u=up; }
            if(found) uni(Fx,By);
        }
    }
    int r=-1, ok=1; for(int i=0;i<N;i++) if(inS[i]){ int f=fnd(2*i); if(r<0)r=f; else if(f!=r){ok=0;break;} }
    if(!ok){ tot_bad++; bad_this++;
        if(printed<maxprint){ printed++; printf("HJBAD %s b=%d C=(",curline,B); for(int i=0;i<N;i++)printf("%d%s",cyc[i],i<N-1?",":")");
            printf(" S={"); for(int v=0;v<n;v++) if((adj[B]>>v)&1) printf("%d,",v); printf("} runs=%d\n",runs);} }
}
static void dfs(int d, unsigned used){
    if(stop) return;
    if(d==N){ if(((adj[cyc[N-1]]>>cyc[0])&1) && cyc[1]<cyc[N-1]){ test_cycle(); ncyc++; if(cap && ncyc>=cap) stop=1; } return; }
    unsigned c=adj[cyc[d-1]]&~used&~(1u<<B);
    while(c){int w=__builtin_ctz(c);c&=c-1;cyc[d]=w;dfs(d+1,used|(1u<<w)); if(stop)return;}
}
static int condok(int b){
    int db=__builtin_popcount(adj[b]);
    if((cond&1) && db<needb) return 0;
    for(int v=0;v<n;v++){ if(v==b)continue; int d=__builtin_popcount(adj[v]);
        if((adj[b]>>v)&1){ if((cond&4) && d<needS) return 0; } else { if((cond&2) && d<needT) return 0; } }
    return 1;
}
int main(int argc,char**argv){
    cond=argc>1?atoi(argv[1]):7; int nb=argc>2?atoi(argv[2]):-1, nt=argc>3?atoi(argv[3]):-1, nsv=argc>4?atoi(argv[4]):-1;
    cap=argc>5?atol(argv[5]):0; jmode=argc>6?atoi(argv[6]):1; maxprint=argc>7?atol(argv[7]):20;
    char line[256]; long graphs=0, pairs=0, badgraphs=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]||line[0]=='>')continue; if(parse_g6(line)<0)continue; graphs++; curline=line;
        int half=(n+1)/2; needb = nb>=0? nb: half; needT = nt>=0? nt: half; needS = nsv>=0? nsv: half;
        if(nb<-1) needb=half+(-nb-1); if(nt<-1) needT=half+(-nt-1); if(nsv<-1) needS=half+(-nsv-1);
        bad_this=0;
        for(B=0;B<n;B++){ if(!condok(B))continue; pairs++; N=n-1;
            // start vertex: smallest vertex != B
            int s=(B==0)?1:0; cyc[0]=s; ncyc=0; stop=0; dfs(1,1u<<s); }
        if(bad_this) badgraphs++;
    }
    printf("SUMMARY graphs=%ld pairs=%ld cycles=%ld multirun=%ld HJbad=%ld badgraphs=%ld (jmode=%d cap=%ld)\n",graphs,pairs,tot_cycles,tot_multi,tot_bad,badgraphs,jmode,cap);
    return 0;
}
