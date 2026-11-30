// hjdist.c: for each (G,b,C) with >=2 runs: contract runs; build run-graph with Lemma J edges;
// compute for each consecutive run pair (R_i,R_{i+1}) their distance in the run graph; histogram of max.
// Also histogram of "span": for the shortest path between consecutive runs, max cyclic run-index offset used.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 20
static int n; static unsigned adj[MAXN];
static int parse_g6(const char *s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static int B,N; static int cyc[MAXN]; static long ncyc, cap; static int stop;
static long hist[16], histspan[16], tot; static const char*curline; static long printed;
static void test_cycle(void){
    int inS[MAXN]; for(int i=0;i<N;i++) inS[i]=(adj[B]>>cyc[i])&1;
    int runs=0; int runid[MAXN]; for(int i=0;i<N;i++) runid[i]=-1;
    int start=-1; for(int i=0;i<N;i++) if(!inS[i]){start=i;break;} if(start<0) return;
    int rs[MAXN], re[MAXN];
    for(int k=1;k<=N;k++){int i=(start+k)%N; if(inS[i]){ if(!inS[(i+N-1)%N]){rs[runs]=i;runs++;} runid[i]=runs-1; re[runs-1]=i; }}
    if(runs<2) return; tot++;
    unsigned A[MAXN]; for(int i=0;i<N;i++){unsigned m=0; for(int j=0;j<N;j++) if((adj[cyc[i]]>>cyc[j])&1) m|=1u<<j; A[i]=m;}
    int R[MAXN][MAXN]; memset(R,0,sizeof R);
    for(int xi=0;xi<N;xi++) if(inS[xi]) for(int yi=0;yi<N;yi++) if(inS[yi]&&yi!=xi){
        if((yi-xi+N)%N==1){R[runid[xi]][runid[yi]]=R[runid[yi]][runid[xi]]=1;continue;}
        int xp=(xi+1)%N, ym=(yi+N-1)%N; int u=yi;
        while(u!=xi){int up=(u+1)%N; if(((A[ym]>>u)&1)&&((A[xp]>>up)&1)){R[runid[xi]][runid[yi]]=R[runid[yi]][runid[xi]]=1;break;} u=up;}
    }
    int worst=0, worstspan=0;
    for(int r=0;r<runs;r++){ int s2=(r+1)%runs; // BFS from r
        int dist[MAXN]; for(int i=0;i<runs;i++)dist[i]=-1; int q[MAXN],qh=0,qt=0; dist[r]=0;q[qt++]=r;
        while(qh<qt){int v=q[qh++]; for(int w=0;w<runs;w++) if(R[v][w]&&dist[w]<0){dist[w]=dist[v]+1;q[qt++]=w;}}
        if(dist[s2]<0){printf("DISCONNECTED %s\n",curline); continue;}
        if(dist[s2]>worst) worst=dist[s2];
    }
    if(worst>15)worst=15; hist[worst]++;
    if(worst>=3 && printed<10){printed++; printf("FAR %s b=%d dist=%d C=(",curline,B,worst); for(int i=0;i<N;i++)printf("%d%s",cyc[i],i<N-1?",":")"); printf(" runs=%d\n",runs);}
}
static void dfs(int d, unsigned used){
    if(stop) return;
    if(d==N){ if(((adj[cyc[N-1]]>>cyc[0])&1) && cyc[1]<cyc[N-1]){ test_cycle(); ncyc++; if(cap && ncyc>=cap) stop=1; } return; }
    unsigned c=adj[cyc[d-1]]&~used&~(1u<<B);
    while(c){int w=__builtin_ctz(c);c&=c-1;cyc[d]=w;dfs(d+1,used|(1u<<w)); if(stop)return;}
}
int main(int argc,char**argv){
    cap=argc>1?atol(argv[1]):0; char line[256];
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]||line[0]=='>')continue; if(parse_g6(line)<0)continue; curline=line;
        for(B=0;B<n;B++){ N=n-1; int s=(B==0)?1:0; cyc[0]=s; ncyc=0; stop=0; dfs(1,1u<<s); }
    }
    printf("multirun cycles %ld; histogram of max consecutive-run distance:",tot); for(int i=0;i<16;i++) if(hist[i]) printf(" d%d:%ld",i,hist[i]); printf("\n");
    return 0;
}
