// rgxb.c -- big version of rgx.c (n <= 24, 5-bit packing in unsigned __int128). Same algorithm.
// rgx.c -- exact connectivity / components of Kazazi's backbite graph R(G).
// Own code (attack E). Vertices of R(G): Hamiltonian paths, a path identified with its reversal.
// Moves: backbite at either end.  Front: target w[k], 2<=k<=n-1, w0~wk -> rev(w[0..k-1]) w[k..n-1].
//                                 Back : target w[k], 0<=k<=n-3, w[n-1]~w[k] -> w[0..k] rev(w[k+1..n-1]).
// Method: DP g[mask][v] = #completions of a partial path (visited set mask, current end v) to a
// Hamiltonian path; this gives an exact perfect ranking of directed Hamiltonian paths in [0,D).
// Paths are stored in canonical orientation (w0 < w[n-1]); a bitmap over ranks marks visited paths.
// BFS from one path; connected iff reached == D/2.  Mode comp: full decomposition (unranking).
// n <= 16.  Input: graph6 lines (anything after first whitespace is echoed as a tag).
// Usage: rgx [-m conn|comp] [-a] [-d mindeg] [-e exactdeg] [-x maxpaths] [-q]
//   -a : print every graph (default: only disconnected ones)
//   -d : skip graphs with delta < mindeg ; -e : skip graphs with delta != exactdeg
//   -x : skip (and report SKIP) graphs with more than maxpaths undirected Hamiltonian paths
//   -q : no per-graph output except DISC lines
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <getopt.h>

typedef unsigned __int128 u128;
#define MAXN 24
static int n; static uint32_t adj[MAXN];
static uint64_t *g; static size_t gcap=0;
static uint64_t startoff[MAXN+1];
static uint8_t *bm; static size_t bmcap=0;
static u128 *queue; static size_t qcap=0;

static int parse_g6(const char *s){
    if(s[0]<63) return 0;
    n=s[0]-63; if(n<1||n>MAXN) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1; size_t L=strlen(p);
    int need=(n*(n-1)/2+5)/6; if((int)L<need) return 0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;}
    }
    return 1;
}
static int mindeg(void){ int d=99; for(int i=0;i<n;i++){int c=__builtin_popcount(adj[i]); if(c<d)d=c;} return d; }

// g[mask*n+v]: number of ways to complete; computed for masks containing v.
static uint64_t build_g(void){
    uint32_t F=(1u<<n)-1; size_t need=(size_t)(F+1)*n;
    if(need>gcap){ free(g); g=malloc(need*8); if(!g){fprintf(stderr,"oom g\n"); exit(1);} gcap=need; }
    for(int v=0;v<n;v++) g[(size_t)F*n+v]=1;
    for(int64_t m=(int64_t)F-1;m>=1;m--){
        uint64_t *row=g+(size_t)m*n;
        uint32_t mm=(uint32_t)m;
        for(int v=0;v<n;v++){
            if(!((mm>>v)&1)){ row[v]=0; continue; }
            uint32_t c=adj[v]&~mm; uint64_t s=0;
            while(c){int u=__builtin_ctz(c); c&=c-1; s+=g[(size_t)(mm|1u<<u)*n+u];}
            row[v]=s;
        }
    }
    uint64_t D=0; startoff[0]=0;
    for(int v=0;v<n;v++){ D+=g[(size_t)(1u<<v)*n+v]; startoff[v+1]=D; }
    return D;
}
static inline uint64_t rank_dir(const uint8_t *w){
    uint64_t r=startoff[w[0]]; uint32_t mask=1u<<w[0];
    for(int i=0;i<n-1;i++){
        uint32_t c=adj[w[i]]&~mask&((1u<<w[i+1])-1);
        while(c){int u=__builtin_ctz(c); c&=c-1; r+=g[(size_t)(mask|1u<<u)*n+u];}
        mask|=1u<<w[i+1];
    }
    return r;
}
static inline uint64_t rank_can(const uint8_t *w){
    if(w[0]<w[n-1]) return rank_dir(w);
    uint8_t r[MAXN]; for(int i=0;i<n;i++) r[i]=w[n-1-i]; return rank_dir(r);
}
static void unrank_dir(uint64_t r,uint8_t *w){
    int v=0; while(startoff[v+1]<=r) v++;
    r-=startoff[v]; w[0]=v; uint32_t mask=1u<<v;
    for(int i=0;i<n-1;i++){
        uint32_t c=adj[w[i]]&~mask;
        for(;;){ int u=__builtin_ctz(c); c&=c-1; uint64_t x=g[(size_t)(mask|1u<<u)*n+u];
            if(r<x){ w[i+1]=u; mask|=1u<<u; break; } r-=x; }
    }
}
static inline u128 pack(const uint8_t *w){u128 k=0; for(int i=0;i<n;i++) k|=(u128)w[i]<<(5*i); return k;}
static inline void unpack(u128 k,uint8_t *w){for(int i=0;i<n;i++) w[i]=(uint8_t)((k>>(5*i))&31);}
static inline int tas(uint64_t r){ uint8_t b=1u<<(r&7); if(bm[r>>3]&b) return 0; bm[r>>3]|=b; return 1; }

static uint64_t bfs(const uint8_t *s0){
    uint8_t w[MAXN],x[MAXN]; uint64_t h=0,t=0;
    uint8_t s[MAXN]; memcpy(s,s0,n); if(s[0]>s[n-1]) for(int i=0;i<n;i++) s[i]=s0[n-1-i];
    if(!tas(rank_dir(s))) return 0; queue[t++]=pack(s);
    while(h<t){
        unpack(queue[h++],w);
        int pos[MAXN]; for(int i=0;i<n;i++) pos[w[i]]=i;
        uint32_t c=adj[w[0]];
        while(c){ int u=__builtin_ctz(c); c&=c-1; int k=pos[u]; if(k<2) continue;
            for(int i=0;i<k;i++) x[i]=w[k-1-i]; memcpy(x+k,w+k,n-k);
            if(x[0]>x[n-1]){ uint8_t y[MAXN]; for(int i=0;i<n;i++) y[i]=x[n-1-i]; memcpy(x,y,n); }
            if(tas(rank_dir(x))) queue[t++]=pack(x); }
        c=adj[w[n-1]];
        while(c){ int u=__builtin_ctz(c); c&=c-1; int k=pos[u]; if(k>n-3) continue;
            memcpy(x,w,k+1); for(int i=k+1;i<n;i++) x[i]=w[n-1-(i-k-1)];
            if(x[0]>x[n-1]){ uint8_t y[MAXN]; for(int i=0;i<n;i++) y[i]=x[n-1-i]; memcpy(x,y,n); }
            if(tas(rank_dir(x))) queue[t++]=pack(x); }
    }
    return t;
}

static int cmpu64(const void*a,const void*b){uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b; return x<y?1:(x>y?-1:0);}

int main(int argc,char**argv){
    int compmode=0, all=0, quiet=0, dmin=-1, dex=-1; uint64_t maxp=UINT64_MAX;
    int opt; while((opt=getopt(argc,argv,"m:ad:e:x:q"))!=-1){
        if(opt=='m') compmode=!strcmp(optarg,"comp");
        else if(opt=='a') all=1; else if(opt=='q') quiet=1;
        else if(opt=='d') dmin=atoi(optarg); else if(opt=='e') dex=atoi(optarg);
        else if(opt=='x') maxp=strtoull(optarg,0,10);
    }
    char line[4096]; long idx=0, nproc=0, nhp=0, ndisc=0, nskip=0, nnohp=0; uint64_t tot=0, maxseen=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
        char *tag=line; while(*tag && *tag!=' ' && *tag!='\t') tag++; if(*tag){*tag=0; tag++;}
        if(!parse_g6(line)){ fprintf(stderr,"bad g6: %s\n",line); continue; }
        idx++;
        int d=mindeg(); if(dmin>=0 && d<dmin) continue; if(dex>=0 && d!=dex) continue;
        nproc++;
        uint64_t D=build_g(); uint64_t P=D/2;
        if(D==0){ nnohp++; if(all&&!quiet) printf("%s %s n=%d delta=%d hp=0 NOHP\n",line,tag,n,d); continue; }
        nhp++; tot+=P; if(P>maxseen) maxseen=P;
        if(P>maxp){ nskip++; printf("%s %s n=%d delta=%d hp=%llu SKIP\n",line,tag,n,d,(unsigned long long)P); continue; }
        if(n==1){ if(all&&!quiet) printf("%s %s n=1 conn\n",line,tag); continue; }
        size_t bytes=(D+7)/8; if(bytes>bmcap){ free(bm); bm=malloc(bytes); if(!bm){fprintf(stderr,"oom bm\n"); exit(1);} bmcap=bytes; }
        memset(bm,0,bytes);
        if(P+1>qcap){ free(queue); qcap=P+1; queue=malloc(qcap*sizeof(u128)); if(!queue){fprintf(stderr,"oom q\n"); exit(1);} }
        if(!compmode){
            uint8_t w[MAXN]; unrank_dir(0,w);
            uint64_t r=bfs(w);
            if(r!=P){ ndisc++; printf("%s %s n=%d delta=%d hp=%llu DISC reached=%llu\n",line,tag,n,d,(unsigned long long)P,(unsigned long long)r); }
            else if(all&&!quiet) printf("%s %s n=%d delta=%d hp=%llu conn\n",line,tag,n,d,(unsigned long long)P);
        } else {
            uint64_t *cs=NULL; int nc=0, cc=0; uint64_t done=0;
            for(uint64_t r=0;r<D && done<P;r++){
                if(bm[r>>3]&(1u<<(r&7))) continue;
                uint8_t w[MAXN]; unrank_dir(r,w); if(w[0]>w[n-1]) continue;
                uint64_t s=bfs(w); done+=s;
                if(nc==cc){cc=cc?2*cc:64; cs=realloc(cs,cc*8);} cs[nc++]=s;
            }
            if(nc>1) ndisc++;
            if(nc>1 || all){
                qsort(cs,nc,8,cmpu64);
                printf("%s %s n=%d delta=%d hp=%llu comps=%d sizes:",line,tag,n,d,(unsigned long long)P,nc);
                int lim=nc<200?nc:200; for(int i=0;i<lim;i++) printf(" %llu",(unsigned long long)cs[i]); if(nc>lim) printf(" ...");
                printf("\n");
            }
            free(cs);
        }
        fflush(stdout);
    }
    fprintf(stderr,"SUMMARY read=%ld processed=%ld withHP=%ld noHP=%ld disc=%ld skipped=%ld totpaths=%llu maxpaths=%llu\n",
        idx,nproc,nhp,nnohp,ndisc,nskip,(unsigned long long)tot,(unsigned long long)maxseen);
    return 0;
}
