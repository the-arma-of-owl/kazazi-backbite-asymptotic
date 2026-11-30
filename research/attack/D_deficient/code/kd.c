// kd.c -- exact connectivity of Kazazi's backbite graph R(G) (paths identified with reversals).
// Own code (attack D). Reads lines "graph6 [name...]" from stdin, n <= 16.
// Modes (argv[1]):
//   R     : count Hamiltonian paths (DP), BFS from one path; print conn / DISC (+ component sizes if DISC)
//   comp  : always print all component sizes
// Options: argv[2] = max #undirected paths (skip graph if more; default 3e8)
// Output per graph: "<g6> <name> n=.. delta=.. hp=.. RESULT [comps: ...]"
// Backbite (0-indexed path w[0..n-1]): front target w[k], 2<=k<=n-1, w0~wk: rev(w[0..k-1]) w[k..n-1];
// back target w[k], 0<=k<=n-3, w[n-1]~w[k]: w[0..k] rev(w[k+1..n-1]).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int n; static uint32_t adj[16];
static uint64_t *dp;

static inline uint64_t pack(const int *w){uint64_t k=0; for(int i=0;i<n;i++) k|=(uint64_t)w[i]<<(4*i); return k;}
static inline void unpack(uint64_t k,int *w){for(int i=0;i<n;i++) w[i]=(k>>(4*i))&15;}
static inline uint64_t canon(const int *w){
    uint64_t a=0,b=0; for(int i=0;i<n;i++){ a|=(uint64_t)w[i]<<(4*i); b|=(uint64_t)w[n-1-i]<<(4*i);} return a<b?a:b;
}
static uint64_t *tab=NULL; static uint64_t tabsz=0, tabmask;
static void hs_init(uint64_t want){ uint64_t s=1; while(s<2*want+16) s<<=1;
    if(s>tabsz){ free(tab); tab=malloc(s*8); if(!tab){fprintf(stderr,"oom tab\n"); exit(1);} tabsz=s; }
    tabmask=s-1; memset(tab,0,s*8); }
static inline int hs_add(uint64_t key){ key+=1; uint64_t h=(key*0x9E3779B97F4A7C15ULL)>>20;
    for(;;){ h&=tabmask; if(tab[h]==key) return 0; if(!tab[h]){tab[h]=key; return 1;} h++; } }
static inline int hs_has(uint64_t key){ key+=1; uint64_t h=(key*0x9E3779B97F4A7C15ULL)>>20;
    for(;;){ h&=tabmask; if(tab[h]==key) return 1; if(!tab[h]) return 0; h++; } }
static uint64_t *queue=NULL; static uint64_t qsz=0;
static void q_reserve(uint64_t m){ if(m>qsz){ free(queue); queue=malloc(m*8); if(!queue){fprintf(stderr,"oom q\n"); exit(1);} qsz=m; } }

static int parse_g6(const char *s){
    n=s[0]-63; if(n<1||n>16) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;}
    }
    return 1;
}
static uint64_t count_dir_paths(void){
    uint32_t F=(1u<<n)-1; memset(dp,0,(size_t)(F+1)*n*8);
    for(int v=0;v<n;v++) dp[(1u<<v)*n+v]=1;
    for(uint32_t m=1;m<=F;m++) for(int v=0;v<n;v++){ uint64_t c=dp[(size_t)m*n+v]; if(!c) continue;
        uint32_t nb=adj[v]&~m; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; dp[(size_t)(m|1u<<u)*n+u]+=c;} }
    uint64_t t=0; for(int v=0;v<n;v++) t+=dp[(size_t)F*n+v]; return t;
}
// reconstruct one Ham path from dp (backwards)
static int ref_path(int *w){
    uint32_t F=(1u<<n)-1; int v=-1;
    for(int u=0;u<n;u++) if(dp[(size_t)F*n+u]){v=u;break;}
    if(v<0) return 0;
    uint32_t m=F; for(int pos=n-1;pos>=0;pos--){ w[pos]=v; uint32_t pm=m&~(1u<<v); if(!pm) break;
        int nx=-1; uint32_t nb=adj[v]&pm; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; if(dp[(size_t)pm*n+u]){nx=u;break;}}
        if(nx<0) return 0; m=pm; v=nx; }
    return 1;
}
static uint64_t bfs_from(uint64_t start){
    uint64_t h=0,t=0; if(!hs_add(start)) return 0; queue[t++]=start;
    int w[16],x[16];
    while(h<t){ uint64_t k=queue[h++]; unpack(k,w);
        uint32_t a0=adj[w[0]], a1=adj[w[n-1]];
        for(int kk=2;kk<=n-1;kk++) if((a0>>w[kk])&1){
            for(int i=0;i<kk;i++) x[i]=w[kk-1-i]; for(int i=kk;i<n;i++) x[i]=w[i];
            uint64_t c=canon(x); if(hs_add(c)) queue[t++]=c; }
        for(int kk=0;kk<=n-3;kk++) if((a1>>w[kk])&1){
            for(int i=0;i<=kk;i++) x[i]=w[i]; for(int i=kk+1;i<n;i++) x[i]=w[n-1-(i-kk-1)];
            uint64_t c=canon(x); if(hs_add(c)) queue[t++]=c; }
    }
    return t;
}
// enumerate all paths (canonical orientation w0<w[n-1]); for each unvisited, BFS its component
static uint64_t *compsz; static int ncomp, compcap;
static void enum_rec(int *w,int len,uint32_t used){
    if(len==n){ if(w[0]<w[n-1]){ uint64_t k=canon(w); if(!hs_has(k)){ uint64_t s=bfs_from(k);
            if(ncomp==compcap){compcap=compcap?2*compcap:64; compsz=realloc(compsz,compcap*8);} compsz[ncomp++]=s; } } return; }
    uint32_t F=(1u<<n)-1;
    uint32_t c = len==0 ? F : (adj[w[len-1]]&~used);
    while(c){ int v=__builtin_ctz(c); c&=c-1;
        uint32_t U=used|(1u<<v); // completions from v covering F\U plus v
        if(!dp[(size_t)((F&~U)|(1u<<v))*n+v]) continue;
        w[len]=v; enum_rec(w,len+1,U); } }
static int cmpd(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b; return x<y?1:x>y?-1:0;}

int main(int argc,char**argv){
    const char *mode=argc>1?argv[1]:"R"; double cap=argc>2?atof(argv[2]):3e8;
    dp=malloc((size_t)(1u<<16)*16*8);
    char line[1024]; long idx=0,nconn=0,ndisc=0,nskip=0,nnohp=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]) continue;
        char g6[256]; char name[768]; name[0]=0;
        if(sscanf(line,"%255s %767[^\n]",g6,name)<1) continue;
        if(!parse_g6(g6)) continue; idx++;
        int mind=99; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<mind) mind=d;}
        uint64_t dirc=count_dir_paths(); uint64_t hp=dirc/2;
        printf("%s %s n=%d delta=%d hp=%llu",g6,name[0]?name:"-",n,mind,(unsigned long long)hp);
        if(hp==0){ printf(" NOHP\n"); nnohp++; fflush(stdout); continue; }
        if((double)hp>cap){ printf(" SKIP\n"); nskip++; fflush(stdout); continue; }
        hs_init(hp); q_reserve(hp+1);
        int w[16]; if(!ref_path(w)){ printf(" ERRREF\n"); continue; }
        uint64_t r=bfs_from(canon(w));
        int disc = (r!=hp);
        if(!disc && strcmp(mode,"comp")){ printf(" conn\n"); nconn++; fflush(stdout); continue; }
        // components
        ncomp=1; if(!compcap){compcap=64; compsz=malloc(compcap*8);} compsz[0]=r;
        int ww[16]; enum_rec(ww,0,0);
        uint64_t tot=0; for(int i=0;i<ncomp;i++) tot+=compsz[i];
        qsort(compsz,ncomp,8,cmpd);
        printf(" %s ncomp=%d sum=%llu comps:",disc?"DISC":"conn",ncomp,(unsigned long long)tot);
        int lim=ncomp<50?ncomp:50; for(int i=0;i<lim;i++) printf(" %llu",(unsigned long long)compsz[i]);
        if(ncomp>lim) printf(" ...");
        printf("\n"); fflush(stdout);
        if(disc) ndisc++; else nconn++;
        if(tot!=hp) fprintf(stderr,"WARNING: component sum %llu != hp %llu for %s\n",(unsigned long long)tot,(unsigned long long)hp,g6);
    }
    fprintf(stderr,"SUMMARY graphs=%ld conn=%ld DISC=%ld skip=%ld nohp=%ld\n",idx,nconn,ndisc,nskip,nnohp);
    return 0;
}
