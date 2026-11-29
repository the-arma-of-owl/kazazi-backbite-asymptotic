// Independent R(G) / R_b(G) checker (audit). Exact, deterministic.
// Reads graph6 from stdin (n<=15). Modes:
//   rg R    : per graph print "idx conn|DISC hp=<#undirected Ham paths> reached=<..>"
//   rg Rb   : per graph print "idx ok|FAIL" with per-b info for failures (R_b: paths with
//             endpoint b, rotations only at the other end)
//   rg comp : print all component sizes of R(G) (enumeration-based)
//   Add 'q' as 2nd arg to print only bad graphs + a summary.
// Backbite at front end of w[0..n-1]: target w[k], 2<=k<=n-1, w0~wk: new = rev(w[0..k-1]) w[k..n-1].
// At back end: target w[k], 0<=k<=n-3, w[n-1]~w[k]: new = w[0..k] rev(w[k+1..n-1]).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int n; static uint32_t adj[16];
static uint64_t *dp; // dp[mask*n+v]

static inline uint64_t pack(const int *w){uint64_t k=0; for(int i=0;i<n;i++) k|=(uint64_t)w[i]<<(4*i); return k;}
static inline void unpack(uint64_t k,int *w){for(int i=0;i<n;i++) w[i]=(k>>(4*i))&15;}
static inline uint64_t canon(const int *w){ // path identified with reversal
    int r[16]; for(int i=0;i<n;i++) r[i]=w[n-1-i];
    uint64_t a=pack(w), b=pack(r); return a<b?a:b;
}
// hash set
static uint64_t *tab; static uint64_t tabsz, tabmask;
static void hs_init(uint64_t want){ uint64_t s=1; while(s<2*want+16) s<<=1;
    if(s>tabsz){ free(tab); tab=malloc(s*8); tabsz=s; } tabmask=s-1; memset(tab,0,s*8); }
static inline int hs_add(uint64_t key){ key+=1; uint64_t h=(key*0x9E3779B97F4A7C15ULL)>>17;
    for(;;){ h&=tabmask; if(tab[h]==key) return 0; if(!tab[h]){tab[h]=key; return 1;} h++; } }
static uint64_t *queue; static uint64_t qsz;
static void q_reserve(uint64_t m){ if(m>qsz){ free(queue); queue=malloc(m*8); qsz=m; } }

static int parse_g6(const char *s){
    n=s[0]-63; if(n<1||n>15) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;}
    }
    return 1;
}
// count directed Hamiltonian paths starting in startmask
static uint64_t count_paths(uint32_t startmask){
    uint32_t F=(1u<<n)-1; memset(dp,0,(size_t)(F+1)*n*8);
    for(int v=0;v<n;v++) if((startmask>>v)&1) dp[(1u<<v)*n+v]=1;
    for(uint32_t m=1;m<=F;m++) for(int v=0;v<n;v++){ uint64_t c=dp[m*n+v]; if(!c) continue;
        uint32_t nb=adj[v]&~m; while(nb){int u=__builtin_ctz(nb); nb&=nb-1; dp[(m|1u<<u)*n+u]+=c;} }
    uint64_t t=0; for(int v=0;v<n;v++) t+=dp[F*n+v]; return t;
}
static int found; static int fw[16];
static void find_path(int *w,int len,uint32_t used,int start){
    if(found) return;
    if(len==n){ memcpy(fw,w,n*sizeof(int)); found=1; return; }
    uint32_t c = len==0 ? (start>=0? (1u<<start):((1u<<n)-1)) : (adj[w[len-1]]&~used);
    while(c && !found){ int v=__builtin_ctz(c); c&=c-1; w[len]=v; find_path(w,len+1,used|(1u<<v),start);} }

// BFS in R(G) from canonical path key; returns #reached
static uint64_t bfs_R(uint64_t start){
    uint64_t h=0,t=0; hs_add(start); queue[t++]=start;
    int w[16],x[16];
    while(h<t){ uint64_t k=queue[h++]; unpack(k,w);
        for(int kk=2;kk<=n-1;kk++) if((adj[w[0]]>>w[kk])&1){
            for(int i=0;i<kk;i++) x[i]=w[kk-1-i]; for(int i=kk;i<n;i++) x[i]=w[i];
            uint64_t c=canon(x); if(hs_add(c)) queue[t++]=c; }
        for(int kk=0;kk<=n-3;kk++) if((adj[w[n-1]]>>w[kk])&1){
            for(int i=0;i<=kk;i++) x[i]=w[i]; for(int i=kk+1;i<n;i++) x[i]=w[n-1-(i-kk-1)];
            uint64_t c=canon(x); if(hs_add(c)) queue[t++]=c; }
    }
    return t;
}
// BFS in R_b: paths stored with b at position n-1; rotations at front only
static uint64_t bfs_Rb(uint64_t start){
    uint64_t h=0,t=0; hs_add(start); queue[t++]=start; int w[16],x[16];
    while(h<t){ uint64_t k=queue[h++]; unpack(k,w);
        for(int kk=2;kk<=n-1;kk++) if((adj[w[0]]>>w[kk])&1){
            for(int i=0;i<kk;i++) x[i]=w[kk-1-i]; for(int i=kk;i<n;i++) x[i]=w[i];
            uint64_t c=pack(x); if(hs_add(c)) queue[t++]=c; }
    }
    return t;
}
// enumeration for components
static uint64_t *all; static uint64_t nall;
static void enum_paths(int *w,int len,uint32_t used){
    if(len==n){ if(w[0]<w[n-1]) all[nall++]=pack(w); return; }
    uint32_t c = len==0 ? ((1u<<n)-1) : (adj[w[len-1]]&~used);
    while(c){ int v=__builtin_ctz(c); c&=c-1; w[len]=v; enum_paths(w,len+1,used|(1u<<v)); } }

int main(int argc,char**argv){
    const char *mode=argc>1?argv[1]:"R"; int quiet=argc>2&&argv[2][0]=='q';
    dp=malloc((size_t)(1u<<15)*15*8);
    char line[512]; long idx=0, nbad=0, nempty=0; uint64_t totpaths=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]) continue; if(!parse_g6(line)) continue; idx++;
        if(!strcmp(mode,"R")){
            uint64_t hp=count_paths((1u<<n)-1)/2; totpaths+=hp;
            if(hp==0){ nempty++; if(!quiet) printf("%ld %s NOHP\n",idx,line); continue; }
            found=0; int w[16]; find_path(w,0,0,-1);
            hs_init(hp); q_reserve(hp+1);
            uint64_t r=bfs_R(canon(fw));
            if(r!=hp){ nbad++; printf("%ld %s DISC hp=%llu reached=%llu\n",idx,line,(unsigned long long)hp,(unsigned long long)r);}
            else if(!quiet) printf("%ld %s conn hp=%llu\n",idx,line,(unsigned long long)hp);
        } else if(!strcmp(mode,"Rb")){
            int bad=0; char info[2048]; info[0]=0;
            for(int b=0;b<n;b++){
                uint64_t cnt=count_paths(1u<<b); // directed paths starting at b == paths ending at b
                totpaths+=cnt;
                if(cnt==0){ bad|=2; sprintf(info+strlen(info)," b%d:empty",b); continue; }
                found=0; int w[16]; find_path(w,0,0,b); // starts at b
                int x[16]; for(int i=0;i<n;i++) x[i]=fw[n-1-i]; // b at end
                hs_init(cnt); q_reserve(cnt+1);
                uint64_t r=bfs_Rb(pack(x));
                if(r!=cnt){ bad|=1; sprintf(info+strlen(info)," b%d:%llu/%llu",b,(unsigned long long)r,(unsigned long long)cnt); }
            }
            if(bad&1) nbad++; if(bad&2) nempty++;
            if(bad) printf("%ld %s %s%s\n",idx,line,(bad&1)?"FAIL":"EMPTYONLY",info);
            else if(!quiet) printf("%ld %s ok\n",idx,line);
        } else { // comp
            uint64_t hp=count_paths((1u<<n)-1)/2;
            all=realloc(all,(hp+1)*8); nall=0; int w[16]; enum_paths(w,0,0);
            hs_init(hp); q_reserve(hp+1);
            printf("%ld %s hp=%llu comps:",idx,line,(unsigned long long)hp);
            for(uint64_t i=0;i<nall;i++){ int ww[16]; unpack(all[i],ww); uint64_t c=canon(ww);
                // test membership: hs_add returns 0 if present
                if(hs_add(c)){ // new component; BFS (bfs_R re-adds start -> handle)
                    uint64_t h=0,t=0; queue[t++]=c; int x[16],y[16];
                    while(h<t){ uint64_t k=queue[h++]; unpack(k,x);
                        for(int kk=2;kk<=n-1;kk++) if((adj[x[0]]>>x[kk])&1){
                            for(int q=0;q<kk;q++) y[q]=x[kk-1-q]; for(int q=kk;q<n;q++) y[q]=x[q];
                            uint64_t cc=canon(y); if(hs_add(cc)) queue[t++]=cc; }
                        for(int kk=0;kk<=n-3;kk++) if((adj[x[n-1]]>>x[kk])&1){
                            for(int q=0;q<=kk;q++) y[q]=x[q]; for(int q=kk+1;q<n;q++) y[q]=x[n-1-(q-kk-1)];
                            uint64_t cc=canon(y); if(hs_add(cc)) queue[t++]=cc; }
                    }
                    printf(" %llu",(unsigned long long)t);
                }
            }
            printf("\n");
        }
    }
    fprintf(stderr,"SUMMARY mode=%s graphs=%ld bad=%ld empty/noHP=%ld totpaths=%llu\n",mode,idx,nbad,nempty,(unsigned long long)totpaths);
    return 0;
}
