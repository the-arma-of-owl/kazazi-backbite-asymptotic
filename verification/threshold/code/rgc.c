// rgc.c -- exact connectivity of R(G) with cycle pruning (own code, attack E).
// Principle (Lemma 1 of the paper, with J = a Hamiltonian cycle C of G):
//   Let B be the set of orderings of the labelled cycle C_n (0..n-1) from which NO sequence of
//   C-adding backbites reaches a Hamiltonian path of C_n (computed by cbad.c, exact reverse BFS).
//   If C=(c_0..c_{n-1}) is a Hamiltonian cycle of G, every Hamiltonian path pi of G whose C-relative
//   ordering pos_C(pi) is not in B reaches a path C-e by G-moves (C-adding backbites are G-moves and
//   keep the path inside G), and all paths C-e lie in one component of R(G) (rotation).
//   Hence R(G) is connected iff every Hamiltonian path of G in B_C is joined in R(G) to a path outside B_C.
//   We test this by a BFS from each such path that stops at the first path outside B_C; if the BFS
//   exhausts its component inside B_C, R(G) is disconnected.
// Non-Hamiltonian graphs: full exact BFS over all Hamiltonian paths (ranking + bitmap), as in rgx.c.
// Every DISC graph is re-checked by a full component decomposition (sizes printed).
// Usage: rgc -b badfile [-e exactdeg] [-d mindeg] [-a]   (reads graph6 on stdin; n<=16)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <getopt.h>

static int n; static uint32_t adj[16];
// ---------- bad set ----------
static int bn=-1; static uint8_t (*bad)[16]; static long nbad=0;
static uint64_t *bt; static uint64_t btmask;
static inline uint64_t packv(const uint8_t *w,int len){uint64_t k=0; for(int i=0;i<len;i++) k|=(uint64_t)w[i]<<(4*i); return k;}
static inline uint64_t hsh(uint64_t k){ k^=k>>31; k*=0x9E3779B97F4A7C15ULL; k^=k>>29; return k; }
static void bt_add(uint64_t k){ k+=1; uint64_t h=hsh(k); for(;;){ h&=btmask; if(bt[h]==k) return; if(!bt[h]){bt[h]=k; return;} h++; } }
static inline int bt_has(uint64_t k){ k+=1; uint64_t h=hsh(k); for(;;){ h&=btmask; if(bt[h]==k) return 1; if(!bt[h]) return 0; h++; } }
static void load_bad(const char *fn){
    FILE *f=fopen(fn,"r"); if(!f){perror(fn); exit(1);}
    char line[512]; long cap=1024; bad=malloc(cap*16);
    while(fgets(line,sizeof line,f)){
        int v[16], c=0; char *p=line; int x, off;
        while(c<16 && sscanf(p,"%d%n",&x,&off)==1){ v[c++]=x; p+=off; }
        if(c==0) continue;
        if(bn<0) bn=c; else if(c!=bn){fprintf(stderr,"bad file inconsistent\n"); exit(1);}
        if(nbad==cap){cap*=2; bad=realloc(bad,cap*16);}
        for(int i=0;i<c;i++) bad[nbad][i]=v[i];
        nbad++;
    }
    fclose(f);
    uint64_t s=1; while(s<4*(uint64_t)nbad+16) s<<=1; bt=calloc(s,8); btmask=s-1;
    for(long i=0;i<nbad;i++){ uint8_t *q=bad[i]; uint8_t r[16];
        if(q[0]<q[bn-1]) bt_add(packv(q,bn)); else { for(int t=0;t<bn;t++) r[t]=q[bn-1-t]; bt_add(packv(r,bn)); } }
}
static inline int is_bad_rel(const uint8_t *s){ // s: C-relative ordering
    if(s[0]<s[n-1]) return bt_has(packv(s,n));
    uint8_t r[16]; for(int i=0;i<n;i++) r[i]=s[n-1-i]; return bt_has(packv(r,n));
}
// ---------- graph ----------
static int parse_g6(const char *s){
    if(s[0]<63) return 0; n=s[0]-63; if(n<1||n>16) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1; int need=(n*(n-1)/2+5)/6; if((int)strlen(p)<need) return 0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    return 1;
}
static int mindeg(void){ int d=99; for(int i=0;i<n;i++){int c=__builtin_popcount(adj[i]); if(c<d)d=c;} return d; }
static uint16_t R[1<<16];
static int ham_cycle(uint8_t *cyc){ // paths from vertex 0; R[mask] = set of possible end vertices
    uint32_t F=(1u<<n)-1; memset(R,0,sizeof(uint16_t)*(F+1)); R[1]=1;
    for(uint32_t m=1;m<=F;m+=2){ uint16_t e=R[m]; if(!e) continue;
        uint32_t out=F&~m; while(out){ int u=__builtin_ctz(out); out&=out-1; if(adj[u]&e) R[m|1u<<u]|=1u<<u; } }
    uint16_t ends=R[F]&adj[0]&~1u; if(!ends) return 0;
    int v=__builtin_ctz(ends); uint32_t m=F;
    for(int pos=n-1;pos>=1;pos--){ cyc[pos]=v; uint32_t pm=m&~(1u<<v); uint16_t cand=R[pm]&adj[v];
        if(pos==1){ cyc[0]=0; break; } cand&=~1u; int u=__builtin_ctz(cand); m=pm; v=u; }
    cyc[0]=0; return 1;
}
// ---------- spanning P_n^2 test (Kazazi: P_n^2 is forcing) with node limit ----------
static long sq_nodes, sq_limit=4000;
static int sq_dfs(uint8_t *w,int len,uint32_t used){
    if(len==n) return 1; if(++sq_nodes>sq_limit) return 0;
    uint32_t F=(1u<<n)-1, cand;
    if(len==0) cand=F; else if(len==1) cand=adj[w[0]]&~used; else cand=adj[w[len-1]]&adj[w[len-2]]&~used;
    while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; w[len]=v; if(sq_dfs(w,len+1,used|1u<<v)) return 1; if(sq_nodes>sq_limit) return 0; }
    return 0;
}
static int has_square(void){ uint8_t w[16]; sq_nodes=0; return sq_dfs(w,0,0); }
// ---------- full exact machinery (ranking) ----------
static uint64_t *g; static size_t gcap=0; static uint64_t startoff[17];
static uint8_t *bm; static size_t bmcap=0; static uint64_t *queue; static size_t qcap=0;
static uint64_t build_g(void){
    uint32_t F=(1u<<n)-1; size_t need=(size_t)(F+1)*n;
    if(need>gcap){ free(g); g=malloc(need*8); if(!g){fprintf(stderr,"oom g\n"); exit(1);} gcap=need; }
    for(int v=0;v<n;v++) g[(size_t)F*n+v]=1;
    for(int64_t m=(int64_t)F-1;m>=1;m--){ uint64_t *row=g+(size_t)m*n; uint32_t mm=(uint32_t)m;
        for(int v=0;v<n;v++){ if(!((mm>>v)&1)){row[v]=0; continue;} uint32_t c=adj[v]&~mm; uint64_t s=0;
            while(c){int u=__builtin_ctz(c); c&=c-1; s+=g[(size_t)(mm|1u<<u)*n+u];} row[v]=s; } }
    uint64_t D=0; startoff[0]=0; for(int v=0;v<n;v++){ D+=g[(size_t)(1u<<v)*n+v]; startoff[v+1]=D; } return D;
}
static inline uint64_t rank_dir(const uint8_t *w){ uint64_t r=startoff[w[0]]; uint32_t mask=1u<<w[0];
    for(int i=0;i<n-1;i++){ uint32_t c=adj[w[i]]&~mask&((1u<<w[i+1])-1);
        while(c){int u=__builtin_ctz(c); c&=c-1; r+=g[(size_t)(mask|1u<<u)*n+u];} mask|=1u<<w[i+1]; } return r; }
static void unrank_dir(uint64_t r,uint8_t *w){ int v=0; while(startoff[v+1]<=r) v++; r-=startoff[v]; w[0]=v; uint32_t mask=1u<<v;
    for(int i=0;i<n-1;i++){ uint32_t c=adj[w[i]]&~mask; for(;;){ int u=__builtin_ctz(c); c&=c-1; uint64_t x=g[(size_t)(mask|1u<<u)*n+u];
            if(r<x){ w[i+1]=u; mask|=1u<<u; break; } r-=x; } } }
static inline void unpackw(uint64_t k,uint8_t *w){for(int i=0;i<n;i++) w[i]=(k>>(4*i))&15;}
static inline int tas(uint64_t r){ uint8_t b=1u<<(r&7); if(bm[r>>3]&b) return 0; bm[r>>3]|=b; return 1; }
// neighbours of path w (canonicalised) -> out[], returns count
static int moves(const uint8_t *w,uint8_t out[][16]){
    int pos[16]; for(int i=0;i<n;i++) pos[w[i]]=i; int cnt=0;
    uint32_t c=adj[w[0]];
    while(c){ int u=__builtin_ctz(c); c&=c-1; int k=pos[u]; if(k<2) continue; uint8_t *x=out[cnt++];
        for(int i=0;i<k;i++) x[i]=w[k-1-i]; memcpy(x+k,w+k,n-k); }
    c=adj[w[n-1]];
    while(c){ int u=__builtin_ctz(c); c&=c-1; int k=pos[u]; if(k>n-3) continue; uint8_t *x=out[cnt++];
        memcpy(x,w,k+1); for(int i=k+1;i<n;i++) x[i]=w[n-1-(i-k-1)]; }
    for(int j=0;j<cnt;j++){ uint8_t *x=out[j]; if(x[0]>x[n-1]){ uint8_t y[16]; for(int i=0;i<n;i++) y[i]=x[n-1-i]; memcpy(x,y,n);} }
    return cnt;
}
static uint64_t bfs_full(const uint8_t *s0){
    uint8_t w[16]; uint8_t nb[40][16]; uint64_t h=0,t=0; uint8_t s[16]; memcpy(s,s0,n);
    if(s[0]>s[n-1]) for(int i=0;i<n;i++) s[i]=s0[n-1-i];
    if(!tas(rank_dir(s))) return 0; queue[t++]=packv(s,n);
    while(h<t){ unpackw(queue[h++],w); int c=moves(w,nb); for(int j=0;j<c;j++) if(tas(rank_dir(nb[j]))) queue[t++]=packv(nb[j],n); }
    return t;
}
static void prep_full(uint64_t D){ uint64_t P=D/2; size_t bytes=(D+7)/8;
    if(bytes>bmcap){ free(bm); bm=malloc(bytes); if(!bm){fprintf(stderr,"oom bm\n"); exit(1);} bmcap=bytes; } memset(bm,0,bytes);
    if(P+1>qcap){ free(queue); qcap=P+1; queue=malloc(qcap*8); if(!queue){fprintf(stderr,"oom q\n"); exit(1);} } }
static int cmpd(const void*a,const void*b){uint64_t x=*(const uint64_t*)a,y=*(const uint64_t*)b; return x<y?1:(x>y?-1:0);}
static int print_components(const char *g6,int d,uint64_t D){
    prep_full(D); uint64_t P=D/2, done=0; uint64_t *cs=NULL; int nc=0,cc=0;
    for(uint64_t r=0;r<D && done<P;r++){ if(bm[r>>3]&(1u<<(r&7))) continue; uint8_t w[16]; unrank_dir(r,w); if(w[0]>w[n-1]) continue;
        uint64_t s=bfs_full(w); done+=s; if(nc==cc){cc=cc?2*cc:64; cs=realloc(cs,cc*8);} cs[nc++]=s; }
    qsort(cs,nc,8,cmpd);
    printf("%s n=%d delta=%d hp=%llu %s comps=%d sizes:",g6,n,d,(unsigned long long)P,nc>1?"DISC":"FALSEALARM",nc);
    int lim=nc<100?nc:100; for(int i=0;i<lim;i++) printf(" %llu",(unsigned long long)cs[i]); if(nc>lim) printf(" ..."); printf("\n");
    free(cs); return nc;
}
// ---------- local BFS within bad set ----------
#define LH (1<<14)
static uint64_t lt[LH]; static uint64_t lq[LH]; static uint32_t lused[LH]; static int nlused=0;
static int lh_add(uint64_t k){ k+=1; uint64_t h=hsh(k); for(;;){ h&=LH-1; if(lt[h]==k) return 0; if(!lt[h]){lt[h]=k; lused[nlused++]=(uint32_t)h; return 1;} h++; } }
static void lh_clear(void){ for(int i=0;i<nlused;i++) lt[lused[i]]=0; nlused=0; }
static uint8_t posC[16];
// returns 1 if path w (graph labels) is joined to a path outside B_C, 0 if its component lies inside B_C
static int escapes(const uint8_t *w0){
    lh_clear(); int h=0,t=0; uint8_t w[16], nb[40][16], rel[16];
    lh_add(packv(w0,n)); lq[t++]=packv(w0,n);
    while(h<t){ unpackw(lq[h++],w); int c=moves(w,nb);
        for(int j=0;j<c;j++){ for(int i=0;i<n;i++) rel[i]=posC[nb[j][i]];
            if(!is_bad_rel(rel)) return 1;
            uint64_t k=packv(nb[j],n); if(lh_add(k)){ if(t>=LH-1){ fprintf(stderr,"local overflow\n"); return -1; } lq[t++]=k; } } }
    return 0;
}

int main(int argc,char**argv){
    const char *bfile=NULL; int dex=-1,dmin=-1,all=0,usesq=0; int opt; long sqhit=0;
    while((opt=getopt(argc,argv,"b:e:d:asL:"))!=-1){ if(opt=='b') bfile=optarg; else if(opt=='e') dex=atoi(optarg);
        else if(opt=='s') usesq=1; else if(opt=='L') sq_limit=atol(optarg);
        else if(opt=='d') dmin=atoi(optarg); else if(opt=='a') all=1; }
    if(bfile) load_bad(bfile);
    char line[4096]; long rd=0, proc=0, ham=0, nonham=0, nohp=0, disc=0, badpaths=0, overflow=0;
    while(fgets(line,sizeof line,stdin)){
        line[strcspn(line,"\r\n")]=0; if(!line[0]) continue; char *sp=strchr(line,' '); if(sp) *sp=0;
        if(!parse_g6(line)){fprintf(stderr,"bad g6 %s\n",line); continue;} rd++;
        int d=mindeg(); if(dex>=0&&d!=dex) continue; if(dmin>=0&&d<dmin) continue; proc++;
        uint8_t cyc[16];
        if(usesq && n>=4 && has_square()){ sqhit++; if(all) printf("%s n=%d delta=%d SQ conn\n",line,n,d); continue; }
        if(n>=3 && ham_cycle(cyc)){
            ham++;
            if(bn>=0 && bn!=n){fprintf(stderr,"bad-set size mismatch (bad file for n=%d, graph n=%d)\n",bn,n); exit(1);}
            if(bn<0 && n>=10){fprintf(stderr,"need -b for n>=10\n"); exit(1);}
            for(int i=0;i<n;i++) posC[cyc[i]]=i;
            int isdisc=0;
            for(long b=0;b<nbad && !isdisc;b++){ uint8_t *q=bad[b]; uint8_t pi[16]; int ok=1;
                pi[0]=cyc[q[0]]; for(int i=1;i<n;i++){ pi[i]=cyc[q[i]]; if(!((adj[pi[i-1]]>>pi[i])&1)){ok=0;break;} }
                if(!ok) continue; badpaths++;
                int e=escapes(pi); if(e<0){ overflow++; e=0; }
                if(!e) isdisc=1; }
            if(isdisc){ uint64_t D=build_g(); if(print_components(line,d,D)>1) disc++; }
            else if(all) printf("%s n=%d delta=%d HAM conn\n",line,n,d);
        } else {
            uint64_t D=build_g(); if(D==0){ nohp++; if(all) printf("%s n=%d delta=%d NOHP\n",line,n,d); continue; }
            nonham++; prep_full(D); uint8_t w[16]; unrank_dir(0,w); uint64_t r=bfs_full(w);
            if(r!=D/2){ if(print_components(line,d,D)>1) disc++; }
            else if(all) printf("%s n=%d delta=%d NONHAM conn hp=%llu\n",line,n,d,(unsigned long long)(D/2));
        }
        fflush(stdout);
    }
    fprintf(stderr,"SUMMARY read=%ld processed=%ld square=%ld hamiltonian=%ld nonham_withHP=%ld noHP=%ld disc=%ld badpaths_checked=%ld overflow=%ld\n",
        rd,proc,sqhit,ham,nonham,nohp,disc,badpaths,overflow);
    return 0;
}
