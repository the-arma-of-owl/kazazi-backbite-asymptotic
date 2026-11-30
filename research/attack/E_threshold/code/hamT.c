// hamT.c -- C version of hamT.py: exact maximum minimum degree of a HAMILTONIAN graph on n vertices
// whose backbite graph R(G) is disconnected.  See hamT.py for the argument:
//  C=(0..n-1) a Ham cycle of G; a component T avoiding the C-paths is a subset of B (bad orderings of
//  C_n, from cbad.c).  Required edges R(T) = E(C) u edges of paths of T; forbidden F(T) = edges of
//  moves from T leaving T.  Valid iff disjoint; then K_n - F(T) is the densest graph; delta = n-1-Delta(F).
// Decision procedure for each d (exact branch and bound, see decide()); seeds = dihedral orbit reps.
// Usage: hamT n badfile [dmax]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static int n, NE; static int eid[16][16]; static int eu[128], ev[128];
static u128 vmask[16];
static int N; static uint8_t (*B)[16];
static u128 *pathE; static int *mvE, *mvJ; static int NM; // per ordering NM moves
// hash
static uint64_t *hk; static int *hv; static uint64_t hmask;
static uint64_t key(const uint8_t *p){ uint64_t k=0; for(int i=0;i<n;i++) k|=(uint64_t)p[i]<<(4*i); return k+1; }
static uint64_t hh(uint64_t k){ k^=k>>31; k*=0x9E3779B97F4A7C15ULL; k^=k>>29; return k; }
static void hput(const uint8_t *p,int v){ uint64_t k=key(p), h=hh(k); for(;;){ h&=hmask; if(!hk[h]){hk[h]=k; hv[h]=v; return;} if(hk[h]==k) return; h++; } }
static int hget(const uint8_t *p){ uint64_t k=key(p), h=hh(k); for(;;){ h&=hmask; if(!hk[h]) return -1; if(hk[h]==k) return hv[h]; h++; } }
static int lookup(const uint8_t *q){ uint8_t r[16]; if(q[0]<q[n-1]) return hget(q); for(int i=0;i<n;i++) r[i]=q[n-1-i]; return hget(r); }
static inline int popc(u128 x){ return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64)); }
// state
static uint8_t *inT; static int *Tl; static int Tn; static long nodes;
static int add_T(int j){ if(inT[j]) return 0; inT[j]=1; Tl[Tn++]=j; return 1; }
static void undo_T(int to){ while(Tn>to){ inT[Tl[--Tn]]=0; } }
// close T under moves via edges in *R; returns 0 if infeasible
static int close(u128 *R){
    int changed=1;
    while(changed){ changed=0;
        for(int a=0;a<Tn;a++){ int i=Tl[a];
            for(int m=0;m<NM;m++){ int e=mvE[i*NM+m]; if(!((*R>>e)&1)) continue; int j=mvJ[i*NM+m];
                if(j<0) return 0; if(add_T(j)){ *R|=pathE[j]; changed=1; } } } }
    return 1;
}
static u128 forb(void){ u128 F=0; for(int a=0;a<Tn;a++){ int i=Tl[a]; for(int m=0;m<NM;m++){ int j=mvJ[i*NM+m]; if(j<0||!inT[j]) F|=(u128)1<<mvE[i*NM+m]; } } return F; }
static u128 bestF; static int bestTn; static int *bestT;
static int decide(u128 R,u128 X,int d){
    nodes++;
    u128 F=forb(); int lim=n-1-d; int D=-1,v=0;
    for(int u=0;u<n;u++){ int c=popc(F&vmask[u]); if(c>D){D=c;v=u;} }
    if(D<=lim){ bestF=F; bestTn=Tn; memcpy(bestT,Tl,Tn*sizeof(int)); return 1; }
    int k=D-lim; int cand[16], nc=0;
    for(int e=0;e<NE;e++) if(((F&vmask[v])>>e)&1 && !((X>>e)&1)) cand[nc++]=e;
    if(nc<k) return 0;
    u128 Xi=X;
    for(int c=0;c<nc;c++){
        int e=cand[c]; int save=Tn; u128 R2=R|((u128)1<<e); int ok=1;
        int lim2=Tn;
        for(int a=0;a<lim2 && ok;a++){ int i=Tl[a]; for(int m=0;m<NM;m++) if(mvE[i*NM+m]==e){ int j=mvJ[i*NM+m]; if(j<0){ok=0;break;} if(add_T(j)) R2|=pathE[j]; } }
        if(ok && !(R2&Xi) && close(&R2) && !(R2&Xi)){ if(decide(R2,Xi,d)) return 1; }
        undo_T(save);
        Xi|=(u128)1<<e;
        int rem=0; for(int c2=c+1;c2<nc;c2++) if(!((Xi>>cand[c2])&1)) rem++;
        if(rem<k) break;
    }
    return 0;
}
int main(int argc,char**argv){
    if(argc<3){fprintf(stderr,"usage: hamT n badfile [dmax]\n"); return 1;}
    n=atoi(argv[1]); int dmax=argc>3?atoi(argv[3]):n-1;
    NE=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ eid[i][j]=eid[j][i]=NE; eu[NE]=i; ev[NE]=j; NE++; }
    for(int v=0;v<n;v++){ vmask[v]=0; for(int u=0;u<n;u++) if(u!=v) vmask[v]|=(u128)1<<eid[u][v]; }
    FILE*f=fopen(argv[2],"r"); int cap=1024; B=malloc(cap*16); N=0; int x;
    while(1){ int c=0; uint8_t p[16]; for(c=0;c<n;c++){ if(fscanf(f,"%d",&x)!=1) break; p[c]=x; } if(c<n) break;
        if(N==cap){cap*=2; B=realloc(B,cap*16);} memcpy(B[N++],p,16); }
    fclose(f);
    uint64_t hs=1; while(hs<4*(uint64_t)N+16) hs<<=1; hk=calloc(hs,8); hv=calloc(hs,4); hmask=hs-1;
    for(int i=0;i<N;i++) hput(B[i],i);
    NM=2*(n-2); pathE=malloc(N*sizeof(u128)); mvE=malloc((size_t)N*NM*4); mvJ=malloc((size_t)N*NM*4);
    u128 Cedges=0; for(int i=0;i<n;i++) Cedges|=(u128)1<<eid[i][(i+1)%n];
    for(int i=0;i<N;i++){ uint8_t *p=B[i]; u128 E=0; for(int t=0;t<n-1;t++) E|=(u128)1<<eid[p[t]][p[t+1]]; pathE[i]=E;
        int m=0; uint8_t q[16];
        for(int k=2;k<=n-1;k++){ for(int t=0;t<k;t++) q[t]=p[k-1-t]; memcpy(q+k,p+k,n-k); mvE[i*NM+m]=eid[p[0]][p[k]]; mvJ[i*NM+m]=lookup(q); m++; }
        for(int k=0;k<=n-3;k++){ memcpy(q,p,k+1); for(int t=k+1;t<n;t++) q[t]=p[n-1-(t-k-1)]; mvE[i*NM+m]=eid[p[n-1]][p[k]]; mvJ[i*NM+m]=lookup(q); m++; }
    }
    // seeds: dihedral orbit representatives (min canonical key)
    uint8_t *isrep=calloc(N,1); int nrep=0;
    for(int i=0;i<N;i++){ uint64_t best=UINT64_MAX; int bi=-1;
        for(int a=-1;a<=1;a+=2) for(int b=0;b<n;b++){ uint8_t q[16]; for(int t=0;t<n;t++) q[t]=(uint8_t)(((a*B[i][t]+b)%n+n)%n);
            int j=lookup(q); if(j<0){fprintf(stderr,"B not dihedral-closed!\n"); return 1;} uint64_t k=key(B[j]); if(k<best){best=k; bi=j;} }
        if(bi==i){ isrep[i]=1; nrep++; } }
    printf("n=%d |B|=%d orbit reps=%d\n",n,N,nrep); fflush(stdout);
    inT=calloc(N,1); Tl=malloc(N*sizeof(int)); bestT=malloc(N*sizeof(int)); Tn=0;
    int bestd=0;
    for(int d=1;d<=dmax;d++){
        int found=0; nodes=0;
        for(int i=0;i<N && !found;i++){ if(!isrep[i]) continue;
            undo_T(0); add_T(i); u128 R=Cedges|pathE[i];
            if(!close(&R)) continue;
            if(decide(R,0,d)) found=1; }
        printf("d=%d: %s (nodes %ld)\n",d,found?"FOUND":"none",nodes); fflush(stdout);
        if(!found) break; bestd=d;
        if(found){ printf("  example: |T|=%d forbidden edges:",bestTn); for(int e=0;e<NE;e++) if((bestF>>e)&1) printf(" %d-%d",eu[e],ev[e]); printf("\n");
            printf("  T:"); for(int a=0;a<bestTn && a<6;a++){ printf(" ["); for(int t=0;t<n;t++) printf("%d%s",B[bestT[a]][t],t<n-1?" ":""); printf("]"); } printf("%s\n",bestTn>6?" ...":""); }
    }
    printf("RESULT n=%d max delta (Hamiltonian, disconnected R) = %d\n",n,bestd);
    return 0;
}
