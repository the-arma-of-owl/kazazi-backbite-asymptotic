// minbreak.c -- for a graph F (n<=16), anchored Hamiltonian paths X, X' (ending at the same b),
// compute kappa = min number of distinct X-edges that must be broken along an R_b(F)-walk
// X -> X' (front backbites only).  For s = d(X,X'), d+1, ...: for every set C of s edges of X
// containing E(X)\E(X'), restrict to paths containing E(X)\C (block arrangements of the s+1 runs of
// X with the last run fixed at the end, forward) and BFS.  Own code.
// input lines: n  edges-as-adjacency-bitmasks(n ints)  X(n ints)  X'(n ints)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 16
static int n; static unsigned adj[MAXN]; static int X[MAXN], Xp[MAXN];
#define E(a,b) ((adj[a]>>(b))&1)
// block arrangement: list of (block id, dir)
static int nb; static int bst[MAXN+1], ben[MAXN+1]; // block t = X[bst..ben-1]
static int bfirst(int t,int d){return d>0?X[bst[t]]:X[ben[t]-1];}
static int blast(int t,int d){return d>0?X[ben[t]-1]:X[bst[t]];}
// encode arrangement as array of signed ints: t+1 or -(t+1)
#define MAXA 2000000
static int (*arrs)[MAXN]; static int na;
static int cur[MAXN]; static int used[MAXN];
static void gen(int pos){ // fill positions 0..nb-2 (last block fixed)
  if(na>=MAXA)return;
  if(pos==nb-1){ // check junction to last block
    int sp=cur[pos-1]; int t=abs(sp)-1, d=sp>0?1:-1; if(pos>0 && !E(blast(t,d),bfirst(nb-1,1)))return;
    cur[nb-1]=nb; memcpy(arrs[na++],cur,sizeof cur); return; }
  for(int t=0;t<nb-1;t++){ if(used[t])continue; for(int d=1;d>=-1;d-=2){ if(d<0 && ben[t]-bst[t]==1)continue;
      if(pos>0){int sp=cur[pos-1]; int t0=abs(sp)-1,d0=sp>0?1:-1; if(!E(blast(t0,d0),bfirst(t,d)))continue;}
      used[t]=1; cur[pos]=d>0?t+1:-(t+1); gen(pos+1); used[t]=0; } }
}
static void expand(const int*a,int*w){int k=0; for(int i=0;i<nb;i++){int t=abs(a[i])-1; if(a[i]>0) for(int x=bst[t];x<ben[t];x++) w[k++]=X[x]; else for(int x=ben[t]-1;x>=bst[t];x--) w[k++]=X[x];}}
static int cmpa(const void*p,const void*q){return memcmp(p,q,sizeof(int)*MAXN);}
static int finda(const int*a){int lo=0,hi=na;while(lo<hi){int m=(lo+hi)/2;int c=memcmp(arrs[m],a,sizeof(int)*MAXN);if(c<0)lo=m+1;else hi=m;}return (lo<na&&!memcmp(arrs[lo],a,sizeof(int)*MAXN))?lo:-1;}
// convert vertex sequence to arrangement (if it respects blocks)
static int blk_of[MAXN], idx_in[MAXN];
static int to_arr(const int*w,int*a){ memset(a,0,sizeof(int)*MAXN); int k=0,i=0; while(i<n){ int v=w[i]; int t=blk_of[v]; int L=ben[t]-bst[t];
    if(L==1){a[k++]=t+1;i++;continue;}
    if(X[bst[t]]==v){ for(int x=0;x<L;x++) if(w[i+x]!=X[bst[t]+x]) return 0; a[k++]=t+1; }
    else if(X[ben[t]-1]==v){ for(int x=0;x<L;x++) if(w[i+x]!=X[ben[t]-1-x]) return 0; a[k++]=-(t+1); }
    else return 0; i+=L; }
  return k==nb; }
static int bfs_ok(void){
  na=0; memset(used,0,sizeof used); memset(cur,0,sizeof cur); gen(0);
  qsort(arrs,na,sizeof(int)*MAXN,cmpa);
  int ax[MAXN],axp[MAXN]; if(!to_arr(X,ax)||!to_arr(Xp,axp)) return 0;
  int sx=finda(ax), sp=finda(axp); if(sx<0||sp<0) return 0;
  static int*vis=0,*q=0; vis=realloc(vis,na*sizeof(int)); q=realloc(q,na*sizeof(int)); memset(vis,0,na*sizeof(int));
  static int*par=0; par=realloc(par,na*sizeof(int));
  int h=0,t=0; q[t++]=sx; vis[sx]=1; par[sx]=-1;
  while(h<t){ int u=q[h++]; if(u==sp){ if(getenv("SHOWWALK")){ int ch[4096],L=0; for(int x=u;x>=0;x=par[x]) ch[L++]=x; printf("WALK len=%d\n",L-1); for(int y=L-1;y>=0;y--){int w[MAXN]; expand(arrs[ch[y]],w); printf("   "); for(int z=0;z<n;z++)printf("%d ",w[z]); printf("\n");} } return 1; } int w[MAXN],z[MAXN],a[MAXN]; expand(arrs[u],w); int f=w[0];
    for(int k=3;k<=n;k++){ if(!E(f,w[k-1]))continue; for(int x=0;x<k-1;x++)z[x]=w[k-2-x]; for(int x=k-1;x<n;x++)z[x]=w[x];
      if(!to_arr(z,a))continue; int id=finda(a); if(id<0)continue; if(!vis[id]){vis[id]=1;par[id]=u;q[t++]=id;} } }
  return 0; }
int main(int argc,char**argv){
  int smax = argc>1? atoi(argv[1]) : 7;
  arrs = malloc(sizeof(int[MAXN])*(size_t)MAXA);
  while(scanf("%d",&n)==1){ for(int i=0;i<n;i++)scanf("%u",&adj[i]); for(int i=0;i<n;i++)scanf("%d",&X[i]); for(int i=0;i<n;i++)scanf("%d",&Xp[i]);
    // edges of X not in X'
    int brk[MAXN],nbk=0, inXp[MAXN][MAXN]; memset(inXp,0,sizeof inXp);
    for(int i=0;i+1<n;i++){inXp[Xp[i]][Xp[i+1]]=inXp[Xp[i+1]][Xp[i]]=1;}
    int must[MAXN]; memset(must,0,sizeof must);
    for(int i=0;i+1<n;i++) if(!inXp[X[i]][X[i+1]]) {must[i]=1; nbk++;}
    int found=-1;
    for(int s=nbk;s<=smax && found<0;s++){
      // choose s-nbk extra cut positions among positions i (edge X[i]X[i+1]) with !must[i]
      int pos[MAXN],np2=0; for(int i=0;i+1<n;i++) if(!must[i]) pos[np2++]=i;
      int extra=s-nbk; if(extra>np2) break;
      int c[MAXN]; for(int i=0;i<extra;i++)c[i]=i;
      while(1){
        int cut[MAXN]; memset(cut,0,sizeof cut); for(int i=0;i+1<n;i++) cut[i]=must[i]; for(int i=0;i<extra;i++) cut[pos[c[i]]]=1;
        nb=0; bst[0]=0; for(int i=0;i+1<n;i++){ if(cut[i]){ ben[nb]=i+1; nb++; bst[nb]=i+1; } } ben[nb]=n; nb++;
        for(int t=0;t<nb;t++) for(int x=bst[t];x<ben[t];x++){blk_of[X[x]]=t;}
        if(bfs_ok()){found=s; if(getenv("SHOWWALK")){printf("CUTS:"); for(int i=0;i+1<n;i++) if(cut[i]) printf(" (%d,%d)%s",X[i],X[i+1],must[i]?"*":""); printf("\n");} break;}
        // next combination
        int i=extra-1; while(i>=0 && c[i]==np2-extra+i) i--; if(i<0)break; c[i]++; for(int j=i+1;j<extra;j++)c[j]=c[j-1]+1;
      }
    }
    printf("kappa=%d (d=%d)\n",found,nbk); fflush(stdout);
  }
  return 0; }
