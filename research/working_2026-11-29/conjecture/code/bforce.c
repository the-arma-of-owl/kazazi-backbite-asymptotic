// bforce.c — fixed-endpoint forcing test for a skeleton J (graph6 on stdin, one line).
// For each vertex b: do all orderings of V(J) ending at b reach ONE fixed J-Ham path P0
// ending at b, using only front backbites that add an edge of J (b stays at the end)?
// Backward BFS from P0: predecessors of S=s1..sn are rev(s1..s_{k-1}) s_k..s_n for 3<=k<=n
// with s_{k-1}s_k in J.  If all (n-1)! orderings are reached, b is "good":
// then for every G containing J spanning with b->b, R_b(G) is connected.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n,m; static unsigned adj[16]; static uint64_t fact[16];
static int lab[16], inv[16]; // lab: label 0..m-1 -> vertex
static uint32_t rankp(const int *p){ // p[0..m-1] labels
  unsigned used=0; uint64_t r=0; for(int i=0;i<m;i++){int x=p[i]; int c=x-__builtin_popcount(used&((1u<<x)-1)); r+= (uint64_t)c*fact[m-1-i]; used|=1u<<x;} return (uint32_t)r;}
static void unrankp(uint32_t r,int *p){unsigned used=0; for(int i=0;i<m;i++){uint64_t f=fact[m-1-i]; int c=r/f; r%=f; int x=0; for(;;x++){ if(used>>x&1)continue; if(c==0)break; c--; } p[i]=x; used|=1u<<x;}}
static int path[16]; static int found;
static void dfs(int d,unsigned used){ if(found)return; if(d==n){found=1;return;} unsigned c=adj[path[d-1]]&~used; while(c&&!found){int w=__builtin_ctz(c);c&=c-1;path[d]=w;dfs(d+1,used|1u<<w);} }
int main(int argc,char**argv){
  char line[256]; if(!fgets(line,sizeof line,stdin))return 1; line[strcspn(line,"\r\n")]=0;
  const unsigned char*p=(const unsigned char*)line; n=p[0]-63; m=n-1; p++; int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63; if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++;}
  fact[0]=1; for(int i=1;i<16;i++)fact[i]=fact[i-1]*i;
  int bonly=-1; if(argc>1)bonly=atoi(argv[1]);
  uint64_t N=fact[m]; uint8_t*vis=malloc(N/8+1); uint32_t*q=malloc(N*4);
  int good=0;
  for(int b=0;b<n;b++){ if(bonly>=0&&b!=bonly)continue;
    int t=0; for(int v=0;v<n;v++) if(v!=b){lab[t]=v;inv[v]=t;t++;} inv[b]=-1;
    // J-Ham path ending at b: dfs from b, then reverse
    found=0; path[0]=b; dfs(1,1u<<b);
    if(!found){printf("b=%d: no J-Ham path ending at b\n",b); continue;}
    int s[16]; for(int i=0;i<m;i++) s[i]=inv[path[n-1-i]];
    memset(vis,0,N/8+1); size_t h=0,tl=0; uint32_t r0=rankp(s); vis[r0>>3]|=1<<(r0&7); q[tl++]=r0;
    int x[16],y[16];
    while(h<tl){ uint32_t r=q[h++]; unrankp(r,x);
      // positions 0..m-1 hold labels; position m is b. 1-indexed k from 3..n => 0-indexed j=k-1 from 2..m ; edge (j-1,j)
      for(int j=2;j<=m;j++){ int u=lab[x[j-1]]; int w=(j==m)?b:lab[x[j]]; if(!((adj[u]>>w)&1))continue;
        for(int i=0;i<j;i++)y[i]=x[j-1-i]; for(int i=j;i<m;i++)y[i]=x[i];
        uint32_t rr=rankp(y); if(!(vis[rr>>3]>>(rr&7)&1)){vis[rr>>3]|=1<<(rr&7); q[tl++]=rr;} }
    }
    int ok=(tl==N); good+=ok;
    printf("b=%d reached=%zu/%llu %s",b,tl,(unsigned long long)N,ok?"GOOD":"BAD");
    if(!ok){ // print an unreached ordering
      for(uint64_t r=0;r<N;r++) if(!(vis[r>>3]>>(r&7)&1)){unrankp(r,x); printf(" unreached:"); for(int i=0;i<m;i++)printf(" %d",lab[x[i]]); printf(" %d",b); break;} }
    printf("\n"); fflush(stdout);
  }
  printf("SUMMARY %s good=%d/%d\n",line,good,n); return 0; }
