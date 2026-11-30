// rdist.c -- control: unanchored R(G).  Max R-distance between Hamiltonian paths at edge
// distance exactly 2 (paths up to reversal).  Own code.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXN 16
static int n; static unsigned adj[MAXN];
#define E(a,b) ((adj[a]>>(b))&1)
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>MAXN)return -1;n=nn;memset(adj,0,sizeof adj);p++;int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;}k++;}return n;}
static u64*paths; static size_t np,cap; static int tmp[MAXN];
static u64 enc(const int*w){u64 c=0;for(int i=0;i<n;i++)c|=(u64)w[i]<<(4*i);return c;}
static u64 canon(const int*w){int r[MAXN];if(w[0]<w[n-1])return enc(w);for(int i=0;i<n;i++)r[i]=w[n-1-i];return enc(r);}
static void push(void){ if(tmp[0]>tmp[n-1])return; u64 c=enc(tmp); if(np==cap){cap=cap?cap*2:1<<16;paths=realloc(paths,cap*8);} paths[np++]=c;}
static void dfs(int d,unsigned used){ if(d==n){push();return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|1u<<w);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
static void dec(u64 c,int*w){for(int i=0;i<n;i++)w[i]=(c>>(4*i))&15;}
static int*dist; static uint32_t*queue;
int main(){
  char line[256]; int gmax=0; long graphs=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    np=0; for(int s=0;s<n;s++){tmp[0]=s; dfs(1,1u<<s);} qsort(paths,np,8,cmpu);
    dist=realloc(dist,np*sizeof(int)); queue=realloc(queue,np*4);
    int gm=0; int w[MAXN],z[MAXN];
    for(size_t s=0;s<np;s++){ dec(paths[s],w);
      static long tgt[8192]; int nt=0;
      // 3 blocks A=w[0..i-1], B=w[i..j-1], C=w[j..]; all signed perms of 3 blocks
      int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
      for(int i=1;i<n-1;i++)for(int j=i+1;j<n;j++){ int st[3]={0,i,j}, en[3]={i,j,n};
        for(int p=0;p<6;p++)for(int sg=0;sg<8;sg++){ int t=0;
          for(int q=0;q<3;q++){int bl=perm[p][q]; int rev=(sg>>q)&1; if(!rev)for(int x=st[bl];x<en[bl];x++)z[t++]=w[x]; else for(int x=en[bl]-1;x>=st[bl];x--)z[t++]=w[x];}
          int ok=1; for(int x=0;x+1<n;x++) if(!E(z[x],z[x+1])){ok=0;break;} if(!ok)continue;
          int cnt=0; for(int x=0;x+1<n;x++){ int a=w[x],bb=w[x+1],f=0; for(int y=0;y+1<n;y++){ if((z[y]==a&&z[y+1]==bb)||(z[y]==bb&&z[y+1]==a)){f=1;break;} } if(!f)cnt++; }
          if(cnt!=2)continue; long id=findc(canon(z)); if(id<0){fprintf(stderr,"BUG\n");exit(2);} if(nt<8192)tgt[nt++]=id; }
      }
      if(!nt)continue;
      for(size_t q=0;q<np;q++)dist[q]=-1; size_t h=0,tl=0; queue[tl++]=s; dist[s]=0; int remaining=nt; int fm=0;
      while(h<tl&&remaining>0){ size_t u=queue[h++]; dec(paths[u],w);
        for(int side=0;side<2;side++){ int ww[MAXN]; for(int x=0;x<n;x++) ww[x]= side? w[n-1-x]:w[x]; int f=ww[0];
          for(int k=3;k<=n;k++){ if(!E(f,ww[k-1]))continue; for(int x=0;x<k-1;x++)z[x]=ww[k-2-x]; for(int x=k-1;x<n;x++)z[x]=ww[x];
            long id=findc(canon(z)); if(id<0){fprintf(stderr,"BUG2\n");exit(2);}
            if(dist[id]<0){dist[id]=dist[u]+1;queue[tl++]=id; for(int q=0;q<nt;q++) if(tgt[q]==id){remaining--; if(dist[id]>fm)fm=dist[id];}}
          } } }
      if(remaining>0)printf("DISC %s\n",line);
      if(fm>gm)gm=fm;
    }
    if(gm>gmax)gmax=gm; printf("%s maxRdist2=%d paths=%zu\n",line,gm,np); fflush(stdout);
  }
  printf("SUMMARY graphs=%ld max=%d\n",graphs,gmax); return 0;}
