// rbdist.c -- for graphs (graph6 on stdin, n<=16) and anchor b, compute the maximum R_b-distance
// between Hamiltonian paths X, X' ending at b with edge distance d(X,X') = 2 (and = 3 with -3).
// Own code.  Paths are encoded back-to-front in nibbles (nibble 0 = b).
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
static void push(void){u64 c=0;for(int i=n-1;i>=0;i--)c=(c<<4)|(u64)tmp[i]; if(np==cap){cap=cap?cap*2:1<<16;paths=realloc(paths,cap*8);} paths[np++]=c;}
static void dfs(int d,unsigned used){ if(d==n){push();return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|1u<<w);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
// front-reading: w[0..n-1], w[n-1]=b.  code nibble i = position n-1-i (q[i]).
static void decode(u64 c,int*w){for(int i=0;i<n;i++){int q=(c>>(4*i))&15; w[n-1-i]=q;}}
static u64 encode(const int*w){u64 c=0;for(int i=0;i<n;i++){c|=(u64)w[n-1-i]<<(4*i);}return c;}
static int*dist; static uint32_t*queue;
static int KMAX=2; static int SUF1=0; static int SAMPLE=1;
int main(int argc,char**argv){
  int onlyb=-1; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-b"))onlyb=atoi(argv[++i]); if(!strcmp(argv[i],"-3"))KMAX=3; if(!strcmp(argv[i],"-s1"))SUF1=1; if(!strcmp(argv[i],"-S"))SAMPLE=atoi(argv[++i]); }
  char line[256]; int gmax=0; long graphs=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue; graphs++;
    int gm=0, gmb=-1;
    for(int b=0;b<n;b++){ if(onlyb>=0&&b!=onlyb)continue;
      np=0; tmp[0]=b; dfs(1,1u<<b); if(np==0)continue; qsort(paths,np,8,cmpu);
      dist=realloc(dist,np*sizeof(int)); queue=realloc(queue,np*4);
      int bmax=0;
      int w[MAXN], z[MAXN];
      for(size_t s=0;s<np;s+=SAMPLE){
        // targets: all paths at edge distance exactly 2 (patterns on 3 blocks, last fixed)
        decode(paths[s],w);
        // collect target ids
        static long tgt[4096]; int nt=0;
        for(int i=1;i<n-1;i++) for(int j=i+1;j<n;j++){ // cut after positions i-1|i and j-1|j (front-reading), blocks A=w[0..i-1],B=w[i..j-1],C=w[j..]
          // patterns: (B,A,C),(A,Br,C),(Ar,Br,C),(B,Ar,C),(Br,A,C)
          for(int pat=0;pat<5;pat++){
            int t=0;
            #define PUSHA(rev) { if(!rev) for(int x=0;x<i;x++) z[t++]=w[x]; else for(int x=i-1;x>=0;x--) z[t++]=w[x]; }
            #define PUSHB(rev) { if(!rev) for(int x=i;x<j;x++) z[t++]=w[x]; else for(int x=j-1;x>=i;x--) z[t++]=w[x]; }
            if(pat==0){PUSHB(0);PUSHA(0);} else if(pat==1){PUSHA(0);PUSHB(1);} else if(pat==2){PUSHA(1);PUSHB(1);} else if(pat==3){PUSHB(0);PUSHA(1);} else {PUSHB(1);PUSHA(0);}
            for(int x=j;x<n;x++) z[t++]=w[x];
            int ok=1; for(int x=0;x+1<n;x++) if(!E(z[x],z[x+1])){ok=0;break;}
            if(!ok)continue;
            // exact edge distance 2: count edges of w not in z
            int cnt=0; for(int x=0;x+1<n;x++){ int a=w[x],bb=w[x+1],found=0; for(int y=0;y+1<n;y++){ if((z[y]==a&&z[y+1]==bb)||(z[y]==bb&&z[y+1]==a)){found=1;break;} } if(!found)cnt++; }
            if(cnt!=2)continue;
            if(SUF1 && z[n-2]==w[n-2]) continue;
            long id=findc(encode(z)); if(id<0){fprintf(stderr,"BUG\n");exit(2);} if(nt<4096)tgt[nt++]=id;
          }
        }
        if(!nt)continue;
        for(size_t q=0;q<np;q++)dist[q]=-1;
        size_t h=0,tl=0; queue[tl++]=s; dist[s]=0; int remaining=nt;
        // mark targets
        for(int q=0;q<nt;q++) if(dist[tgt[q]]==0&&tgt[q]==(long)s) remaining--;
        int found_max=0;
        while(h<tl && remaining>0){ size_t u=queue[h++]; decode(paths[u],w); int f=w[0];
          for(int k=3;k<=n;k++){ if(!E(f,w[k-1]))continue; // new: w_{k-1}..w_1 w_k..
            for(int x=0;x<k-1;x++) z[x]=w[k-2-x]; for(int x=k-1;x<n;x++) z[x]=w[x];
            long id=findc(encode(z)); if(id<0){fprintf(stderr,"BUG2\n");exit(2);}
            if(dist[id]<0){dist[id]=dist[u]+1; queue[tl++]=id;
              for(int q=0;q<nt;q++) if(tgt[q]==id){remaining--; if(dist[id]>found_max)found_max=dist[id];}
            }
          }
        }
        if(remaining>0){printf("DISCONNECTED? %s b=%d\n",line,b);}
        if(found_max>bmax)bmax=found_max;
      }
      if(bmax>gm){gm=bmax;gmb=b;}
    }
    if(gm>gmax)gmax=gm;
    printf("%s maxdist2=%d (b=%d) paths=%zu\n",line,gm,gmb,np); fflush(stdout);
  }
  printf("SUMMARY graphs=%ld max=%d\n",graphs,gmax);
  return 0;}
