// decomp.c — for H (graph6, n<=13) and every anchor p (or -b p): number of components of R_p(H) and,
// for every q in N(p), number of components of R_q(H-p)  (the blocks of the decomposition lemma).
// Output per (H,p): "H p comps_p | q:comps_q ..."  plus flag whether H is Hamiltonian.
// Summary: count of (H,p) with R_p(H) connected but some R_q(H-p) disconnected.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int N0; static unsigned A0[16];
static int parse_g6(const char*s){const unsigned char*p=(const unsigned char*)s;int nn=p[0]-63;if(nn<1||nn>16)return -1;N0=nn;memset(A0,0,sizeof A0);p++;int k=0;for(int j=1;j<N0;j++)for(int i=0;i<j;i++){int by=p[k/6]-63;if((by>>(5-k%6))&1){A0[i]|=1u<<j;A0[j]|=1u<<i;}k++;}return N0;}
// generic R_b on graph given by adj[] restricted to vertex set V (bitmask)
static int n; static unsigned adj[16]; static int lab[16]; // compact graph
static u64*paths; static size_t np,cap; static int tmp[16];
static void push(void){u64 c=0;for(int i=n-1;i>=0;i--)c=(c<<4)|(u64)tmp[i]; if(np==cap){cap=cap?cap*2:1<<16;paths=realloc(paths,cap*8);} paths[np++]=c;}
static void dfs(int d,unsigned used){ if(d==n){push();return;} unsigned c=adj[tmp[d-1]]&~used; while(c){int w=__builtin_ctz(c);c&=c-1;tmp[d]=w;dfs(d+1,used|1u<<w);} }
static int cmpu(const void*a,const void*b){u64 x=*(const u64*)a,y=*(const u64*)b;return x<y?-1:x>y;}
static long findc(u64 c){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<c)lo=m+1;else hi=m;}return(lo<np&&paths[lo]==c)?(long)lo:-1;}
static uint8_t*vis; static size_t viscap; static uint32_t*queue; static size_t qcap;
static long rb(int b){ np=0; tmp[0]=b; dfs(1,1u<<b); if(np==0) return 0; qsort(paths,np,8,cmpu);
  if(viscap<np){viscap=np;vis=realloc(vis,np);} memset(vis,0,np); if(qcap<np){qcap=np;queue=realloc(queue,np*4);}
  long comps=0;
  for(size_t s=0;s<np;s++){ if(vis[s])continue; comps++; size_t h=0,t=0; queue[t++]=s; vis[s]=1;
    while(h<t){ u64 c=paths[queue[h++]]; int q[16]; for(int i=0;i<n;i++) q[i]=(c>>(4*i))&15; int f=q[n-1];
      for(int k=3;k<=n;k++){ int wk=q[n-k]; if(!((adj[f]>>wk)&1))continue;
        u64 cc=c & (((n-k+1)>=16)?~0ULL:((1ULL<<(4*(n-k+1)))-1)); for(int j=1;j<=k-1;j++) cc|=(u64)q[n-j]<<(4*(n-k+j));
        long id=findc(cc); if(id<0){fprintf(stderr,"BUG\n");exit(2);} if(!vis[id]){vis[id]=1;queue[t++]=id;} } } }
  return comps; }
static void load(unsigned V){ // compact the subgraph of A0 on V
  int idx[16]; n=0; for(int v=0;v<N0;v++) if((V>>v)&1){ idx[v]=n; lab[n]=v; n++; }
  for(int i=0;i<n;i++){ adj[i]=0; unsigned nb=A0[lab[i]]&V; while(nb){int w=__builtin_ctz(nb);nb&=nb-1; adj[i]|=1u<<idx[w];} } }
static int hamc_dfs(int v,unsigned used,int cnt){ if(cnt==N0) return (A0[v]&1u)!=0; unsigned c=A0[v]&~used; while(c){int w=__builtin_ctz(c);c&=c-1; if(hamc_dfs(w,used|1u<<w,cnt+1))return 1;} return 0;}
int main(int argc,char**argv){ int onlyb=-1, quiet=0; for(int i=1;i<argc;i++){ if(!strcmp(argv[i],"-b")) onlyb=atoi(argv[++i]); else if(!strcmp(argv[i],"-q")) quiet=1; }
  char line[256]; long pairs=0, conn_but_blockdisc=0, hampairs=0, ham_conn_blockdisc=0;
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; if(parse_g6(line)<0)continue;
    int isham=hamc_dfs(0,1u,1); unsigned full=(1u<<N0)-1;
    for(int p=0;p<N0;p++){ if(onlyb>=0&&p!=onlyb)continue; pairs++; if(isham)hampairs++;
      load(full); long cp=rb(p);
      int anydisc=0; char buf[512]; int off=0;
      unsigned nb=A0[p]; while(nb){int q=__builtin_ctz(nb);nb&=nb-1; load(full&~(1u<<p)); int qi=-1; for(int i=0;i<n;i++) if(lab[i]==q) qi=i; long cq=rb(qi); if(cq>1)anydisc=1; off+=snprintf(buf+off,sizeof(buf)-off," %d:%ld",q,cq); }
      if(cp==1 && anydisc){ conn_but_blockdisc++; if(isham) ham_conn_blockdisc++; }
      if(!quiet || (cp==1&&anydisc&&isham)) printf("%s p=%d ham=%d comps=%ld |%s\n",line,p,isham,cp,buf); }
  }
  printf("SUMMARY pairs=%ld ham_pairs=%ld connected_but_some_block_disconnected=%ld (ham: %ld)\n",pairs,hampairs,conn_but_blockdisc,ham_conn_blockdisc); return 0; }
