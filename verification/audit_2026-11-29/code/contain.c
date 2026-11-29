// Independent spanning-subgraph containment test (audit).
// Usage: contain skel1.txt [skel2.txt ...] < graphs.g6
// For each graph, tests whether it contains skel1, else skel2, ... as a spanning subgraph
// (all skeletons must have the same n as the graph). Prints the graphs containing none
// to stdout; summary counts (how many first matched each skeleton) to stderr.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n; static uint32_t adj[16];
typedef struct { int n; uint32_t back[16]; } Skel; // back[i]: neighbours j<i of i
static Skel sk[8]; static int nsk;
static int parse_g6(const char *s){
    n=s[0]-63; if(n<1||n>15) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;} }
    return 1; }
static int img[16];
static int rec(const Skel *S,int i,uint32_t used){
    if(i==S->n) return 1;
    uint32_t cand=((1u<<n)-1)&~used; uint32_t b=S->back[i];
    while(b){ int j=__builtin_ctz(b); b&=b-1; cand&=adj[img[j]]; }
    while(cand){ int v=__builtin_ctz(cand); cand&=cand-1; img[i]=v; if(rec(S,i+1,used|(1u<<v))) return 1; }
    return 0; }
int main(int argc,char**argv){
    for(int a=1;a<argc;a++){ FILE*f=fopen(argv[a],"r"); int x,y,m=0; Skel S; memset(&S,0,sizeof S);
        while(fscanf(f,"%d %d",&x,&y)==2){ if(x>m)m=x; if(y>m)m=y; if(x<y) S.back[y]|=1u<<x; else S.back[x]|=1u<<y; }
        S.n=m+1; fclose(f); sk[nsk++]=S; }
    char line[512]; long cnt[9]={0}, tot=0;
    while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!parse_g6(line)) continue; tot++;
        int hit=-1;
        for(int s=0;s<nsk&&hit<0;s++){ if(sk[s].n!=n) continue; if(rec(&sk[s],0,0)) hit=s; }
        if(hit<0){ cnt[nsk]++; puts(line);} else cnt[hit]++; }
    fprintf(stderr,"SUMMARY total=%ld",tot); for(int s=0;s<nsk;s++) fprintf(stderr," first_hit[%s]=%ld",argv[s+1],cnt[s]);
    fprintf(stderr," none=%ld\n",cnt[nsk]); return 0; }
