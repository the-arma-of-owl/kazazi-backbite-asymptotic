// Deterministic greedy strategies for weighted (BL-star).  Input: "g6 m_0 ... m_{h-1}" lines.
// For every centre a and strategy s, run the greedy from the star (scale A0) until typical (success) or no
// feedable part (stuck) or |w| > CAP*r*A0.  Feed rule: part j feedable iff 2w(N(j)) >= |w| + MARG.
// Strategies: 0 = mu-greedy (feedable j minimising w_j/m_j);  1 = max margin;  2 = min total deficit after feed;
//             3 = mu-greedy but with weights m_j^2 (heavier parts preferred).
// Output: g6 sizes | for each strategy: string of per-centre results (1 success / 0 fail)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int h; static unsigned adj[32]; static int msz[32];
static int parse_g6(const char*s){ h=s[0]-63; if(h<1||h>16) return -1; for(int i=0;i<h;i++)adj[i]=0; int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<h;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return 0; }
static int hasstart=0; static int sv[32];
static int run(int a,int strat,int A0,int MARG,long cap){
  long w[32]={0}; long tot=0; long s=0; for(int b=0;b<h;b++) if(adj[a]>>b&1){ w[b]=A0*msz[b]; s+=msz[b]; } w[a]=A0*s;
  if(hasstart){ for(int i=0;i<h;i++) w[i]=(long)A0*sv[i]; }
  for(int i=0;i<h;i++) tot+=w[i];
  while(tot<=cap){ long Nw[32]; int all=1, any=0; long marg[32];
    for(int i=0;i<h;i++){ Nw[i]=0; for(int j=0;j<h;j++) if(adj[i]>>j&1) Nw[i]+=w[j]; marg[i]=2*Nw[i]-tot; if(marg[i]<MARG) all=0; else any=1; }
    if(all) return 1; if(!any) return 0;
    int best=-1; double bk=1e300;
    for(int c=0;c<h;c++){ if(marg[c]<MARG) continue; double key;
      if(strat==0) key=(double)w[c]/msz[c];
      else if(strat==1) key=-(double)marg[c];
      else if(strat==3) key=(double)w[c]/((double)msz[c]*msz[c]);
      else { double d=0; for(int j=0;j<h;j++){ long nm=marg[j]+((adj[j]>>c&1)?1:-1); if(j==c) nm=marg[j]-1; long def=MARG-nm; if(def>0) d+=def; } key=d; }
      if(key<bk-1e-12){bk=key;best=c;} }
    w[best]++; tot++;
  }
  return 0; }
int main(int argc,char**argv){ int CAP=argc>1?atoi(argv[1]):20; int A0=argc>2?atoi(argv[2]):1; int MARG=argc>3?atoi(argv[3]):1;
  char line[512]; long n=0; long nostrat[4]={0};
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue; char g6[64]; int off=0; if(sscanf(line,"%63s%n",g6,&off)!=1)continue; if(parse_g6(g6))continue;
    char*p=line+off; int r=0; for(int i=0;i<h;i++){ msz[i]=(int)strtol(p,&p,10); if(msz[i]<=0)msz[i]=1; r+=msz[i]; }
    hasstart=0; { char*bar=strchr(p,'@'); if(bar){ hasstart=1; char*q=bar+1; for(int i=0;i<h;i++) sv[i]=(int)strtol(q,&q,10);} }
    n++; printf("%s",g6); for(int i=0;i<h;i++)printf(" %d",msz[i]); printf(" |");
    for(int st=0;st<4;st++){ printf(" "); int anyok=0; for(int a=0;a<(hasstart?1:h);a++){ int ok=run(a,st,A0,MARG,(long)CAP*r*A0); anyok|=ok; printf("%d",ok);} if(!anyok) nostrat[st]++; }
    printf("\n"); }
  fprintf(stderr,"instances=%ld  no-centre per strategy: %ld %ld %ld %ld\n",n,nostrat[0],nostrat[1],nostrat[2],nostrat[3]); return 0; }
