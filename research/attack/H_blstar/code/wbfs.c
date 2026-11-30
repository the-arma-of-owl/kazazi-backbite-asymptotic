// Weighted (BL-star) exact integer BFS.
// Input lines: "g6 m_0 m_1 ... m_{h-1}"  (graph H on h<=10 vertices in graph6, part sizes m_a >= 1).
// The blow-up F = H(m) (independent parts) is the reduced graph; its dynamics projects exactly to part
// weights w in Z^h:  part j may be fed iff 2*w(N_H(j)) >= |w| + MARG.  Typical: every part feedable.
// Star base at a vertex of part a, scale A0:  w_a = A0 * sum_{b~a} m_b,  w_b = A0*m_b (b~a), else 0.
// For every centre part a: exhaustive BFS over reachable states with |w| <= WMAX (absolute).
// Usage: wbfs WMAX A0 MARG [HBITS]
// Output: line per instance: g6 sizes | per centre: 1 (success, total weight) or 0 (none found <= WMAX)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int h; static unsigned adj[16]; static int msz[16];
static int parse_g6(const char*s){ h=s[0]-63; if(h<1||h>10) return -1; for(int i=0;i<h;i++)adj[i]=0; int bit=0; const char*p=s+1; int val=0;
  for(int j=1;j<h;j++)for(int i=0;i<j;i++){ if(bit==0){val=(*p++)-63;bit=6;} bit--; if((val>>bit)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} } return 0; }
static int HB; static uint64_t *H; static uint64_t HSZ; static int BITS; static uint64_t MASK;
static int hins(uint64_t key){ uint64_t x=key*0x9E3779B97F4A7C15ULL; uint64_t i=x>>(64-HB); while(H[i]){ if(H[i]==key+1)return 0; i=(i+1)&(HSZ-1);} H[i]=key+1; return 1; }
static uint64_t *Q; static uint64_t QSZ; static uint64_t used; static uint32_t *PAR; static unsigned char *FED;
int main(int argc,char**argv){
  int WMAX=argc>1?atoi(argv[1]):60; int A0=argc>2?atoi(argv[2]):1; int MARG=argc>3?atoi(argv[3]):1; HB=argc>4?atoi(argv[4]):24;
  HSZ=1ULL<<HB; H=calloc(HSZ,8); QSZ=HSZ; Q=malloc(QSZ*8); PAR=malloc(QSZ*4); FED=malloc(QSZ); if(!H||!Q||!PAR||!FED){fprintf(stderr,"oom\n");return 1;}
  int PRINT=getenv("PRINTSCHED")!=NULL;
  char line[512];
  while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!line[0])continue;
    char g6[64]; int off=0; if(sscanf(line,"%63s%n",g6,&off)!=1)continue; if(parse_g6(g6)){fprintf(stderr,"bad\n");continue;}
    char*p=line+off; for(int i=0;i<h;i++){ msz[i]=(int)strtol(p,&p,10); if(msz[i]<=0) msz[i]=1; }
    int hasstart=0; int sv[16]; char*bar=strchr(p,'@'); if(bar){ hasstart=1; char*q=bar+1; for(int i=0;i<h;i++) sv[i]=(int)strtol(q,&q,10); }
    BITS=64/h; if(BITS>16)BITS=16; MASK=(1ULL<<BITS)-1;
    int rr=0; for(int i=0;i<h;i++) rr+=msz[i]; int WM = WMAX<0 ? (-WMAX)*rr*A0 : WMAX;
    printf("%s", g6); for(int i=0;i<h;i++)printf(" %d",msz[i]); printf(" |");
    int nok=0;
    for(int a=0;a<(hasstart?1:h);a++){
      memset(H,0,HSZ*8); uint64_t qh=0,qt=0; used=0;
      int w0[16]={0}; int s=0; for(int b=0;b<h;b++) if(adj[a]>>b&1){ w0[b]=A0*msz[b]; s+=msz[b]; } w0[a]=A0*s; if(hasstart){ for(int i=0;i<h;i++) w0[i]=A0*sv[i]; }
      uint64_t s0=0; int ovf=0; for(int i=0;i<h;i++){ if((uint64_t)w0[i]>MASK)ovf=1; s0|=(uint64_t)w0[i]<<(BITS*i);} if(ovf){printf(" ovf");continue;}
      hins(s0); PAR[qt]=0; FED[qt]=255; Q[qt++]=s0; int found=0, foundW=0, full=0; uint64_t foundidx=0;
      while(qh<qt && !found){ uint64_t cur=qh; uint64_t st=Q[qh++]; int w[16],tot=0; for(int i=0;i<h;i++){w[i]=(int)((st>>(BITS*i))&MASK);tot+=w[i];}
        int addable[16],all=1;
        for(int i=0;i<h;i++){ int m=0; for(int j=0;j<h;j++) if(adj[i]>>j&1) m+=w[j]; addable[i]=(2*m>=tot+MARG); if(!addable[i])all=0; }
        if(all){found=1;foundW=tot;foundidx=cur;break;}
        if(tot>=WM)continue;
        for(int i=0;i<h;i++) if(addable[i] && (uint64_t)w[i]<MASK){ uint64_t t=st+((uint64_t)1<<(BITS*i)); if(hins(t)){ if(qt>=QSZ){full=1;break;} PAR[qt]=(uint32_t)cur; FED[qt]=(unsigned char)i; Q[qt++]=t; if(qt*2>HSZ){full=1;break;} } }
        if(full)break;
      }
      if(found){nok++; printf(" %d:%d",a,foundW); if(PRINT){ int seq[4096]; int L=0; uint64_t x=foundidx; while(FED[x]!=255 && L<4096){ seq[L++]=FED[x]; x=PAR[x]; } printf(" ["); for(int u=L-1;u>=0;u--) printf("%d%s",seq[u],u?",":""); printf("]"); } } else printf(" %d:%s",a,full?"FULL":"-");
    }
    printf(" | ok=%d/%d%s\n", nok, h, nok==0?" NOCENTRE":"");
    fflush(stdout);
  }
  return 0;
}
