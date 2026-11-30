// nonham.c -- filter: print graph6 lines of graphs WITHOUT a Hamiltonian cycle (n<=16, bitmask DP).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int n; static uint32_t adj[16]; static uint16_t R[1<<16];
static int parse_g6(const char *s){ if(s[0]<63) return 0; n=s[0]-63; if(n<1||n>16) return 0; memset(adj,0,sizeof adj);
    int bit=0; const char *p=s+1; for(int j=1;j<n;j++) for(int i=0;i<j;i++){ int byte=bit/6, off=5-bit%6; int v=((p[byte]-63)>>off)&1; bit++;
        if(v){adj[i]|=1u<<j; adj[j]|=1u<<i;} } return 1; }
static int ham(void){ uint32_t F=(1u<<n)-1; memset(R,0,sizeof(uint16_t)*(F+1)); R[1]=1;
    for(uint32_t m=1;m<=F;m+=2){ uint16_t e=R[m]; if(!e) continue; uint32_t out=F&~m;
        while(out){ int u=__builtin_ctz(out); out&=out-1; if(adj[u]&e) R[m|1u<<u]|=1u<<u; } }
    return (R[F]&adj[0]&~1u)!=0; }
int main(void){ char line[512]; long r=0,o=0;
    while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\r\n")]=0; if(!parse_g6(line)) continue; r++;
        if(n<3 || !ham()){ puts(line); o++; } }
    fprintf(stderr,"nonham: read %ld, nonhamiltonian %ld\n",r,o); return 0; }
