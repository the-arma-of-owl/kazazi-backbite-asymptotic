// cprove.c -- C re-implementation of the anchored calculus prover (same semantics as anch.py/prover.py).
// Certificates are written as JSON in the format read by verify_cert.py (independent checker).
// Credit: calculus of worlds / Lemma-1 splits / macro leaves after Estereg/math-results; own code.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXR 48
#define MAXP (2*MAXR)
typedef struct {
  int r;
  unsigned char kind[MAXR];   // 0 point, 1 segment
  int xp[MAXR];                // signed items: i or ~i
  u64 E[MAXR], N[MAXR];        // symmetric adjacency (items)
  u64 T0;
  u64 M0;                      // items of the root reversal block (IND mode)
  u64 A0;                      // items of the root front part A (lexicographic IND)
} World;
static inline int IT(int s){return s>=0?s:~s;}
static int KSTEP=1, SI=0, FINITE=12, SHIFTY=1, ALLY=0, BESTFIRST=1, BFMAX=10, ARRCAP=20000, TOPALL=0, CURTOP=-1, ROTB=0, UNIVB=0, A2O=0, IND=0, TWS=0, LEX=0;
// ---------------------------------------------------------------- world utils
static void wnorm(World*W){
  int r=W->r;
  for(int t=0;t<r;t++){int s=W->xp[t]; if(W->kind[IT(s)]==0) W->xp[t]=IT(s);}
  for(int t=0;t+1<r;t++){ // X junctions
    if(!W->kind[t]&&!W->kind[t+1]){W->E[t]|=1ULL<<(t+1);W->E[t+1]|=1ULL<<t;} }
  for(int t=0;t+1<r;t++){ int a=IT(W->xp[t]),b=IT(W->xp[t+1]); if(!W->kind[a]&&!W->kind[b]){W->E[a]|=1ULL<<b;W->E[b]|=1ULL<<a;} }
}
static int wconsistent(const World*W){ for(int i=0;i<W->r;i++){ if(W->E[i]&W->N[i]) return 0; if((W->E[i]>>i)&1) return 0; if((W->N[i]>>i)&1) return 0;} return 1; }
// key
typedef struct { unsigned char b[MAXR*20+32]; int len; } Key;
static void wkey(const World*W, Key*K){ int p=0; K->b[p++]=W->r; for(int i=0;i<W->r;i++)K->b[p++]=W->kind[i]; for(int i=0;i<W->r;i++)K->b[p++]=(unsigned char)(W->xp[i]+100);
  for(int i=0;i<W->r;i++){ u64 e=W->E[i]&~((2ULL<<i)-1); memcpy(K->b+p,&e,8); p+=8; }
  for(int i=0;i<W->r;i++){ u64 e=W->N[i]&~((2ULL<<i)-1); memcpy(K->b+p,&e,8); p+=8; }
  memcpy(K->b+p,&W->T0,8); p+=8; memcpy(K->b+p,&W->M0,8); p+=8; memcpy(K->b+p,&W->A0,8); p+=8; K->len=p; }
static int keq(const Key*a,const Key*b){return a->len==b->len&&!memcmp(a->b,b->b,a->len);}
static u64 khash(const Key*k){u64 h=1469598103934665603ULL; for(int i=0;i<k->len;i++){h^=k->b[i];h*=1099511628211ULL;} return h;}
static int weq(const World*a,const World*b){Key x,y;wkey(a,&x);wkey(b,&y);return keq(&x,&y);}
// ports
static inline int port(const World*W,int i,int end){return W->kind[i]?2*i+end:2*i;}
static inline int entryp(const World*W,int s){int i=IT(s); if(!W->kind[i])return 2*i; return s>=0?2*i:2*i+1;}
static inline int exitp(const World*W,int s){int i=IT(s); if(!W->kind[i])return 2*i; return s>=0?2*i+1:2*i;}
// known pairs
typedef struct { int np; int a[4096], b[4096]; int idx[MAXP][MAXP]; } Known;
static void addpair(Known*K,int p,int q){ if(p>q){int t=p;p=q;q=t;} if(K->idx[p][q]>=0)return; K->idx[p][q]=K->idx[q][p]=K->np; K->a[K->np]=p;K->b[K->np]=q;K->np++; }
static void known(const World*W, Known*K){ int P=2*W->r; for(int i=0;i<P;i++)for(int j=0;j<P;j++)K->idx[i][j]=-1; K->np=0;
  if(UNIVB && !W->kind[W->r-1]){ int bp=2*(W->r-1); for(int i=0;i<W->r-1;i++){ addpair(K,2*i,bp); if(W->kind[i]) addpair(K,2*i+1,bp);} } // b universal (KU worlds)
  for(int i=0;i<W->r;i++){u64 e=W->E[i]; while(e){int j=__builtin_ctzll(e);e&=e-1; if(j>i)addpair(K,2*i,2*j);} }
  for(int t=0;t+1<W->r;t++) addpair(K,exitp(W,t),entryp(W,t+1));
  for(int t=0;t+1<W->r;t++) addpair(K,exitp(W,W->xp[t]),entryp(W,W->xp[t+1])); }
// ---------------------------------------------------------------- refinement
// replace segment seg by parts (kinds, X-direction).  tracked ids remapped.  seqs: arrays of length *len transformed.
static void refine(const World*W,int seg,const int*parts,int m,World*O,int*track,int nt,int*seq,int*seqlen,int*newids){
  int r=W->r; O->r=r+m-1;
  #define MP(i) ((i)<seg?(i):(i)+m-1)
  for(int i=0;i<seg;i++)O->kind[i]=W->kind[i];
  for(int k=0;k<m;k++){O->kind[seg+k]=parts[k]; newids[k]=seg+k;}
  for(int i=seg+1;i<r;i++)O->kind[i+m-1]=W->kind[i];
  // xp
  int t=0; for(int q=0;q<r;q++){int s=W->xp[q],i=IT(s); if(i!=seg){int j=MP(i); O->xp[t++]= s>=0?j:~j;} else if(s>=0){for(int k=0;k<m;k++)O->xp[t++]=seg+k;} else {for(int k=m-1;k>=0;k--){int j=seg+k; O->xp[t++]= parts[k]?~j:j;}} }
  for(int i=0;i<O->r;i++){O->E[i]=0;O->N[i]=0;}
  for(int i=0;i<r;i++){ if(i==seg)continue; u64 e=W->E[i]; while(e){int j=__builtin_ctzll(e);e&=e-1; O->E[MP(i)]|=1ULL<<MP(j);} e=W->N[i]; while(e){int j=__builtin_ctzll(e);e&=e-1; O->N[MP(i)]|=1ULL<<MP(j);} }
  O->T0=0; for(int i=0;i<r;i++) if((W->T0>>i)&1){ if(i==seg){for(int k=0;k<m;k++)O->T0|=1ULL<<(seg+k);} else O->T0|=1ULL<<MP(i); }
  O->M0=0; for(int i=0;i<r;i++) if((W->M0>>i)&1){ if(i==seg){for(int k=0;k<m;k++)O->M0|=1ULL<<(seg+k);} else O->M0|=1ULL<<MP(i); }
  O->A0=0; for(int i=0;i<r;i++) if((W->A0>>i)&1){ if(i==seg){for(int k=0;k<m;k++)O->A0|=1ULL<<(seg+k);} else O->A0|=1ULL<<MP(i); }
  for(int k=0;k<nt;k++){ if(track[k]>=0) track[k]=MP(track[k]); }
  if(seq){ int tmp[MAXR]; int L=*seqlen,u=0; for(int q=0;q<L;q++){int s=seq[q],i=IT(s); if(i!=seg){int j=MP(i); tmp[u++]= s>=0?j:~j;} else if(s>=0){for(int k=0;k<m;k++)tmp[u++]=seg+k;} else {for(int k=m-1;k>=0;k--){int j=seg+k; tmp[u++]=parts[k]?~j:j;}} } memcpy(seq,tmp,u*sizeof(int)); *seqlen=u; }
  #undef MP
  wnorm(O); }
static void addE(World*W,int a,int b){W->E[a]|=1ULL<<b;W->E[b]|=1ULL<<a;}
static void addN(World*W,int a,int b){W->N[a]|=1ULL<<b;W->N[b]|=1ULL<<a;}
// ---------------------------------------------------------------- Lemma-1 split children
#define TOKF (-1)
#define TOKL (-2)
typedef int (*ChildCB)(const World*ch, void*ctx);
typedef struct { Key keys[4096]; int n; ChildCB cb; void*ctx; int stop; } Emit;
static int emit(Emit*em,const World*ch){
  if(em->stop) return 1;
  if(!wconsistent(ch)) return 0;
  Key k; wkey(ch,&k); for(int i=0;i<em->n;i++) if(keq(&em->keys[i],&k)) return 0;
  if(em->n<4096){em->keys[em->n++]=k;}
  if(em->cb(ch,em->ctx)){em->stop=1;return 1;} return 0; }
// refine segment at Y position pos with Y-direction parts; returns new world, Y, tracked, ids in Y-direction
static void refine_at(const World*W,const int*Y,int ylen,int pos,const int*ydir,int m,World*O,int*Y2,int*y2len,int*track,int nt,int*ids_y){
  int s=Y[pos],seg=IT(s); int xdir[8]; for(int k=0;k<m;k++) xdir[k]= s>=0?ydir[k]:ydir[m-1-k];
  memcpy(Y2,Y,ylen*sizeof(int)); *y2len=ylen; int newids[8];
  refine(W,seg,xdir,m,O,track,nt,Y2,y2len,newids);
  for(int k=0;k<m;k++) ids_y[k]= s>=0?newids[k]:newids[m-1-k]; }
static int Yfirst_pt(const World*W,const int*Y){int i=IT(Y[0]);return W->kind[i]?-1:i;}
static int Ylast_pt(const World*W,const int*Y,int L){int i=IT(Y[L-1]);return W->kind[i]?-1:i;}
static void gamma_child(Emit*em,const World*W2,const int*Y2,int L2,int c2,int cp2,int yi,int yi1){
  if(c2==yi1||cp2==yi) return;
  World C=*W2; addE(&C,c2,yi1); addE(&C,cp2,yi);
  int f=Yfirst_pt(W2,Y2), l=Ylast_pt(W2,Y2,L2);
  if(f>=0&&f!=c2) addN(&C,c2,f); if(l>=0&&l!=cp2) addN(&C,cp2,l);
  emit(em,&C); }
static void lemma1_cases(Emit*em,const World*W,const int*Y,int L,int c,int cp){
  static const int P1[1]={0}, PS[2]={0,1}, SP[2]={1,0};
  World W2,W3; int Y2[MAXR],Y3[MAXR],L2,L3,ids[8],tr[3];
  // alpha
  if(!( !W->kind[IT(Y[0])] && IT(Y[0])==c )){
    if(!W->kind[IT(Y[0])]){ int p=IT(Y[0]); if(p!=c){W2=*W; addE(&W2,c,p); emit(em,&W2);} }
    else { for(int v=0;v<2;v++){ tr[0]=c;tr[1]=cp; refine_at(W,Y,L,0, v?PS:P1, v?2:1, &W2,Y2,&L2,tr,2,ids); int p=ids[0]; if(p!=tr[0]){addE(&W2,tr[0],p); emit(em,&W2);} } }
  }
  if(em->stop) return;
  // beta
  if(!( !W->kind[IT(Y[L-1])] && IT(Y[L-1])==cp )){
    if(!W->kind[IT(Y[L-1])]){ int p=IT(Y[L-1]); if(p!=cp){W2=*W; addE(&W2,cp,p); emit(em,&W2);} }
    else { for(int v=0;v<2;v++){ tr[0]=c;tr[1]=cp; refine_at(W,Y,L,L-1, v?SP:P1, v?2:1, &W2,Y2,&L2,tr,2,ids); int p= v?ids[1]:ids[0]; if(p!=tr[1]){addE(&W2,tr[1],p); emit(em,&W2);} } }
  }
  if(em->stop) return;
  // gamma at junctions
  for(int t=0;t+1<L;t++){
    int nq = W->kind[IT(Y[t+1])]?2:1;
    for(int vq=0;vq<nq;vq++){
      int q; tr[0]=c;tr[1]=cp;
      if(nq==1){ W2=*W; memcpy(Y2,Y,L*sizeof(int)); L2=L; q=IT(Y[t+1]); }
      else { refine_at(W,Y,L,t+1, vq?PS:P1, vq?2:1, &W2,Y2,&L2,tr,2,ids); q=ids[0]; }
      int np2 = W2.kind[IT(Y2[t])]?2:1;
      for(int vp=0;vp<np2;vp++){
        int tr2[3]={tr[0],tr[1],q}; int p;
        if(np2==1){ W3=W2; memcpy(Y3,Y2,L2*sizeof(int)); L3=L2; p=IT(Y2[t]); }
        else { refine_at(&W2,Y2,L2,t, vp?SP:P1, vp?2:1, &W3,Y3,&L3,tr2,3,ids); p= vp?ids[1]:ids[0]; }
        gamma_child(em,&W3,Y3,L3,tr2[0],tr2[1],p,tr2[2]); if(em->stop) return;
      } } }
  // gamma inside segments
  static const int PP[2]={0,0}, SPP[3]={1,0,0}, PPS[3]={0,0,1}, SPPS[4]={1,0,0,1};
  const int* pats[4]={PP,SPP,PPS,SPPS}; int plen[4]={2,3,3,4}; int pk[4]={0,1,0,1};
  for(int t=0;t<L;t++){ if(!W->kind[IT(Y[t])]) continue;
    for(int v=0;v<4;v++){ tr[0]=c;tr[1]=cp; refine_at(W,Y,L,t,pats[v],plen[v],&W2,Y2,&L2,tr,2,ids);
      gamma_child(em,&W2,Y2,L2,tr[0],tr[1],ids[pk[v]],ids[pk[v]+1]); if(em->stop) return; } }
}
static void split_children(const World*W,const int*Y,int L,int c,int cp,ChildCB cb,void*ctx){
  static Emit emA[8]; static int depthE=0; Emit*em=&emA[depthE++]; em->n=0; em->cb=cb; em->ctx=ctx; em->stop=0;
  // stage: resolve F then L
  World Ws[4]; int Ys[4][MAXR], Ls[4], cs[4], cps[4]; int ns=1;
  Ws[0]=*W; memcpy(Ys[0],Y,L*sizeof(int)); Ls[0]=L; cs[0]=c; cps[0]=cp;
  for(int tokpass=0;tokpass<2;tokpass++){ int tok= tokpass==0?TOKF:TOKL;
    World Wn[4]; int Yn[4][MAXR],Ln[4],cn[4],cpn[4]; int nn=0;
    for(int s=0;s<ns;s++){
      if(cs[s]!=tok&&cps[s]!=tok){ Wn[nn]=Ws[s]; memcpy(Yn[nn],Ys[s],Ls[s]*sizeof(int)); Ln[nn]=Ls[s]; cn[nn]=cs[s]; cpn[nn]=cps[s]; nn++; continue; }
      int pos= tok==TOKF?0:Ls[s]-1; int it=IT(Ys[s][pos]);
      if(!Ws[s].kind[it]){ Wn[nn]=Ws[s]; memcpy(Yn[nn],Ys[s],Ls[s]*sizeof(int)); Ln[nn]=Ls[s]; cn[nn]= cs[s]==tok?it:cs[s]; cpn[nn]= cps[s]==tok?it:cps[s]; nn++; continue; }
      static const int P1[1]={0}, PS[2]={0,1}, SP[2]={1,0};
      for(int v=0;v<2;v++){ int tr[2]={cs[s],cps[s]}; int ids[8];
        // refine tracks only non-token ids: refine() remaps track entries >=0, tokens are negative -> untouched
        refine_at(&Ws[s],Ys[s],Ls[s],pos, tok==TOKF?(v?PS:P1):(v?SP:P1), v?2:1, &Wn[nn],Yn[nn],&Ln[nn],tr,2,ids);
        int p= tok==TOKF?ids[0]:(v?ids[1]:ids[0]);
        cn[nn]= tr[0]==tok?p:tr[0]; cpn[nn]= tr[1]==tok?p:tr[1]; nn++; } }
    ns=nn; for(int s=0;s<ns;s++){Ws[s]=Wn[s]; memcpy(Ys[s],Yn[s],Ln[s]*sizeof(int)); Ls[s]=Ln[s]; cs[s]=cn[s]; cps[s]=cpn[s];}
  }
  for(int s=0;s<ns&&!em->stop;s++) lemma1_cases(em,&Ws[s],Ys[s],Ls[s],cs[s],cps[s]);
  depthE--; }
// ---------------------------------------------------------------- arrangements and leaves
#define JW 8   // junction bitset words (<= 512 known pairs)
typedef struct { int n, cap; int r; signed char *a; u64 *m; } Arrs;
static void arrs_free(Arrs*A){free(A->a);free(A->m);A->a=0;A->m=0;}
static const World*gW; static Known gK; static int g_used[MAXR], g_suf[MAXR], g_r, g_over; static Arrs*gA;
static int item_with_exit(int p){ int i=p/2; if(!gW->kind[i]) return i; return (p&1)?i:~i; }
static int adjl[MAXP][MAXP], adjn[MAXP];
static void arr_push(void){ Arrs*A=gA; if(A->n>=ARRCAP){g_over=1;return;} if(A->n==A->cap){A->cap=A->cap?2*A->cap:256; A->a=realloc(A->a,(size_t)A->cap*g_r); A->m=realloc(A->m,(size_t)A->cap*JW*8);}
  signed char*z=A->a+(size_t)A->n*g_r; for(int t=0;t<g_r;t++) z[t]=(signed char)g_suf[g_r-1-t];
  u64*mk=A->m+(size_t)A->n*JW; memset(mk,0,JW*8);
  for(int t=0;t+1<g_r;t++){ int p=exitp(gW,z[t]), q=entryp(gW,z[t+1]); int id=gK.idx[p][q]; mk[id>>6]|=1ULL<<(id&63); }
  A->n++; }
static void arr_dfs(int front,int cnt){ if(g_over)return; if(cnt==g_r){arr_push();return;}
  for(int k=0;k<adjn[front];k++){ int q=adjl[front][k]; int s=item_with_exit(q),i=IT(s); if(g_used[i])continue; g_used[i]=1; g_suf[cnt]=s; arr_dfs(entryp(gW,s),cnt+1); g_used[i]=0; } }
static int valid_arrs(const World*W, Arrs*A){ gW=W; known(W,&gK); g_r=W->r; gA=A; A->n=0; A->r=W->r; g_over=0;
  if(gK.np>JW*64){fprintf(stderr,"too many known pairs\n"); return -1;}
  int P=2*W->r; for(int p=0;p<P;p++)adjn[p]=0;
  for(int k=0;k<gK.np;k++){int a=gK.a[k],b=gK.b[k]; adjl[a][adjn[a]++]=b; if(a!=b) adjl[b][adjn[b]++]=a;}
  memset(g_used,0,sizeof g_used); g_used[W->r-1]=1; g_suf[0]=W->r-1; arr_dfs(entryp(W,W->r-1),1);
  return g_over?-1:A->n; }
static int find_arr(const Arrs*A,const int*z){ for(int i=0;i<A->n;i++){ const signed char*a=A->a+(size_t)i*A->r; int ok=1; for(int t=0;t<A->r;t++) if(a[t]!=z[t]){ok=0;break;} if(ok)return i; } return -1; }
static int jdist(const Arrs*A,int u,int v){ const u64*a=A->m+(size_t)u*JW,*b=A->m+(size_t)v*JW; int d=0; for(int w=0;w<JW;w++) d+=__builtin_popcountll(a[w]&~b[w]); return d; }
static int si_ok(const World*W,const Arrs*A,int u,int v){
  if(!W->T0) return 0; int r=A->r; const signed char*Z=A->a+(size_t)u*r,*Zp=A->a+(size_t)v*r;
  int t=1; while(t<=r && Z[r-t]==Zp[r-t]) t++; if(t>r) return 0;
  if(IT(Z[r-t])==IT(Zp[r-t])) return 0;
  u64 Tp=0; for(int q=r-t+1;q<r;q++) Tp|=1ULL<<IT(Z[q]);
  u64 extra=Tp&~W->T0; for(int i=0;i<r;i++) if(((extra>>i)&1)&&W->kind[i]) return 0;
  u64 missing=W->T0&~Tp; return __builtin_popcountll(extra)<__builtin_popcountll(missing); }
static u64 cyc_sig(const World*W,const Arrs*A,int u){
  int r=A->r; const signed char*Z=A->a+(size_t)u*r; if(W->kind[r-1]) return 0; // anchor must be a point
  int L=r-1; if(L<3) return 0;
  int p=exitp(W,Z[L-1]), q=entryp(W,Z[0]); if(gK.idx[p][q]<0) return 0;   // closing junction known
  // canonical: minimal rotation over the sequence and its reflection
  int best[MAXR]; int have=0; int s[MAXR];
  for(int refl=0;refl<2;refl++){ for(int t=0;t<L;t++){ int v = refl? ~Z[L-1-t] : Z[t]; int i=IT(v); if(!W->kind[i]) v=i; s[t]=v; }
    for(int rot=0;rot<L;rot++){ int c[MAXR]; for(int t=0;t<L;t++) c[t]=s[(t+rot)%L];
      int better=!have; if(have){ for(int t=0;t<L;t++){ if(c[t]!=best[t]){ better= c[t]<best[t]; break; } } }
      if(better){ memcpy(best,c,sizeof(int)*L); have=1; } } }
  u64 h=1469598103934665603ULL; for(int t=0;t<L;t++){ h^=(u64)(best[t]+1000); h*=1099511628211ULL; } return h|1ULL; }

// ---- twin (block reversal) steps: A2O = reversal lemma assumed for any block; IND = only blocks strictly inside M0
static u64 *tw_h=0; static int *tw_i=0; static size_t tw_cap=0; static int tw_r=0;
static u64 arr_hash(const signed char*z,int r){ u64 h=1469598103934665603ULL; for(int t=0;t<r;t++){ h^=(u64)(unsigned char)z[t]; h*=1099511628211ULL; } return h|1ULL; }
static void twin_build(const World*W,const Arrs*A){ size_t need=4; while(need<(size_t)A->n*2+4) need<<=1;
  if(tw_cap<need){ tw_cap=need; tw_h=realloc(tw_h,need*sizeof(u64)); tw_i=realloc(tw_i,need*sizeof(int)); }
  memset(tw_h,0,tw_cap*sizeof(u64)); tw_r=A->r;
  for(int i=0;i<A->n;i++){ const signed char*z=A->a+(size_t)i*A->r; u64 h=arr_hash(z,A->r); size_t p=h&(tw_cap-1); while(tw_h[p]) p=(p+1)&(tw_cap-1); tw_h[p]=h; tw_i[p]=i; } }
static int twin_find(const Arrs*A,const signed char*z){ u64 h=arr_hash(z,A->r); size_t p=h&(tw_cap-1);
  while(tw_h[p]){ if(tw_h[p]==h && !memcmp(A->a+(size_t)tw_i[p]*A->r,z,A->r)) return tw_i[p]; p=(p+1)&(tw_cap-1); } return -1; }
static int twin_nbrs(const World*W,const Arrs*A,int u,int*out){ int r=A->r, n=0; const signed char*z=A->a+(size_t)u*r; signed char y[MAXR];
  for(int a=1;a<=r-2;a++) for(int c=a;c<=r-2;c++){
    if(a==c && !W->kind[IT(z[a])]) continue;           // single point: no change
    int freeb = (TWS==4 && c==r-2);                                   // RL_b (proved for every block size)
    if(TWS==4 && !freeb && !(c==r-3 && !W->kind[IT(z[r-2])])) continue; // otherwise C must be one point (RL_S1)
    if(IND && !freeb){ u64 run=0; for(int t=a;t<=c;t++) run|=1ULL<<IT(z[t]);
      u64 extra=run&~W->M0, missing=W->M0&~run; int ok=1;
      for(int i=0;i<r;i++) if(((extra>>i)&1)&&W->kind[i]) ok=0;      // items outside M0 must be points
      if(__builtin_popcountll(extra)>=__builtin_popcountll(missing)) ok=0; // and fewer than the M0 items left out
      if(!ok && LEX && run==W->M0){                                      // same block, strictly shorter front part
        u64 ap=0; for(int t=0;t<a;t++) ap|=1ULL<<IT(z[t]);
        u64 ea=ap&~W->A0, ma=W->A0&~ap; ok=1;
        for(int i=0;i<r;i++) if(((ea>>i)&1)&&W->kind[i]) ok=0;
        if(__builtin_popcountll(ea)>=__builtin_popcountll(ma)) ok=0; }
      if(!ok) continue; }
    if(TWS==1 && c<r-2){ int pe=entryp(W,z[c+1]), pb=2*(r-1); if(gK.idx[pe][pb]<0) continue; }  // RL_S: item after the run adjacent to b
    if(TWS==2 && !(c==r-2 || (c==r-3 && !W->kind[IT(z[r-2])]))) continue;                        // RL_S1: C empty or one vertex
    if(TWS==3 && c!=r-2) continue;                                                                  // RL_b: run directly before b
    memcpy(y,z,r); for(int t=a;t<=c;t++){ int s=z[a+c-t]; int i=IT(s); y[t]= W->kind[i]? (signed char)(~s) : (signed char)i; }
    int v=twin_find(A,y); if(v>=0 && v!=u) out[n++]=v; }
  return n; }
// BFS from X; returns chain length (number of arrangements) in chain[], or 0; comp list in compX
static int leaf_bfs(const World*W,const Arrs*A,int sx,int st,int*chain,int*comp,int*ncomp){
  int M=A->n; static int *prev=0,*q=0; static int cap=0; if(cap<M){cap=M;prev=realloc(prev,M*sizeof(int));q=realloc(q,M*sizeof(int));}
  for(int i=0;i<M;i++)prev[i]=-2; int h=0,t=0; q[t++]=sx; prev[sx]=-1; int found= sx==st;
  static u64*sig=0; static int sigcap=0; if(ROTB){ if(sigcap<M){sigcap=M; sig=realloc(sig,M*sizeof(u64));} known(W,&gK); for(int i=0;i<M;i++) sig[i]=cyc_sig(W,A,i); }
  if(A2O||IND) twin_build(W,A);
  while(h<t&&!found){ int u=q[h++];
    if(A2O||IND){ int nb[MAXR*MAXR]; int nn=twin_nbrs(W,A,u,nb); for(int z=0;z<nn&&!found;z++){ int v=nb[z]; if(prev[v]!=-2) continue; prev[v]=u; q[t++]=v; if(v==st){found=1;} } if(found) break; }
    for(int v=0;v<M;v++){ if(prev[v]!=-2)continue; int d=jdist(A,u,v);
      if(d<=KSTEP || (SI && d==KSTEP+1 && si_ok(W,A,u,v)) || (ROTB && sig[u] && sig[u]==sig[v])){ prev[v]=u; q[t++]=v; if(v==st){found=1;break;} } } }
  if(comp){ for(int i=0;i<t;i++) comp[i]=q[i]; *ncomp=t; }
  if(!found) return 0;
  int L=0; for(int x=st;x>=0;x=prev[x]) chain[L++]=x; for(int i=0;i<L/2;i++){int tt=chain[i];chain[i]=chain[L-1-i];chain[L-1-i]=tt;} return L; }
// ---------------------------------------------------------------- memo + derivation nodes
typedef struct { int type; /*1 leaf,2 finite,3 split*/ World W; int nch; int *ch; int ylen; int Y[MAXR]; int c,cp; int clen; signed char*chain; } Node;
static Node*nodes; static int nnodes, capnodes;
static int new_node(void){ if(nnodes==capnodes){capnodes=capnodes?2*capnodes:1024; nodes=realloc(nodes,capnodes*sizeof(Node));} memset(&nodes[nnodes],0,sizeof(Node)); return nnodes++; }
typedef struct { u64 h1; unsigned int h2; int proofnode; signed char leafst; signed char faild; } Ent;
// lossy fixed-size memo (cache only: eviction costs recomputation, never soundness)
static Ent*tab; static size_t tabcap, tabn; static long st_evict=0;
static u64 khash2(const Key*k){u64 h=0x84222325cbf29ce4ULL; for(int i=0;i<k->len;i++){h=(h^k->b[i])*0x100000001b3ULL; h^=h>>29;} return h^0x5bd1e995ULL;}
static Ent* lookup(const World*W){ Key k; wkey(W,&k); u64 h1=khash(&k)|1ULL; unsigned int h2=(unsigned int)khash2(&k);
  if(!tab){ int bits=getenv("MEMOBITS")?atoi(getenv("MEMOBITS")):24; tabcap=(size_t)1<<bits; tab=calloc(tabcap,sizeof(Ent)); }
  size_t h=h1&(tabcap-1); int victim=-1;
  for(int q=0;q<16;q++){ size_t s2=(h+q)&(tabcap-1);
    if(tab[s2].h1==0){ tab[s2].h1=h1; tab[s2].h2=h2; tab[s2].leafst=0; tab[s2].faild=-1; tab[s2].proofnode=-1; tabn++; return &tab[s2]; }
    if(tab[s2].h1==h1&&tab[s2].h2==h2) return &tab[s2];
    if(victim<0 && tab[s2].proofnode<0 && tab[s2].faild<1) victim=(int)q; }
  if(victim<0) victim=(int)(h1>>40)%16;
  size_t s2=(h+victim)&(tabcap-1); st_evict++;
  tab[s2].h1=h1; tab[s2].h2=h2; tab[s2].leafst=0; tab[s2].faild=-1; tab[s2].proofnode=-1; return &tab[s2]; }
static long st_leafcalls=0, st_splits=0;
// leaf status: 1 leaf, 2 finite, 3 none, 4 overflow.  (chains are recomputed at output time)
static int compute_leaf(const World*W,signed char**chainout,int*clen){
  Arrs A={0}; int M=valid_arrs(W,&A); int st;
  if(M<0){ st=4; }
  else { int X[MAXR]; for(int i=0;i<W->r;i++)X[i]=i; int sx=find_arr(&A,X), sp=find_arr(&A,W->xp);
    if(sx<0||sp<0){ fprintf(stderr,"X or X' not valid?!\n"); exit(3);}
    int *chain=malloc(sizeof(int)*(M+1)); int L=leaf_bfs(W,&A,sx,sp,chain,0,0);
    if(L){ st=1; if(chainout){ *chainout=malloc((size_t)L*W->r); *clen=L; for(int i=0;i<L;i++) memcpy(*chainout+(size_t)i*W->r, A.a+(size_t)chain[i]*W->r, W->r);} }
    else { int allp=1; for(int i=0;i<W->r;i++) if(W->kind[i]) allp=0; st= (allp && W->r<=FINITE)?2:3; }
    free(chain); }
  arrs_free(&A); return st; }
static int leaf_status(const World*W,int*nodeout){
  Ent*e=lookup(W); *nodeout=-1; if(e->leafst) return e->leafst;
  st_leafcalls++; int st=compute_leaf(W,0,0);
  e=lookup(W); e->leafst=st; return st; }
static int leaf_node(const World*W,int st){ int id=new_node(); nodes[id].type= st==1?1:2; nodes[id].W=*W; return id; }
// ---------------------------------------------------------------- prover
typedef struct { World ch[512]; int leafnode[512]; int st[512]; int n; int nf; int bad; const World*parent; Key pk; int depth; int maxfail; int failfast; } Collect;
static int collect_cb(const World*ch,void*ctx){ Collect*C=ctx; Key k; wkey(ch,&k); if(keq(&k,&C->pk)){C->bad=1;return 1;}
  if(C->n>=512){C->bad=1;return 1;}
  int nd; int st=leaf_status(ch,&nd); if(st==4){C->bad=1;return 1;}
  C->ch[C->n]=*ch; C->leafnode[C->n]=nd; C->st[C->n]=st; C->n++;
  if(st==3){ C->nf++; if(C->failfast && C->depth==1){C->bad=1;return 1;} if(C->nf>C->maxfail){C->bad=1;return 1;} }
  return 0; }
static int prove(const World*W,int depth);
typedef struct { int Y[MAXR]; int ylen; int c,cp; } Cand;
static Cand*cands; static int ncand, capcand;
static void add_cand(const int*Y,int L,int c,int cp){ if(ncand==capcand){capcand=capcand?2*capcand:4096; cands=realloc(cands,capcand*sizeof(Cand));} memcpy(cands[ncand].Y,Y,L*sizeof(int)); cands[ncand].ylen=L; cands[ncand].c=c; cands[ncand].cp=cp; ncand++; }
static int perm_rec(int*perm,int k,int r,int*used,const World*W,int (*Ys)[MAXR],int*nY,int cap){
  if(*nY>=cap) return 0;
  if(k==r){ // all sign choices for segments
    int segpos[MAXR],ns=0; for(int t=0;t<r;t++) if(W->kind[perm[t]]) segpos[ns++]=t;
    for(int m=0;m<(1<<ns)&&*nY<cap;m++){ for(int t=0;t<r;t++) Ys[*nY][t]=perm[t]; for(int q=0;q<ns;q++) if((m>>q)&1) Ys[*nY][segpos[q]]=~perm[segpos[q]]; (*nY)++; }
    return 0; }
  for(int i=0;i<r;i++) if(!used[i]){ used[i]=1; perm[k]=i; perm_rec(perm,k+1,r,used,W,Ys,nY,cap); used[i]=0; }
  return 0; }
static int build_cands_all(const World*W,Cand**out){
  int r=W->r; int cap=2000000; int (*Ys)[MAXR]=malloc(sizeof(int)*MAXR*(size_t)cap); int nY=0; int perm[MAXR],used[MAXR]={0};
  perm_rec(perm,0,r,used,W,Ys,&nY,cap);
  int toks[MAXR+2], nt=0; toks[nt++]=TOKF; toks[nt++]=TOKL; for(int i=0;i<r;i++) if(!W->kind[i]) toks[nt++]=i;
  ncand=0; for(int i=0;i<nY;i++) for(int a=0;a<nt;a++) for(int b=0;b<nt;b++) add_cand(Ys[i],r,toks[a],toks[b]);
  free(Ys); Cand*cc=malloc(sizeof(Cand)*(ncand+1)); memcpy(cc,cands,sizeof(Cand)*ncand); *out=cc; return ncand; }
static int build_cands(const World*W,Cand**out){
  Arrs A={0}; int M=valid_arrs(W,&A); if(M<0){arrs_free(&A);return -1;}
  int X[MAXR]; for(int i=0;i<W->r;i++)X[i]=i; int sx=find_arr(&A,X), sp=find_arr(&A,W->xp);
  int *comp=malloc(sizeof(int)*M), nc=0, *comp2=malloc(sizeof(int)*M), nc2=0, dummy[1];
  int *ch=malloc(sizeof(int)*(M+1)); leaf_bfs(W,&A,sx,-5,ch,comp,&nc); // st=-5: full component
  char*in=calloc(M,1); for(int i=0;i<nc;i++) in[comp[i]]=1;
  int order[M+1]; int no=0; for(int i=0;i<nc;i++) order[no++]=comp[i];
  if(!in[sp]){ leaf_bfs(W,&A,sp,-5,ch,comp2,&nc2); for(int i=0;i<nc2;i++) if(!in[comp2[i]]){in[comp2[i]]=1; order[no++]=comp2[i];} }
  if(ALLY) for(int i=0;i<M;i++) if(!in[i]){in[i]=1; order[no++]=i;}
  // Y list (with shifts)
  int r=W->r; int nY=0; int (*Ys)[MAXR]=malloc(sizeof(int)*MAXR*(size_t)(no*(SHIFTY?r:1)+1));
  for(int i=0;i<no;i++){ for(int t=0;t<r;t++) Ys[nY][t]=A.a[(size_t)order[i]*r+t]; nY++; }
  if(SHIFTY){ int base=nY; for(int i=0;i<base;i++) for(int s=1;s<r;s++){ int z[MAXR]; for(int t=0;t<r;t++) z[t]=Ys[i][(t+s)%r];
        int dup=0; for(int j=0;j<nY;j++){ if(!memcmp(Ys[j],z,r*sizeof(int))){dup=1;break;} } if(!dup){ memcpy(Ys[nY],z,r*sizeof(int)); nY++; } } }
  // token pairs
  int toks[MAXR+2], nt=0; toks[nt++]=TOKF; toks[nt++]=TOKL; for(int i=0;i<r;i++) if(!W->kind[i]) toks[nt++]=i;
  int pa[ (MAXR+2)*(MAXR+2)+8 ][2]; int np=0;
  int pref[4][2]={{TOKF,TOKL},{TOKF,TOKF},{TOKL,TOKF},{TOKL,TOKL}}; for(int k=0;k<4;k++){pa[np][0]=pref[k][0];pa[np][1]=pref[k][1];np++;}
  for(int a=0;a<nt;a++)for(int b=0;b<nt;b++){ int dup=0; for(int k=0;k<4;k++) if(pref[k][0]==toks[a]&&pref[k][1]==toks[b]) dup=1; if(!dup){pa[np][0]=toks[a];pa[np][1]=toks[b];np++;} }
  ncand=0; for(int i=0;i<nY;i++) for(int k=0;k<np;k++) add_cand(Ys[i],r,pa[k][0],pa[k][1]);
  free(Ys); free(comp); free(comp2); free(ch); free(in); arrs_free(&A);
  Cand*cc=malloc(sizeof(Cand)*(ncand+1)); memcpy(cc,cands,sizeof(Cand)*ncand); *out=cc; return ncand; }
static int make_split(const World*W,const Cand*cd,Collect*C,int*subs){
  int id=new_node(); Node*nd=&nodes[id]; nd->type=3; nd->W=*W; nd->ylen=cd->ylen; memcpy(nd->Y,cd->Y,cd->ylen*sizeof(int)); nd->c=cd->c; nd->cp=cd->cp; nd->nch=C->n; nd->ch=malloc(sizeof(int)*C->n); memcpy(nd->ch,subs,sizeof(int)*C->n); return id; }
static Collect* new_collect(void){ return malloc(sizeof(Collect)); }
static int prove(const World*W,int depth){
  Ent*e=lookup(W); if(e->proofnode>=0) return e->proofnode; if(e->faild>=depth) return -1;
  int nd; int st=leaf_status(W,&nd);
  if(st==1||st==2){ nd=leaf_node(W,st); e=lookup(W); e->proofnode=nd; return nd; }
  if(st==4||depth==0){ e=lookup(W); if(e->faild<depth)e->faild=depth; return -1; }
  Cand*cd; int nc;
  if(TOPALL && depth==CURTOP){ nc=build_cands_all(W,&cd); fprintf(stderr,"top-level: %d candidate splits (all orderings)\n",nc); }
  else nc=build_cands(W,&cd);
  if(nc<0){ e=lookup(W); e->faild=depth; return -1; }
  Key wk; wkey(W,&wk); int result=-1;
  Collect*C=new_collect();
  if(depth>=2 && BESTFIRST){
    // score candidates
    typedef struct { int nf,n,idx; } Sc; Sc*sc=malloc(sizeof(Sc)*nc); int ns=0;
    u64 *sigs=malloc(sizeof(u64)*nc);
    for(int i=0;i<nc;i++){ st_splits++; C->n=0;C->nf=0;C->bad=0;C->pk=wk;C->depth=depth;C->maxfail=BFMAX;C->failfast=0;
      split_children(W,cd[i].Y,cd[i].ylen,cd[i].c,cd[i].cp,collect_cb,C); if(C->bad) continue;
      u64 sig=0; for(int j=0;j<C->n;j++){Key k; wkey(&C->ch[j],&k); sig+=khash(&k)*0x9E3779B97F4A7C15ULL;}
      int dup=0; for(int j=0;j<ns;j++) if(sigs[j]==sig){dup=1;break;} if(dup) continue;
      sigs[ns]=sig; sc[ns].nf=C->nf; sc[ns].n=C->n; sc[ns].idx=i; ns++; }
    // sort
    for(int a=1;a<ns;a++){ Sc t=sc[a]; int b=a-1; while(b>=0 && (sc[b].nf>t.nf || (sc[b].nf==t.nf && (sc[b].n>t.n || (sc[b].n==t.n && sc[b].idx>t.idx))))){sc[b+1]=sc[b];b--;} sc[b+1]=t; }
    for(int s=0;s<ns && result<0;s++){ int i=sc[s].idx; C->n=0;C->nf=0;C->bad=0;C->pk=wk;C->depth=depth;C->maxfail=1<<30;C->failfast=0;
      split_children(W,cd[i].Y,cd[i].ylen,cd[i].c,cd[i].cp,collect_cb,C); if(C->bad) continue;
      int *subs=malloc(sizeof(int)*(C->n+1)); int ok=1;
      Collect*Csave=malloc(sizeof(Collect)); *Csave=*C;
      for(int j=0;j<Csave->n;j++){ if(Csave->st[j]!=3){subs[j]=-1-Csave->st[j];continue;} int d=prove(&Csave->ch[j],depth-1); if(d<0){ok=0;break;} subs[j]=d; }
      if(ok){ for(int j=0;j<Csave->n;j++) if(subs[j]<0) subs[j]=leaf_node(&Csave->ch[j],-1-subs[j]); result=make_split(W,&cd[i],Csave,subs); }
      free(subs); free(Csave); }
    free(sc); free(sigs);
  } else {
    for(int i=0;i<nc && result<0;i++){ st_splits++; C->n=0;C->nf=0;C->bad=0;C->pk=wk;C->depth=depth;C->maxfail=1<<30;C->failfast=1;
      split_children(W,cd[i].Y,cd[i].ylen,cd[i].c,cd[i].cp,collect_cb,C); if(C->bad) continue;
      int *subs=malloc(sizeof(int)*(C->n+1)); int ok=1; Collect*Csave=malloc(sizeof(Collect)); *Csave=*C;
      for(int j=0;j<Csave->n;j++){ if(Csave->st[j]!=3){subs[j]=-1-Csave->st[j];continue;} int d=prove(&Csave->ch[j],depth-1); if(d<0){ok=0;break;} subs[j]=d; }
      if(ok){ for(int j=0;j<Csave->n;j++) if(subs[j]<0) subs[j]=leaf_node(&Csave->ch[j],-1-subs[j]); result=make_split(W,&cd[i],Csave,subs); }
      free(subs); free(Csave); }
  }
  free(C); free(cd);
  e=lookup(W); if(result>=0) e->proofnode=result; else if(e->faild<depth) e->faild=depth;
  return result; }
// ---------------------------------------------------------------- I/O
static void jworld(FILE*f,const World*W){ fprintf(f,"[\""); for(int i=0;i<W->r;i++) fputc(W->kind[i]?'S':'P',f); fprintf(f,"\",[");
  for(int i=0;i<W->r;i++) fprintf(f,"%s%d",i?",":"",W->xp[i]); fprintf(f,"],[");
  int first=1; for(int i=0;i<W->r;i++) for(int j=i+1;j<W->r;j++) if((W->E[i]>>j)&1){fprintf(f,"%s[%d,%d]",first?"":",",i,j);first=0;}
  fprintf(f,"],["); first=1; for(int i=0;i<W->r;i++) for(int j=i+1;j<W->r;j++) if((W->N[i]>>j)&1){fprintf(f,"%s[%d,%d]",first?"":",",i,j);first=0;}
  fprintf(f,"],["); first=1; for(int i=0;i<W->r;i++) if((W->T0>>i)&1){fprintf(f,"%s%d",first?"":",",i);first=0;} fprintf(f,"]");
  if(W->M0||W->A0){ fprintf(f,",["); first=1; for(int i=0;i<W->r;i++) if((W->M0>>i)&1){fprintf(f,"%s%d",first?"":",",i);first=0;} fprintf(f,"]"); }
  if(W->A0){ fprintf(f,",["); first=1; for(int i=0;i<W->r;i++) if((W->A0>>i)&1){fprintf(f,"%s%d",first?"":",",i);first=0;} fprintf(f,"]"); }
  fprintf(f,"]"); }
static void jtok(FILE*f,int t){ if(t==TOKF)fprintf(f,"\"F\""); else if(t==TOKL)fprintf(f,"\"L\""); else fprintf(f,"%d",t); }
static void jnode(FILE*f,int id){ Node*nd=&nodes[id]; fprintf(f,"{\"w\":"); jworld(f,&nd->W);
  if(nd->type==2){fprintf(f,",\"t\":\"finite\"}");return;}
  if(nd->type==1){ if(!nd->chain){ int st=compute_leaf(&nd->W,&nd->chain,&nd->clen); if(st!=1){fprintf(stderr,"leaf recompute failed\n");exit(4);} }
    fprintf(f,",\"t\":\"leaf\",\"chain\":["); for(int i=0;i<nd->clen;i++){ fprintf(f,"%s[",i?",":""); for(int t=0;t<nd->W.r;t++) fprintf(f,"%s%d",t?",":"",nd->chain[(size_t)i*nd->W.r+t]); fprintf(f,"]"); } fprintf(f,"]}"); return; }
  fprintf(f,",\"t\":\"split\",\"Y\":["); for(int t=0;t<nd->ylen;t++) fprintf(f,"%s%d",t?",":"",nd->Y[t]); fprintf(f,"],\"c\":"); jtok(f,nd->c); fprintf(f,",\"cp\":"); jtok(f,nd->cp);
  fprintf(f,",\"ch\":["); for(int i=0;i<nd->nch;i++){ if(i)fputc(',',f); jnode(f,nd->ch[i]); } fprintf(f,"]}"); }
static int depth_of(int id){ Node*nd=&nodes[id]; if(nd->type!=3) return 0; int m=0; for(int i=0;i<nd->nch;i++){int d=depth_of(nd->ch[i]); if(d>m)m=d;} return m+1; }
static int read_world(FILE*f,World*W){ // r kinds(r chars) xp(r ints) nE pairs nN pairs nT items
  int r; if(fscanf(f,"%d",&r)!=1) return 0; memset(W,0,sizeof *W); W->r=r; char ks[MAXR+2]; if(fscanf(f,"%s",ks)!=1) return 0; for(int i=0;i<r;i++) W->kind[i]= ks[i]=='S';
  for(int i=0;i<r;i++) if(fscanf(f,"%d",&W->xp[i])!=1) return 0;
  int ne; if(fscanf(f,"%d",&ne)!=1)return 0; for(int k=0;k<ne;k++){int a,b; if(fscanf(f,"%d %d",&a,&b)!=2)return 0; addE(W,a,b);}
  int nn; if(fscanf(f,"%d",&nn)!=1)return 0; for(int k=0;k<nn;k++){int a,b; if(fscanf(f,"%d %d",&a,&b)!=2)return 0; addN(W,a,b);}
  int nt; if(fscanf(f,"%d",&nt)!=1)return 0; for(int k=0;k<nt;k++){int a; if(fscanf(f,"%d",&a)!=1)return 0; W->T0|=1ULL<<a;}
  for(int rep=0;rep<2;rep++){ long pos=ftell(f); char tok[8]; if(fscanf(f,"%7s",tok)==1 && (tok[0]=='M'||tok[0]=='A') && tok[1]==0){ int nm; if(fscanf(f,"%d",&nm)!=1) return 0; for(int k=0;k<nm;k++){int a; if(fscanf(f,"%d",&a)!=1) return 0; if(tok[0]=='M') W->M0|=1ULL<<a; else W->A0|=1ULL<<a;} } else { fseek(f,pos,SEEK_SET); break; } }
  wnorm(W); return 1; }
static void wprint(FILE*f,const World*W){ for(int i=0;i<W->r;i++){ int s=W->xp[i]; (void)s; } jworld(f,W); }
static int diag_world(const World*W,int dsub,int top){
  Cand*cd; int nc= TOPALL? build_cands_all(W,&cd) : build_cands(W,&cd); if(nc<0) return -1;
  Key wk; wkey(W,&wk); Collect*C=malloc(sizeof(Collect));
  int best=1<<30; int shown=0;
  typedef struct { int nf,idx; } Sc; Sc*sc=malloc(sizeof(Sc)*nc); int ns=0;
  for(int i=0;i<nc;i++){ C->n=0;C->nf=0;C->bad=0;C->pk=wk;C->depth=2;C->maxfail=(getenv("DMAXF")?atoi(getenv("DMAXF")):4);C->failfast=0;
    split_children(W,cd[i].Y,cd[i].ylen,cd[i].c,cd[i].cp,collect_cb,C); if(C->bad) continue;
    if(getenv("NONVAC")){ // count parent's facts between points
      int pe=0,pn=0; for(int a=0;a<W->r;a++){pe+=__builtin_popcountll(W->E[a]); pn+=__builtin_popcountll(W->N[a]);}
      int vac=0; for(int j=0;j<C->n;j++){ int ce=0,cn=0; const World*X=&C->ch[j];
        // new junction edges from refinement are not 'facts': count only E pairs not junctions of X/X'
        World tmpw=*X; for(int a=0;a<X->r;a++){tmpw.E[a]=0;} wnorm(&tmpw);
        for(int a=0;a<X->r;a++){ce+=__builtin_popcountll(X->E[a]&~tmpw.E[a]); cn+=__builtin_popcountll(X->N[a]);}
        World tp=*W; for(int a=0;a<W->r;a++){tp.E[a]=0;} wnorm(&tp); int pe2=0; for(int a=0;a<W->r;a++) pe2+=__builtin_popcountll(W->E[a]&~tp.E[a]);
        if(ce<=pe2 && cn<=pn) {vac=1;break;} }
      if(vac) continue; }
    int nf=0; for(int j=0;j<C->n;j++){ if(C->st[j]!=3) continue; if(prove(&C->ch[j],dsub)<0) nf++; }
    sc[ns].nf=nf; sc[ns].idx=i; ns++; if(nf<best) best=nf; }
  fprintf(stderr,"DIAG: %d candidates, %d nonvacuous with <=4 leaf-failures, best #children failing at depth %d: %d\n",nc,ns,dsub,best);
  for(int s=0;s<ns && shown<top;s++){ if(sc[s].nf!=best) continue; int i=sc[s].idx; shown++;
    C->n=0;C->nf=0;C->bad=0;C->pk=wk;C->depth=2;C->maxfail=1<<30;C->failfast=0;
    split_children(W,cd[i].Y,cd[i].ylen,cd[i].c,cd[i].cp,collect_cb,C);
    fprintf(stderr,"  split Y="); for(int t=0;t<cd[i].ylen;t++) fprintf(stderr,"%d ",cd[i].Y[t]); fprintf(stderr," c=%d cp=%d\n",cd[i].c,cd[i].cp);
    for(int j=0;j<C->n;j++){ if(C->st[j]!=3) continue; if(prove(&C->ch[j],dsub)>=0) continue; fprintf(stderr,"     FAILCHILD "); jworld(stderr,&C->ch[j]); fprintf(stderr,"\n"); } }
  free(C); free(sc); free(cd); return best; }
int main(int argc,char**argv){
  if(getenv("DIAG")){ int dsub=atoi(getenv("DIAG")); FILE*in=fopen(argv[1],"r"); World W; KSTEP=atoi(argv[4]); SI=atoi(argv[5]); if(argc>12)TOPALL=atoi(argv[12]); if(getenv("ROTB")) ROTB=1; if(getenv("UNIVB")) UNIVB=1; if(getenv("A2O")) A2O=1; if(getenv("IND")) IND=1; if(getenv("TWS")) TWS=atoi(getenv("TWS")); if(getenv("LEX")) LEX=1; BFMAX=12; while(read_world(in,&W)) diag_world(&W,dsub,6); return 0; }
  // usage: cprove in.txt out.json maxdepth kstep si(0/1) [shift allY bestfirst bfmax finite arrcap]
  if(argc<6){fprintf(stderr,"usage\n");return 1;}
  FILE*in=fopen(argv[1],"r"); FILE*out=fopen(argv[2],"w"); int maxd=atoi(argv[3]); KSTEP=atoi(argv[4]); SI=atoi(argv[5]);
  if(argc>6)SHIFTY=atoi(argv[6]); if(argc>7)ALLY=atoi(argv[7]); if(argc>8)BESTFIRST=atoi(argv[8]); if(argc>9)BFMAX=atoi(argv[9]); if(argc>10)FINITE=atoi(argv[10]); if(argc>11)ARRCAP=atoi(argv[11]); if(argc>12)TOPALL=atoi(argv[12]); if(getenv("ROTB")) ROTB=1; if(getenv("UNIVB")) UNIVB=1; if(getenv("A2O")) A2O=1; if(getenv("IND")) IND=1; if(getenv("TWS")) TWS=atoi(getenv("TWS")); if(getenv("LEX")) LEX=1;
  fprintf(out,"{\"step_k\":%d,\"si\":%s,\"roots\":[",KSTEP,SI?"\"si\"":"null"); int firstroot=1; int nroot=0, nfail=0; int hist[16]={0};
  World W; char failbuf[1<<20]; int fb=0; failbuf[0]=0;
  while(read_world(in,&W)){
    int res=-1; for(int d=0;d<=maxd && res<0;d++){ CURTOP= TOPALL? maxd : -1; if(TOPALL && d<maxd) continue; res=prove(&W,d); }
    if(res>=0){ fprintf(out,"%s{\"idx\":%d,\"world\":",firstroot?"":",",nroot+nfail); jworld(out,&W); fprintf(out,",\"cert\":"); jnode(out,res); fprintf(out,"}"); firstroot=0; int dp=depth_of(res); if(dp<16)hist[dp]++; }
    else { nfail++; fb+=snprintf(failbuf+fb,sizeof(failbuf)-fb,"%s%d",fb?",":"",nroot+nfail-1); }
    nroot+= res>=0; fprintf(stderr,"world %d: %s depth %d (leafcalls %ld splits %ld nodes %d evict %ld)\n",nroot+nfail-1,res>=0?"PROVED":"FAIL",res>=0?depth_of(res):-1,st_leafcalls,st_splits,nnodes,st_evict); fflush(out);
  }
  fprintf(out,"],\"fails\":[%s]}\n",failbuf); fclose(out);
  fprintf(stderr,"SUMMARY proved=%d failed=%d depth-hist:",nroot,nfail); for(int d=0;d<8;d++) fprintf(stderr," %d:%d",d,hist[d]); fprintf(stderr,"\n");
  return 0; }
