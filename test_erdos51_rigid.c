// Erdos Problem 51, exhaustive search.  Exact n_a/a for all a = 2^X * m, m odd in [lo,hi] with
// (m/2) mod step == res, 1 <= X <= U, by dynamic programming on the support formulation:
// every prime q | n has q-1 | a, so q = 2^u d + 1 with d | m.
// Build:  cc -O2 -o rigid51 test_erdos51_rigid.c -lm
// Run:    ./rigid51 lo hi step res U thr maxD     (prints "R ratio m= X=" for ratio >= thr, then a summary)
// Example, all odd m < 8388000 on 10 cores:  for r in 0 .. 9:  ./rigid51 1 8388000 10 $r 40 2.03 4096
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulmod(u64 a,u64 b,u64 n){return (u64)((u128)a*b%n);}
static u64 powmod(u64 a,u64 e,u64 n){u64 r=1;a%=n;while(e){if(e&1)r=mulmod(r,a,n);a=mulmod(a,a,n);e>>=1;}return r;}
static const int SP[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
static int is_prime(u64 n){
  if(n<2)return 0; if(n%2==0)return n==2;
  for(int i=0;i<24;i++){ if(n%SP[i]==0) return n==(u64)SP[i]; }
  if(n<97*97) return 1;
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  static const u64 B[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ u64 a=B[i]%n; if(!a)continue; u64 x=powmod(a,d,n); if(x==1||x==n-1)continue;
    int ok=0; for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0; }
  return 1; }
#define MAXK 10
#define MAXD 4096
#define MAXU 44
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int step=atoi(argv[3]), res=atoi(argv[4]);
  int U=atoi(argv[5]); double thr=atof(argv[6]); int maxD=atoi(argv[7]);
  uint32_t *spf=malloc((hi+1)*sizeof(uint32_t));
  for(u64 i=0;i<=hi;i++)spf[i]=0;
  for(u64 i=2;i<=hi;i++) if(!spf[i]){ for(u64 j=i;j<=hi;j+=i) if(!spf[j]) spf[j]=(uint32_t)i; }
  static double f[(MAXU+1)*MAXD]; static u64 dv[MAXD]; static unsigned char dig[MAXD][MAXK];
  static int iu[MAXU*MAXD], ij[MAXU*MAXD]; static double iw[MAXU*MAXD];
  static double g[MAXU+1];
  const double INF=1e300, LN2=log(2.0);
  u64 cnt=0, skipped=0; double gbest=0; u64 gm=0; int gX=0;
  u64 hist[8]={0};
  for(u64 m=(lo|1); m<=hi; m+=2){
    if((int)((m/2)%step)!=res) continue;
    // factor
    u64 l[MAXK]; int b[MAXK]; int k=0; u64 t=m;
    while(t>1){ u64 p=spf[t]; int e=0; while(t%p==0){t/=p;e++;} l[k]=p;b[k]=e;k++; }
    int D=1; int stride[MAXK]; for(int i=0;i<k;i++){stride[i]=D; D*=b[i]+1;}
    if(D>maxD){skipped++;continue;}
    for(int j=0;j<D;j++){ u64 v=1; int jj=j; for(int i=0;i<k;i++){ int e=jj%(b[i]+1); jj/=(b[i]+1); dig[j][i]=(unsigned char)e; for(int q=0;q<e;q++) v*=l[i]; } dv[j]=v; }
    // support primes usable in n
    int usable[MAXK], su[MAXK], sj[MAXK];
    for(int i=0;i<k;i++){ usable[i]=0; u64 tt=l[i]-1; int u=__builtin_ctzll(tt); u64 d=tt>>u; if(u>U||u<1) continue;
      if(m%d) continue; int j=0; u64 dd=d; int ok=1; for(int q=0;q<k;q++){ int e=0; while(dd%l[q]==0){dd/=l[q];e++;} if(e>b[q]){ok=0;break;} j+=e*stride[q]; }
      if(!ok||dd!=1) continue; usable[i]=1; su[i]=u; sj[i]=j; }
    // items
    int ni=0;
    for(int j=0;j<D;j++){ u64 d=dv[j]; for(int u=1;u<=U;u++){ u64 q=(d<<u)+1;
        if(!is_prime(q)) continue; int issup=0; for(int i=0;i<k;i++) if(q==l[i]) issup=1; if(issup) continue;
        iu[ni]=u; ij[ni]=j; iw[ni]=log1p(1.0/(double)(q-1)); ni++; } }
    int NS=(U+1)*D; for(int s=0;s<NS;s++) f[s]=INF; f[0]=0;
    for(int it=0;it<ni;it++){ int u=iu[it], jq=ij[it]; double w=iw[it];
      for(int x=U-u;x>=0;x--){ double *fx=f+x*D, *fy=f+(x+u)*D;
        for(int j=D-1;j>=0;j--){ double v=fx[j]; if(v>=INF) continue; int ok=1; for(int i=0;i<k;i++) if(dig[j][i]+dig[jq][i]>b[i]){ok=0;break;} if(!ok) continue;
          if(v+w<fy[j+jq]) fy[j+jq]=v+w; } } }
    // combine
    double best[MAXU+1]; for(int X=0;X<=U;X++) best[X]=INF;
    int nus=0, ul[MAXK]; for(int i=0;i<k;i++) if(usable[i]) ul[nus++]=i;
    for(int T=0;T<(1<<nus);T++){ int inT[MAXK]={0}; int uT=0; int dT[MAXK]={0}; double wT=0; int ok=1;
      for(int a=0;a<nus;a++) if(T>>a&1){ int i=ul[a]; inT[i]=1; uT+=su[i]; wT+=log1p(1.0/(double)(l[i]-1)); for(int q=0;q<k;q++) dT[q]+=dig[sj[i]][q]; }
      for(int q=0;q<k;q++) if(dT[q]>b[q]) ok=0; if(!ok||uT>U) continue;
      for(int x=0;x<=U;x++){ double mn=INF; double *fx=f+x*D; for(int j=0;j<D;j++){ if(fx[j]>=mn) continue; int v=1; for(int q=0;q<k;q++){ int s=dig[j][q]+dT[q]; if(s>b[q]||(!inT[q]&&s!=b[q])){v=0;break;} } if(v) mn=fx[j]; } g[x]=mn; }
      double pm=INF;
      for(int X=uT;X<=U;X++){ double go=g[X-uT]; if(go<pm) pm=go; if(go<INF && wT+go<best[X]) best[X]=wT+go; if(pm<INF && LN2+wT+pm<best[X]) best[X]=LN2+wT+pm; } }
    for(int X=1;X<=U;X++){ if(best[X]>=INF) continue; cnt++; double r=exp(best[X]);
      if(r>2.0+1e-9) hist[0]++; if(r>2.001) hist[1]++; if(r>2.01) hist[2]++; if(r>2.02) hist[3]++; if(r>2.03) hist[4]++; if(r>2.04) hist[5]++; if(r>2.05) hist[6]++; if(r>2.1) hist[7]++;
      if(r>gbest){gbest=r;gm=m;gX=X;}
      if(r>=thr) printf("R %.9f m=%llu X=%d\n",r,(unsigned long long)m,X); }
  }
  printf("# range [%llu,%llu] res %d/%d U=%d: totients=%llu skipped_m=%llu best=%.9f at m=%llu X=%d\n",(unsigned long long)lo,(unsigned long long)hi,res,step,U,(unsigned long long)cnt,(unsigned long long)skipped,gbest,(unsigned long long)gm,gX);
  printf("# counts: >2:%llu >2.001:%llu >2.01:%llu >2.02:%llu >2.03:%llu >2.04:%llu >2.05:%llu >2.1:%llu\n",(unsigned long long)hist[0],(unsigned long long)hist[1],(unsigned long long)hist[2],(unsigned long long)hist[3],(unsigned long long)hist[4],(unsigned long long)hist[5],(unsigned long long)hist[6],(unsigned long long)hist[7]);
  return 0; }
