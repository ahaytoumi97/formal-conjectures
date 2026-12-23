// Erdos Problem 51, forced odd primes.  For every totient a <= A = N/RB, compute G(a) = gcd of ALL n with
// phi(n) = a.  A prime divides every preimage of a iff it divides G(a).
// Complete for N = 1.3e9, RB = 6.5: a preimage n of a <= 2e8 has omega(n) <= 9, so n/phi(n) < 6.12 and n <= N.
// Prints every totient whose G(a) has at least K odd prime factors (K = argv[3], default 3), a tally, and
// summary statistics over the totients with at least three forced odd primes.
// Build and run (about 6 GB of memory, two to three minutes):
//   cc -O2 -o triples51 test_erdos51_triples.c && ./triples51 1300000000 6.5 3 [max lines, default 300]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint32_t gcd32(uint32_t a,uint32_t b){ while(b){ uint32_t t=a%b; a=b; b=t; } return a; }
static int factor(uint64_t n,uint64_t*p,int*e){ int k=0;
  for(uint64_t d=2; d*d<=n; d+=(d==2?1:2)) if(n%d==0){ p[k]=d; e[k]=0; while(n%d==0){ n/=d; e[k]++; } k++; }
  if(n>1){ p[k]=n; e[k]=1; k++; } return k; }
static void show(uint64_t n){ uint64_t p[16]; int e[16]; int k=factor(n,p,e);
  for(int i=0;i<k;i++){ if(i) printf("."); printf("%llu",(unsigned long long)p[i]); if(e[i]>1) printf("^%d",e[i]); } }
int main(int argc,char**argv){
  uint64_t N = strtoull(argv[1],0,10);
  double RB = atof(argv[2]);
  int K = argc>3 ? atoi(argv[3]) : 3; int CAP = argc>4 ? atoi(argv[4]) : 300;
  uint64_t A = (uint64_t)(N/RB);
  uint32_t *phi = malloc((N+1)*sizeof(uint32_t));
  if(!phi){ fprintf(stderr,"oom\n"); return 1; }
  for(uint64_t i=0;i<=N;i++) phi[i]=(uint32_t)i;
  for(uint64_t p=2;p<=N;p++) if(phi[p]==p){ for(uint64_t k=p;k<=N;k+=p) phi[k]-=phi[k]/p; }
  uint32_t *G  = calloc(A+1,sizeof(uint32_t));   // gcd of the fibre (0 = not a totient)
  uint32_t *mn = calloc(A+1,sizeof(uint32_t));   // least preimage
  for(uint64_t n=N;n>=1;n--){ uint32_t a=phi[n]; if(a<=A){ mn[a]=(uint32_t)n; G[a]=gcd32(G[a],(uint32_t)n); } }
  free(phi);
  uint64_t ntot=0, tally[12]; memset(tally,0,sizeof tally);
  uint64_t firstk[12]; memset(firstk,0,sizeof firstk);
  int shown=0;
  uint64_t c3=0,f3=0,c5=0,c7=0,c7x=0,f7=0,csmall=0,cneq=0,ceven=0,amin=0,gmin=0,arho=0,grho=0,pmin=~0ULL; double rho=0;
  for(uint64_t a=1;a<=A;a++) if(G[a]){ ntot++;
    uint64_t g=G[a]; while(!(g&1)) g>>=1;
    int w=0;
    if(g>1){ uint64_t p[16]; int e[16]; w=factor(g,p,e); }
    tally[w]++; if(!firstk[w]) firstk[w]=a;
    if(w>=3){ uint64_t p[16]; int e[16]; int k=factor(g,p,e); double r=1; int has179=0, small=0;
      for(int i=0;i<k;i++){ r*=(double)p[i]/(p[i]-1); if(p[i]==179) has179=1; if(p[i]<11) small++; }
      if(p[0]==3){ c3++; if(!f3) f3=a; }
      for(int i=0;i<k;i++){ if(p[i]==5) c5++; if(p[i]==7){ c7++; if(!f7) f7=a; if(!has179) c7x++; } }
      if(small>=2) csmall++;
      if(p[k-1]<pmin){ pmin=p[k-1]; amin=a; gmin=G[a]; }
      if(r>rho){ rho=r; arho=a; grho=G[a]; }
      if(mn[a]!=G[a]) cneq++; if(!(G[a]&1)) ceven++; }
    if(w>=K && shown<CAP){ shown++;
      printf("FORCED%d a=%llu = ",w,(unsigned long long)a); show(a);
      printf("  G=%u = ",G[a]); show(G[a]);
      printf("  n_a=%u = ",mn[a]); show(mn[a]);
      printf("  ratio=%.6f\n",(double)mn[a]/a); } }
  printf("totients <= %llu: %llu\n",(unsigned long long)A,(unsigned long long)ntot);
  for(int w=0;w<12;w++) if(tally[w]) printf("odd forced primes = %d: count=%llu first_a=%llu\n",w,
      (unsigned long long)tally[w],(unsigned long long)firstk[w]);
  printf("at least three forced odd primes: %llu totients\n",(unsigned long long)(ntot-tally[0]-tally[1]-tally[2]));
  printf("  3 forced: %llu (first a=%llu); 5 forced: %llu; 7 forced: %llu (first a=%llu; without 179: %llu)\n",
    (unsigned long long)c3,(unsigned long long)f3,(unsigned long long)c5,(unsigned long long)c7,(unsigned long long)f7,(unsigned long long)c7x);
  printf("  two forced primes below 11: %llu; G even: %llu; least preimage != G: %llu\n",
    (unsigned long long)csmall,(unsigned long long)ceven,(unsigned long long)cneq);
  printf("  least value of the largest forced prime: %llu at a=%llu, G=",(unsigned long long)pmin,(unsigned long long)amin); show(gmin);
  printf("\n  largest prod p/(p-1) over forced odd primes: %.5f at a=%llu, G=",rho,(unsigned long long)arho); show(grho); printf("\n");
  return 0;
}
