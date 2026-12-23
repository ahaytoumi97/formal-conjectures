// Erdos Problem 51, brute force.  For every totient a <= A = N/RB: the least preimage n_a, the records of
// n_a/a, and which of the primes 2,3,5,7,11,13,17,19 divide EVERY preimage of a.
// Complete for N = 1.3e9, RB = 6.5: a preimage n of a <= 2e8 has omega(n) <= 9, so n/phi(n) < 6.08 and n <= N.
// Build and run (about 6.5 GB of memory, 25 s):   cc -O2 -o sieve51 test_erdos51_sieve.c && ./sieve51 1300000000 6.5
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static const int P[8]={2,3,5,7,11,13,17,19};
int main(int argc,char**argv){
  uint64_t N = strtoull(argv[1],0,10);
  double RB = atof(argv[2]);
  uint64_t A = (uint64_t)(N/RB);
  uint32_t *phi = malloc((N+1)*sizeof(uint32_t));
  if(!phi){fprintf(stderr,"oom\n");return 1;}
  for(uint64_t i=0;i<=N;i++) phi[i]=(uint32_t)i;
  for(uint64_t p=2;p<=N;p++) if(phi[p]==p){ for(uint64_t k=p;k<=N;k+=p) phi[k]-=phi[k]/p; }
  uint32_t *mn = calloc(A+1,sizeof(uint32_t));
  uint8_t *g = calloc(A+1,1);      // bit i set: some preimage NOT divisible by P[i]
  uint8_t *cnt = calloc(A+1,1);    // number of preimages (saturating)
  for(uint64_t n=N;n>=1;n--){ uint32_t a=phi[n]; if(a<=A){ mn[a]=(uint32_t)n; if(cnt[a]<255) cnt[a]++;
      uint8_t f=0; for(int i=0;i<8;i++) if(n%P[i]) f|=(1<<i); g[a]|=f; } }
  free(phi);
  uint64_t tally[256]; memset(tally,0,sizeof tally);
  uint64_t first[256]; memset(first,0,sizeof first);
  uint64_t ntot=0;
  for(uint64_t a=1;a<=A;a++) if(mn[a]){ ntot++; uint8_t F=(uint8_t)~g[a]; tally[F]++; if(!first[F]) first[F]=a; }
  printf("totients <= %llu: %llu\n",(unsigned long long)A,(unsigned long long)ntot);
  double best=0;
  for(uint64_t a=1;a<=A;a++) if(mn[a]){ double r=(double)mn[a]/a; if(r>best+1e-12){best=r;
      printf("record a=%llu n_a=%u ratio=%.9f\n",(unsigned long long)a,mn[a],r);} }
  // superset sums
  for(int m=1;m<256;m++){ int pc=__builtin_popcount(m); if(pc>3) continue;
    uint64_t s=0, fa=0; for(int F=0;F<256;F++) if((F&m)==m){ s+=tally[F]; if(first[F] && (!fa||first[F]<fa)) fa=first[F]; }
    uint64_t k=1; for(int i=0;i<8;i++) if(m>>i&1) k*=P[i];
    if(pc==1 || s>0) printf("k=%llu (primes=%d): count=%llu first_a=%llu n_a=%u\n",(unsigned long long)k,pc,(unsigned long long)s,(unsigned long long)fa, fa?mn[fa]:0);
  }
  // list every totient whose forced set has >= 2 of these primes (cap output)
  int shown=0;
  for(uint64_t a=1;a<=A && shown<400;a++) if(mn[a]){ uint8_t F=(uint8_t)~g[a]; if(__builtin_popcount(F)>=2){
      printf("MULTI a=%llu n_a=%u npre=%d forced=",(unsigned long long)a,mn[a],cnt[a]); for(int i=0;i<8;i++) if(F>>i&1) printf("%d ",P[i]); printf(" ratio=%.6f\n",(double)mn[a]/a); shown++; } }
  return 0;
}
