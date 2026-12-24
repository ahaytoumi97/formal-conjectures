/* Erdős Problem 51: scan for primes p that extend a base set B of odd primes to a strongly
   merge-free set, i.e. 1 + (p - 1) * prod_{d in G} (d - 1) is composite for every nonempty G in B.

   Build:  cc -O2 -o /tmp/recordscan test_erdos51_recordscan.c -I/opt/homebrew/include \
               -L/opt/homebrew/lib -lgmp -lm
   Usage:  recordscan LO HI MOD RES SAFE d1 d2 ... dk
           scans the primes p = RES (mod MOD) in [LO, HI]; with SAFE = 1 only primes p with
           (p - 1)/2 prime.  Prints each surviving p on its own line ("ext p").

   The base B should itself be strongly merge-free (not checked).  If B contains 3 and 5 and
   RES = 2 (mod 15), the groups that meet {3, 5} are composite by Lemma 4.1 of the preprint, and
   the caller may leave 3 and 5 out of B to save time.

   Verdicts.  A candidate is declared composite if it has a prime factor below 1000 (and exceeds
   it), or if mpz_probab_prime_p returns 0 (a proof of compositeness: it runs trial division,
   a base-210 Fermat-type strong test, and Miller-Rabin rounds, none of which rejects a prime).
   A candidate that passes is treated as prime and rejects p; such rejections are not proved,
   so a scan is a search, not an exhaustive census.  Survivors are re-checked with explicit
   certificates by search_world_record.py.  */
#include <gmp.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXB 16
#define NSMALL 167 /* the odd primes below 1000 */

static int small[NSMALL];
static int nb;
static uint64_t base[MAXB];
static int ng;
static mpz_t *gprod;     /* prod_{d in G} (d - 1) for G = 1..2^nb - 1 */
static uint16_t *gres;   /* gres[g * NSMALL + i] = gprod[g] mod small[i] */
static int *order;       /* G in increasing size of the product */

static int cmp_size(const void *a, const void *b) {
  return mpz_cmp(gprod[*(const int *)a], gprod[*(const int *)b]);
}

int main(int argc, char **argv) {
  if (argc < 7) {
    fprintf(stderr, "usage: %s LO HI MOD RES SAFE d1 ... dk\n", argv[0]);
    return 1;
  }
  uint64_t lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  uint64_t mod = strtoull(argv[3], 0, 10), res = strtoull(argv[4], 0, 10);
  int safe = atoi(argv[5]);
  nb = argc - 6;
  if (nb > MAXB) return 1;
  for (int i = 0; i < nb; i++) base[i] = strtoull(argv[6 + i], 0, 10);
  /* small primes 3..997 */
  int c = 0;
  for (int n = 3; c < NSMALL && n < 1000; n += 2) {
    int pr = 1;
    for (int d = 3; d * d <= n; d += 2)
      if (n % d == 0) { pr = 0; break; }
    if (pr) small[c++] = n;
  }
  ng = 1 << nb;
  gprod = malloc(sizeof(mpz_t) * ng);
  gres = malloc(sizeof(uint16_t) * ng * NSMALL);
  order = malloc(sizeof(int) * ng);
  mpz_init_set_ui(gprod[0], 1);
  for (int g = 1; g < ng; g++) {
    int low = __builtin_ctz(g);
    mpz_init(gprod[g]);
    mpz_mul_ui(gprod[g], gprod[g & (g - 1)], base[low] - 1);
    for (int i = 0; i < NSMALL; i++) gres[g * NSMALL + i] = mpz_fdiv_ui(gprod[g], small[i]);
  }
  for (int g = 1; g < ng; g++) order[g - 1] = g;
  qsort(order, ng - 1, sizeof(int), cmp_size);

  /* segmented sieve over the class RES mod MOD (MOD even, RES odd) */
  uint64_t sq = (uint64_t)sqrt((double)hi) + 2;
  char *isp = calloc(sq + 1, 1);
  int *bp = malloc(sizeof(int) * (sq / 2 + 10));
  int nbp = 0;
  for (uint64_t i = 2; i <= sq; i++) isp[i] = 1;
  for (uint64_t i = 2; i * i <= sq; i++)
    if (isp[i])
      for (uint64_t j = i * i; j <= sq; j += i) isp[j] = 0;
  for (uint64_t i = 3; i <= sq; i++)
    if (isp[i]) bp[nbp++] = (int)i;
  const uint64_t SEG = 1 << 22; /* number of class members per segment */
  char *flag = malloc(SEG);
  uint64_t first = lo + ((res + mod - lo % mod) % mod); /* least p >= lo with p = res mod */
  mpz_t q, pm1;
  mpz_init(q);
  mpz_init(pm1);
  uint64_t tested = 0, survivors = 0;
  int rinv[NSMALL];
  for (uint64_t s0 = first; s0 <= hi; s0 += SEG * mod) {
    uint64_t cnt = (hi - s0) / mod + 1;
    if (cnt > SEG) cnt = SEG;
    memset(flag, 1, cnt);
    for (int k = 0; k < nbp; k++) {
      uint64_t l = bp[k];
      if (mod % l == 0) continue;
      /* p = s0 + i*mod; remove p = 0 mod l (unless p = l), and p = 1 mod l if safe */
      for (int t = 0; t < 1 + safe; t++) {
        uint64_t target = (uint64_t)t; /* p = target mod l */
        uint64_t r0 = s0 % l, m = mod % l;
        uint64_t i0, step;
        if (m == 0) { /* p mod l is constant on the class */
          if (r0 != target) continue;
          i0 = 0;
          step = 1;
        } else { /* solve r0 + i*m = target mod l, inverse of m by Fermat */
          uint64_t b = m, e = l - 2, acc = 1;
          while (e) { if (e & 1) acc = acc * b % l; b = b * b % l; e >>= 1; }
          i0 = ((target + l - r0) % l) * acc % l;
          step = l;
        }
        for (uint64_t i = i0; i < cnt; i += step) {
          uint64_t p = s0 + i * mod;
          if (t == 0 && p == l) continue;          /* p = l is prime */
          if (t == 1 && (p - 1) / 2 == l) continue; /* (p-1)/2 = l is prime */
          flag[i] = 0;
        }
      }
    }
    for (uint64_t i = 0; i < cnt; i++) {
      if (!flag[i]) continue;
      uint64_t p = s0 + i * mod;
      if (p < 3) continue;
      if (safe && p < 7) continue;
      int isbase = 0;
      for (int b = 0; b < nb; b++)
        if (base[b] == p) isbase = 1;
      if (isbase) continue;
      tested++;
      /* t_i = -(p-1)^{-1} mod l; G killed by l iff gprod[G] = t_i mod l */
      for (int k = 0; k < NSMALL; k++) {
        uint64_t l = small[k], r = (p - 1) % l;
        if (r == 0) { rinv[k] = -1; continue; }
        uint64_t b = r, e = l - 2, acc = 1;
        while (e) { if (e & 1) acc = acc * b % l; b = b * b % l; e >>= 1; }
        rinv[k] = (int)((l - acc) % l);
      }
      int ok = 1;
      mpz_set_ui(pm1, p - 1);
      for (int oi = 0; oi < ng - 1 && ok; oi++) {
        int g = order[oi];
        const uint16_t *gr = gres + (size_t)g * NSMALL;
        int killed = 0;
        for (int k = 0; k < NSMALL; k++)
          if (gr[k] == rinv[k]) { killed = 1; break; }
        if (killed && p >= 500) continue; /* then q >= 2p - 1 > 997, so l < q */
        mpz_mul(q, pm1, gprod[g]);
        mpz_add_ui(q, q, 1);
        if (mpz_probab_prime_p(q, 2)) ok = 0;
      }
      if (ok) {
        survivors++;
        printf("ext %llu\n", (unsigned long long)p);
        fflush(stdout);
      }
    }
  }
  fprintf(stderr, "tested %llu primes, %llu survivors\n", (unsigned long long)tested,
          (unsigned long long)survivors);
  return 0;
}
