/*
 * test_erdos51_typical_window.c -- exact R(a) for every totient a in a window [A, A+W).
 *
 * For each even a in the window (odd a > 1 are not totients) this decides whether a is a
 * totient and finds its least preimage n_a, by a depth-first search over the possible
 * prime factors p of a preimage, largest first: p - 1 must divide a, and p^(e-1)(p-1) must
 * divide the remaining part.  The search is exact: it is a branch and bound that prunes only
 * with n >= m+1 for any n with phi(n) = m > 1, and n >= phi(n) for all n.  So the least
 * preimage is certified, not estimated.
 * Primality of d+1 (d | a) is decided by deterministic Miller-Rabin with the first 12 prime
 * bases, which is correct for all n < 3.18e23 (Sorenson and Webster, Math. Comp. 86 (2017)),
 * so for every 64-bit input.
 * Factorisations of the window come from a segmented sieve.
 *
 * Validation mode:  ./w check LEAST_U32_FILE AMAX [AMIN]   compares n_a for all AMIN <= a <= AMAX
 * with the dump written by test_erdos51_typical.c (exact agreement is required).
 *
 * Build:  cc -O3 -march=native -o /tmp/erdos51_window test_erdos51_typical_window.c -lm
 * Run:    /tmp/erdos51_window A W        (A even, A + W < 2^61)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static int is_prime(u64 n) {
    static const u64 sp[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n == sp[i]) return 1; if (n % sp[i] == 0) return 0; }
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powmod(sp[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}

/* divisors of the current a, sorted ascending, with flags for d+1 prime */
#define MAXD 200000
static u64 D[MAXD];
static int Dprime[MAXD];
static int nD;
static u64 best;            /* least preimage found so far (0 = none) */
static int forbid_two;      /* search odd preimages only */
static u64 nodes;

static int cmp_u64(const void *a, const void *b) {
    u64 x = *(const u64 *)a, y = *(const u64 *)b; return (x > y) - (x < y);
}

/* m | a; find preimages n of m whose prime factors are all < bound; cur = product so far.
   Primes are taken in decreasing order, so the candidates are D[i]+1 with i < hi. */
static void dfs(u64 m, int hi, u64 cur) {
    nodes++;
    if (m == 1) { if (!best || cur < best) best = cur; return; }
    if (m & 1) return;                                       /* odd m > 1 is not a totient */
    if (best && (u128)cur * (m + 1) >= best) return;         /* any n with phi(n)=m>1 has n >= m+1 */
    /* p = 2 alone: m = 2^j gives n = 2^(j+1) */
    if (!forbid_two && (m & (m - 1)) == 0) {
        u128 cand = (u128)cur * (m << 1);
        if (!best || cand < best) best = (u64)cand;
    }
    for (int i = hi - 1; i >= 1; i--) {                      /* D[0] = 1 is the prime 2, handled above */
        u64 d = D[i];
        if (d > m) continue;
        if (!Dprime[i] || m % d) continue;
        u64 p = d + 1;
        u64 m1 = m / d;
        u128 c = (u128)cur * p;
        /* every preimage built with p^e (e >= 1) is >= cur * p^e * (m1/p^(e-1)) = c*m1,
           since n >= phi(n) for all n */
        if (best && c * m1 >= best) continue;
        dfs(m1, i, (u64)c);
        while (m1 % p == 0) {
            m1 /= p; c *= p;
            if (best && c >= best) break;
            dfs(m1, i, (u64)c);
        }
    }
}

/* factorisation helpers for the window */
typedef struct { u64 p[16]; int e[16]; int k; } fact_t;

static void build_divisors(const fact_t *f) {
    nD = 1; D[0] = 1;
    for (int j = 0; j < f->k; j++) {
        int cur = nD;
        u64 pp = 1;
        for (int e = 1; e <= f->e[j]; e++) {
            pp *= f->p[j];
            for (int i = 0; i < cur; i++) {
                if (nD >= MAXD) { fprintf(stderr, "too many divisors\n"); exit(1); }
                D[nD++] = D[i] * pp;
            }
        }
    }
    qsort(D, nD, sizeof(u64), cmp_u64);
    for (int i = 0; i < nD; i++) Dprime[i] = (i == 0) ? 1 : is_prime(D[i] + 1);
}

/* least preimage of a (0 if a is not a totient); *least_odd gets the least odd preimage */
static u64 least_preimage(const fact_t *f, u64 a, u64 *least_odd) {
    if (a == 1) { *least_odd = 1; return 1; }
    if (a & 1) { *least_odd = 0; return 0; }
    build_divisors(f);
    best = 0; forbid_two = 0;
    dfs(a, nD, 1);
    u64 n = best;
    if (n & 1) { *least_odd = n; return n; }
    if (!n) { *least_odd = 0; return 0; }
    best = 0; forbid_two = 1;
    dfs(a, nD, 1);
    *least_odd = best;
    return n;
}

static void factor_trial(u64 a, fact_t *f) {
    f->k = 0;
    for (u64 p = 2; p * p <= a; p += (p == 2 ? 1 : 2)) {
        if (a % p == 0) { int e = 0; while (a % p == 0) { a /= p; e++; } f->p[f->k] = p; f->e[f->k] = e; f->k++; }
    }
    if (a > 1) { f->p[f->k] = a; f->e[f->k] = 1; f->k++; }
}


int main(int argc, char **argv) {
    if (argc >= 4 && !strcmp(argv[1], "check")) {
        FILE *fl = fopen(argv[2], "rb");
        if (!fl) { perror("open"); return 1; }
        u64 amax = strtoull(argv[3], 0, 10);
        uint32_t *L = malloc(sizeof(uint32_t) * (amax + 1));
        if (fread(L, 4, amax + 1, fl) != amax + 1) { fprintf(stderr, "short read\n"); return 1; }
        fclose(fl);
        u64 bad = 0, tot = 0;
        u64 amin = argc >= 5 ? strtoull(argv[4], 0, 10) : 1;
        if (amin < 1) amin = 1;
        for (u64 a = amin; a <= amax; a++) {
            fact_t f; factor_trial(a, &f);
            u64 lo; u64 n = least_preimage(&f, a, &lo);
            if (n) tot++;
            if (n != L[a]) { if (bad < 10) fprintf(stderr, "MISMATCH a=%llu dfs=%llu sieve=%u\n", (unsigned long long)a, (unsigned long long)n, L[a]); bad++; }
        }
        printf("check %llu <= a <= %llu: %llu totients, %llu mismatches\n", (unsigned long long)amin, (unsigned long long)amax, (unsigned long long)tot, (unsigned long long)bad);
        return bad != 0;
    }
    if (argc < 3) { fprintf(stderr, "usage: %s A W  |  %s check FILE AMAX\n", argv[0], argv[0]); return 1; }
    u64 A = strtoull(argv[1], 0, 10), W = strtoull(argv[2], 0, 10);
    if (A < 2 || (A & 1)) { fprintf(stderr, "A must be even and >= 2\n"); return 1; }
    u64 hiA = A + W;
    if (hiA >= (1ULL << 61)) { fprintf(stderr, "window too high\n"); return 1; }
    /* sieve primes up to sqrt(hiA) */
    u64 sq = (u64)sqrtl((long double)hiA) + 2;
    char *comp = calloc(sq + 1, 1);
    u64 *pr = malloc(sizeof(u64) * (sq / 2 + 100)); u64 np = 0;
    for (u64 i = 2; i <= sq; i++) if (!comp[i]) { pr[np++] = i; for (u64 j = i * i; j <= sq; j += i) comp[j] = 1; }
    free(comp);
    /* process the window in chunks: factor each chunk by a segmented sieve, then search */
    const u64 CH = 1ULL << 20;
    fact_t *F = malloc(sizeof(fact_t) * CH);
    u64 *rem = malloc(sizeof(u64) * CH);
    enum { NBIN = 20000 };                       /* histogram of R, bins of 1e-4 on [1, 3) */
    static u64 hist[NBIN];
    u64 V = 0, lt2 = 0, hasodd = 0, least_even = 0, eq2 = 0;
    u64 gt[4] = {0}; const double eps[4] = {0.0, 0.01, 0.05, 0.10};
    u64 ltth[5] = {0}; const double th[5] = {1.01, 1.05, 1.1, 1.2, 1.5};
    double maxR = 0, sumR = 0; u64 argmax = 0;
    nodes = 0;
    for (u64 lo = A; lo < hiA; lo += CH) {
        u64 hi = lo + CH; if (hi > hiA) hi = hiA;
        u64 len = hi - lo;
        for (u64 i = 0; i < len; i++) { F[i].k = 0; rem[i] = lo + i; }
        for (u64 k = 0; k < np; k++) {
            u64 p = pr[k];
            if (p * p >= hi) break;
            u64 start = ((lo + p - 1) / p) * p;
            for (u64 m = start; m < hi; m += p) {
                u64 i = m - lo; int e = 0;
                while (rem[i] % p == 0) { rem[i] /= p; e++; }
                F[i].p[F[i].k] = p; F[i].e[F[i].k] = e; F[i].k++;
            }
        }
        for (u64 i = 0; i < len; i++) if (rem[i] > 1) { F[i].p[F[i].k] = rem[i]; F[i].e[F[i].k] = 1; F[i].k++; }
        for (u64 i = 0; i < len; i++) {
            u64 a = lo + i;
            if (a & 1) continue;
            u64 lodd; u64 n = least_preimage(&F[i], a, &lodd);
            if (!n) continue;
            V++;
            double R = (double)n / (double)a;
            sumR += R;
            int b = (int)floor((R - 1.0) * 10000.0); if (b < 0) b = 0; if (b >= NBIN) b = NBIN - 1;
            hist[b]++;
            if (R < 2) lt2++;
            if (lodd) hasodd++;
            if (!(n & 1)) least_even++;
            if (n >= 2 && (n & (n - 1)) == 0) eq2++;
            for (int e = 0; e < 4; e++) if (R > 2 + eps[e]) gt[e]++;
            for (int t = 0; t < 5; t++) if (R < th[t]) ltth[t]++;
            if (R > maxR) { maxR = R; argmax = a; }
            if (R >= 2) printf("R>=2: a=%llu n_a=%llu R=%.9f least_odd=%llu\n", (unsigned long long)a, (unsigned long long)n, R, (unsigned long long)lodd);
        }
    }
    double Vd = (double)V;
    printf("window [%llu, %llu): totients %llu (density %.6f), dfs nodes %llu\n",
           (unsigned long long)A, (unsigned long long)hiA, (unsigned long long)V, Vd / W, (unsigned long long)nodes);
    printf("COUNTS V=%llu lt2=%llu hasodd=%llu least_even=%llu eq2=%llu gt2=%llu gt2.01=%llu gt2.05=%llu gt2.10=%llu "
           "lt1.01=%llu lt1.05=%llu lt1.1=%llu lt1.2=%llu lt1.5=%llu sumR=%.6f\n",
           (unsigned long long)V, (unsigned long long)lt2, (unsigned long long)hasodd, (unsigned long long)least_even,
           (unsigned long long)eq2, (unsigned long long)gt[0], (unsigned long long)gt[1], (unsigned long long)gt[2],
           (unsigned long long)gt[3], (unsigned long long)ltth[0], (unsigned long long)ltth[1], (unsigned long long)ltth[2],
           (unsigned long long)ltth[3], (unsigned long long)ltth[4], sumR);
    printf("frac R<2 %.7f  frac with odd preimage %.7f  frac least even %.7f  frac R=2 %.7f\n",
           lt2 / Vd, hasodd / Vd, least_even / Vd, eq2 / Vd);
    printf("frac R>2 %.7f  R>2.01 %.7f  R>2.05 %.7f  R>2.10 %.7f\n", gt[0] / Vd, gt[1] / Vd, gt[2] / Vd, gt[3] / Vd);
    printf("frac R<1.01 %.6f  R<1.05 %.6f  R<1.1 %.6f  R<1.2 %.6f  R<1.5 %.6f  mean R %.6f\n",
           ltth[0] / Vd, ltth[1] / Vd, ltth[2] / Vd, ltth[3] / Vd, ltth[4] / Vd, sumR / Vd);
    printf("max R = %.9f at a = %llu\n", maxR, (unsigned long long)argmax);
    for (int b = 0; b < NBIN; b++) if (hist[b]) printf("H %d %llu\n", b, (unsigned long long)hist[b]);
    return 0;
}
