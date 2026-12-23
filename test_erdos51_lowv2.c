// Erdos Problem 51.  Claim checked: every totient a <= B with v_2(a) <= XMAX and R(a) > T - 1e-9 is printed,
// where B = 575651577856 and T = R(387383296) = 3080145/1507328 (Theorem 6(a) of erdos51_consolidated.tex).
//
// Search over all n with phi(n) <= B and v_2(phi(n)) <= XMAX, by increasing primes.  A node (s, q) stands
// for all n = s r with every prime of s below q and every prime of r at least q.  It is closed when some
// s* with phi(s*) = phi(s), all primes of s* below q, has (s*/phi(s*)) * rho <= T - 1e-9, where rho bounds
// r/phi(r) over the admissible r: then s* r is a preimage of phi(n) with ratio <= T - 1e-9.  Otherwise the
// node branches on q: either q does not divide n, or q^e || n.  When r = 1 is forced, R(phi(s)) is computed
// from the fibre.  (The preimages 2n with n odd are not listed: n is a smaller preimage.)
// The margin 1e-9 makes rounding harmless: it can cause extra work, never a wrong closure.
//
// Build: cc -O2 -o test_erdos51_lowv2 test_erdos51_lowv2.c -lm
// Run:   ./test_erdos51_lowv2 XMAX [B T]          (0 <= XMAX <= 62, B < 2^60)
// Output: one line "EXCEPTION a = ..." per odd-part class of preimages of a printed totient (so a totient can
// be printed several times), then the counts.  The optional arguments B and T replace the two constants; they
// are used to test the program against a direct enumeration (test_erdos51_lowv2_control.py).
//
// The claim holds only if the last line reports "unresolved 0" and the program does not stop with "FATAL".
// - UNRESOLVED: a branch needed a prime above the table limit 4,000,000.  This happens when T is below the
//   ratio of a small totient, e.g. T < R(5888) = 2.0355 with the default B.
// - FATAL: a table was too small (candidates 4096, divisors 65536).  This cannot happen for B <= 575651577856:
//   an integer below that bound has at most 5760 divisors.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;

static u64 BLIM = 575651577856ULL;
static double TEXACT = 3080145.0 / 1507328.0, TF;
#define PLIM 4000000
static uint32_t *spf, *PR; static int NPR;
static int XMAX;
static u64 n_nodes, n_chain, n_exact, n_unres, maxq, n_exc;

static void die(const char *msg) { printf("FATAL: %s\n", msg); fflush(stdout); exit(2); }

static u64 mulmod(u64 a, u64 b, u64 n) { return (u64)((u128)a * b % n); }
static u64 powmod(u64 a, u64 e, u64 n) { u64 r = 1; a %= n; while (e) { if (e & 1) r = mulmod(r, a, n); a = mulmod(a, a, n); e >>= 1; } return r; }
static int is_prime(u64 n) {
    if (n < 2) return 0;
    if (n < PLIM) return spf[n] == n;
    if (!(n & 1)) return 0;
    for (int i = 0; i < 12; i++) if (n % PR[i] == 0) return 0;
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    static const u64 Bs[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};   // exact below 2^64
    for (int i = 0; i < 7; i++) {
        u64 a = Bs[i] % n; if (!a) continue;
        u64 x = powmod(a, d, n); if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}

// factorisation of A, kept along the search: primes fp[], exponents fe[]
typedef struct { u64 p[24]; int e[24]; int k; } Fac;
static void fac_mul_prime(Fac *f, u64 p, int e) {
    for (int i = 0; i < f->k; i++) if (f->p[i] == p) { f->e[i] += e; return; }
    if (f->k >= 24) die("factor table");
    f->p[f->k] = p; f->e[f->k] = e; f->k++;
}
static void fac_mul_small(Fac *f, u64 x) {            // x < PLIM
    while (x > 1) { u64 p = spf[x]; int e = 0; while (x % p == 0) { x /= p; e++; } fac_mul_prime(f, p, e); }
}

// min of n/phi(n) over the n with phi(n) = m and all primes in cand[idx..]; cand descending
static const u64 *g_cand; static const double *g_rat; static int g_nc; static double g_best;
static void rec(u64 m, int idx, double ratio) {
    if (m == 1) { if (ratio < g_best) g_best = ratio; return; }
    for (int j = idx; j < g_nc; j++) {
        u64 p = g_cand[j], pm1 = p - 1;
        if (pm1 > m || m % pm1) continue;
        double nr = ratio * g_rat[j];
        if (nr >= g_best) continue;
        u64 mm = m / pm1;
        for (;;) { rec(mm, j + 1, nr); if (mm % p == 0) mm /= p; else break; }
    }
}
static double fibre_min(u64 A, const u64 *cand, const double *rat, int nc, double cap) {
    g_cand = cand; g_rat = rat; g_nc = nc; g_best = cap; rec(A, 0, 1.0); return g_best;
}

static u64 dv[1 << 16], cd[1 << 16]; static double cr[1 << 16];
static int cmp_desc(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return (x < y) - (x > y); }
// exact R(A) from the fibre (1e300 if A is not a totient; cannot happen here)
static double exact_R(u64 A, const Fac *f) {
    u64 cnt = 1; for (int i = 0; i < f->k; i++) cnt *= (u64)(f->e[i] + 1);
    if (cnt > (1u << 16)) die("divisor table");
    int nd = 1; dv[0] = 1;
    for (int i = 0; i < f->k; i++) {
        int old = nd; u64 pw = 1;
        for (int e = 1; e <= f->e[i]; e++) { pw *= f->p[i]; for (int j = 0; j < old; j++) dv[nd++] = dv[j] * pw; }
    }
    int nc = 0;
    for (int i = 0; i < nd; i++) if (is_prime(dv[i] + 1)) cd[nc++] = dv[i] + 1;
    qsort(cd, nc, sizeof(u64), cmp_desc);
    for (int i = 0; i < nc; i++) cr[i] = (double)cd[i] / (double)(cd[i] - 1);
    return fibre_min(A, cd, cr, nc, 1e300);
}

static double rho_max(int qi, int budget, u64 Br) {
    double rho = 1.0; u128 prod = 1;
    for (int t = 0; t < budget; t++) { u64 p = PR[qi + t]; prod *= p - 1; if (prod > Br) break; rho *= (double)p / (double)(p - 1); }
    return rho;
}

#define MAXC 4096
static void process(u64 s, u64 A, const Fac *fA, double ratio_s, int used, int qi) {
    n_nodes++;
    int left = XMAX - used;
    u64 Br = BLIM / A;
    u64 cand[MAXC]; double rat[MAXC]; int nc = 0;
    // candidates below PR[qi], descending
    for (int i = qi - 1; i >= 0; i--) if (A % (PR[i] - 1) == 0) { if (nc >= MAXC - 1) die("candidate table"); cand[nc] = PR[i]; rat[nc] = (double)PR[i] / (PR[i] - 1); nc++; }
    cand[nc] = 2; rat[nc] = 2.0; nc++;
    double cur = fibre_min(A, cand, rat, nc, ratio_s * (1 + 1e-12));
    for (;;) {
        n_chain++;
        u64 q = PR[qi]; if (q > maxq) maxq = q;
        if (left == 0 || q - 1 > Br) {                               // r = 1 is forced
            if (cur > TF) {
                n_exact++;
                double R = exact_R(A, fA);
                if (R > TF) { n_exc++; printf("EXCEPTION a = %llu  R = %.12f  (s = %llu)\n", (unsigned long long)A, R, (unsigned long long)s); fflush(stdout); }
            }
            return;
        }
        if (cur * rho_max(qi, left, Br) <= TF) return;
        int c = __builtin_ctzll(q - 1);
        if (c <= left && A <= BLIM / (q - 1)) {
            Fac f2 = *fA; fac_mul_small(&f2, q - 1);
            u64 A2 = A * (q - 1), s2 = s * q; double r2 = ratio_s * (double)q / (double)(q - 1);
            for (;;) {
                process(s2, A2, &f2, r2, used + c, qi + 1);
                if (A2 > BLIM / q) break;
                A2 *= q; s2 *= q; fac_mul_prime(&f2, q, 1);
            }
        }
        if (A % (q - 1) == 0) {                                      // q becomes available for s*
            if (nc >= MAXC) { n_unres++; printf("UNRESOLVED (candidates) s = %llu\n", (unsigned long long)s); return; }
            memmove(cand + 1, cand, nc * sizeof(u64)); memmove(rat + 1, rat, nc * sizeof(double));
            cand[0] = q; rat[0] = (double)q / (double)(q - 1); nc++;
            cur = fibre_min(A, cand, rat, nc, cur);
        }
        qi++;
        if (qi >= NPR - 64) { n_unres++; printf("UNRESOLVED (chain) s = %llu a = %llu cur = %.9f\n", (unsigned long long)s, (unsigned long long)A, cur); fflush(stdout); return; }
    }
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 4) { printf("usage: %s XMAX [B T]\n", argv[0]); return 2; }
    XMAX = atoi(argv[1]);
    if (argc == 4) { BLIM = strtoull(argv[2], 0, 10); TEXACT = atof(argv[3]); }
    if (XMAX < 0 || XMAX > 62) die("XMAX must be between 0 and 62");      // rho_max reads PR[qi .. qi + XMAX - 1]
    if (BLIM < 1 || BLIM >= (1ULL << 60)) die("B must be between 1 and 2^60");
    TF = TEXACT - 1e-9;
    spf = calloc(PLIM + 1, sizeof(uint32_t)); PR = malloc(sizeof(uint32_t) * 400000);
    static uint32_t all[400000]; int na = 0;
    for (u64 i = 2; i <= PLIM; i++) {
        if (!spf[i]) { spf[i] = (uint32_t)i; all[na++] = (uint32_t)i; }
        for (int j = 0; j < na && all[j] <= spf[i] && i * all[j] <= PLIM; j++) spf[i * all[j]] = all[j];
    }
    NPR = na - 1; for (int i = 1; i < na; i++) PR[i - 1] = all[i];          // odd primes
    // self-test of the exact fibre minimum on the two record totients
    { Fac f = {{2, 23, 257}, {16, 1, 1}, 3}; double r = exact_R(387383296ULL, &f);
      Fac g = {{2, 23, 257, 743}, {17, 1, 1, 1}, 4}; double r2 = exact_R(575651577856ULL, &g);
      if (fabs(r - 3080145.0 / 1507328.0) > 1e-12 || fabs(r2 - 4580175615.0 / 2239889408.0) > 1e-12) { printf("SELF-TEST FAILED %.12f %.12f\n", r, r2); return 1; } }
    for (int k = 0; k <= XMAX + 1; k++) {
        u64 s = 1ULL << k, A = k == 0 ? 1 : 1ULL << (k - 1);
        if (A > BLIM) break;
        Fac f; f.k = 0; if (k >= 2) { f.p[0] = 2; f.e[0] = k - 1; f.k = 1; }
        process(s, A, &f, k == 0 ? 1.0 : 2.0, k >= 1 ? k - 1 : 0, 0);
    }
    printf("B = %llu, T = %.10f, XMAX = %d: nodes %llu, chain steps %llu, exact fibres %llu, largest q %llu, unresolved %llu, exceptions %llu\n",
           (unsigned long long)BLIM, TEXACT, XMAX, (unsigned long long)n_nodes, (unsigned long long)n_chain, (unsigned long long)n_exact,
           (unsigned long long)maxq, (unsigned long long)n_unres, (unsigned long long)n_exc);
    return 0;
}
