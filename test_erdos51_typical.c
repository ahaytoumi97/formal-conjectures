/*
 * test_erdos51_typical.c -- exact least preimages of all totients a <= X.
 *
 * For every totient a <= X this computes
 *   n_a     = min{ n : phi(n) = a }           (the least preimage),
 *   R(a)    = n_a / a,
 *   A(a)    = #{ n : phi(n) = a }             (saturating at 65535),
 *   o(a)    = least odd preimage (0 if none), f(a) = least preimage divisible by 4.
 * n_a = min(o(a), f(a)): an even preimage 2m with m odd is never least, since m is a preimage.
 *
 * Method: a segmented sieve of phi(n) over all n <= B(X).  B(X) is chosen with the
 * Rosser-Schoenfeld bound (Illinois J. Math. 6 (1962), Theorem 15):
 *     n/phi(n) < e^gamma log log n + 2.50637/log log n      (n >= 3).
 * The right side f(n) gives n/f(n) < phi(n); n/f(n) is increasing for n >= 3, so phi(n) <= X
 * implies n < B whenever B/f(B) >= X.  Hence every preimage of every a <= X is sieved.
 *
 * Output: statistics at checkpoints (cumulative over a <= X_j), a histogram of R, the
 * multiplicity ratios V_k/V (to compare with Ford's Table 1), and optional binary dumps of
 * n_a and A(a) for a <= DUMPX, used by test_erdos51_typical.py for an independent check.
 *
 * Build:  cc -O3 -march=native -o /tmp/erdos51_typical test_erdos51_typical.c -lm
 * Run:    /tmp/erdos51_typical X [DUMPX DUMPPREFIX]
 *         e.g. /tmp/erdos51_typical 125000000 1000000 /path/dump
 * Memory: about 10 bytes per a <= X plus 64 MB (1.25 GB at X = 1.25e8).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint32_t *odd_min, *four_min; /* least odd preimage, least preimage = 0 mod 4 */
static uint16_t *cnt;                /* number of preimages, saturating */
static uint64_t X;

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* Rosser-Schoenfeld f(n) */
static long double rs_f(long double n) {
    long double t = logl(logl(n));
    return 1.7810724179901979852L * t + 2.50637L / t;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s X [DUMPX DUMPPREFIX]\n", argv[0]); return 1; }
    X = strtoull(argv[1], 0, 10);
    uint64_t dumpx = argc >= 4 ? strtoull(argv[2], 0, 10) : 0;
    const char *dumpprefix = argc >= 4 ? argv[3] : 0;
    if (X < 100) { fprintf(stderr, "X too small\n"); return 1; }
    if (dumpx > X) dumpx = X;

    /* B with B/f(B) >= X: iterate B <- X f(B), then add a margin and verify. */
    long double Bd = (long double)X * 6.0L;
    for (int it = 0; it < 100; it++) Bd = (long double)X * rs_f(Bd);
    uint64_t B = (uint64_t)(Bd * 1.0001L) + 100;
    if (!((long double)B / rs_f((long double)B) >= (long double)X)) { fprintf(stderr, "B check failed\n"); return 1; }
    if (B >= 4294967295ULL) { fprintf(stderr, "B too large for uint32\n"); return 1; }
    fprintf(stderr, "X = %llu, sieve bound B = %llu (B/X = %.4f)\n",
            (unsigned long long)X, (unsigned long long)B, (double)B / (double)X);

    odd_min = calloc(X + 1, sizeof(uint32_t));
    four_min = calloc(X + 1, sizeof(uint32_t));
    cnt = calloc(X + 1, sizeof(uint16_t));
    if (!odd_min || !four_min || !cnt) { fprintf(stderr, "alloc failed\n"); return 1; }

    /* primes up to sqrt(B) */
    uint32_t sq = (uint32_t)sqrtl((long double)B) + 2;
    char *comp = calloc(sq + 1, 1);
    uint32_t *pr = malloc(sizeof(uint32_t) * (sq + 1));
    uint32_t np = 0;
    for (uint32_t i = 2; i <= sq; i++) {
        if (!comp[i]) { pr[np++] = i; for (uint64_t j = (uint64_t)i * i; j <= sq; j += i) comp[j] = 1; }
    }
    free(comp);

    const uint32_t SEG = 1u << 22;
    uint32_t *ph = malloc(sizeof(uint32_t) * SEG);
    uint32_t *rem = malloc(sizeof(uint32_t) * SEG);
    clock_t t0 = clock();
    for (uint64_t lo = 1; lo <= B; lo += SEG) {
        uint64_t hi = lo + SEG - 1; if (hi > B) hi = B;
        uint32_t len = (uint32_t)(hi - lo + 1);
        for (uint32_t i = 0; i < len; i++) { ph[i] = (uint32_t)(lo + i); rem[i] = (uint32_t)(lo + i); }
        for (uint32_t k = 0; k < np; k++) {
            uint64_t p = pr[k];
            if (p * p > hi) break;
            uint64_t start = ((lo + p - 1) / p) * p;
            for (uint64_t m = start; m <= hi; m += p) {
                uint32_t i = (uint32_t)(m - lo);
                ph[i] -= ph[i] / (uint32_t)p;
                do { rem[i] /= (uint32_t)p; } while (rem[i] % (uint32_t)p == 0);
            }
        }
        for (uint32_t i = 0; i < len; i++) {
            if (rem[i] > 1) ph[i] -= ph[i] / rem[i];
            uint64_t a = ph[i];
            if (a > X) continue;
            uint64_t n = lo + i;
            if (cnt[a] < 65535) cnt[a]++;
            if (n & 1) { if (!odd_min[a]) odd_min[a] = (uint32_t)n; }
            else if ((n & 3) == 0) { if (!four_min[a]) four_min[a] = (uint32_t)n; }
        }
    }
    fprintf(stderr, "sieve done in %.1f s\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    free(ph); free(rem);

    /* sanity: phi(1)=1 has preimages 1,2 */
    if (odd_min[1] != 1 || cnt[1] != 2) { fprintf(stderr, "sanity failed at a=1\n"); return 1; }

    if (dumpx) {
        char fn[4096];
        snprintf(fn, sizeof fn, "%s_least.u32", dumpprefix);
        FILE *f = fopen(fn, "wb");
        for (uint64_t a = 0; a <= dumpx; a++) {
            uint32_t o = odd_min[a], q = four_min[a];
            uint32_t n = o && (!q || o < q) ? o : q;
            fwrite(&n, 4, 1, f);
        }
        fclose(f);
        snprintf(fn, sizeof fn, "%s_count.u16", dumpprefix);
        f = fopen(fn, "wb");
        fwrite(cnt, 2, dumpx + 1, f);
        fclose(f);
        fprintf(stderr, "dumped a <= %llu\n", (unsigned long long)dumpx);
    }

    /* checkpoints */
    uint64_t cps[16]; int ncp = 0;
    uint64_t cand[] = {10000ULL, 100000ULL, 1000000ULL, 5000000ULL, 10000000ULL, 25000000ULL,
                       100000000ULL, 125000000ULL, 1000000000ULL};
    for (unsigned i = 0; i < sizeof cand / sizeof cand[0]; i++) if (cand[i] < X) cps[ncp++] = cand[i];
    cps[ncp++] = X;

    double *rv = malloc(sizeof(double) * (X / 3 + 1000));
    /* histogram of R in bins of width 0.001 on [1, 3.5) */
    enum { NB = 2500 };
    static uint64_t hist[NB];
    const int NP_SMALL = 12;
    const uint32_t small_p[12] = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};

    printf("# Erdos 51 typical behaviour: exact R(a) = n_a/a for all totients a <= X\n");
    printf("# sieve bound B = %llu\n", (unsigned long long)B);
    uint64_t a_done = 0;
    uint64_t noodd_listed = 0;
    FILE *listf = 0;
    if (dumpprefix) { char fn[4096]; snprintf(fn, sizeof fn, "%s_Rge2.txt", dumpprefix); listf = fopen(fn, "w"); }
    uint64_t V = 0, Vodd = 0, lt2 = 0, eq2 = 0, least_odd = 0, least_odd_ge2 = 0, Vk[9] = {0};
    uint64_t in2[4] = {0}, gt2[4] = {0};
    const double eps[4] = {0.01, 0.05, 0.10, 0.25};
    uint64_t lt_th[6] = {0};
    const double th[6] = {1.01, 1.05, 1.1, 1.2, 1.5, 1.9};
    uint64_t divs_small[12] = {0};
    uint64_t even_spf_hist[8] = {0}; /* for even n_a: smallest odd prime factor class */
    double sumR = 0, maxR = 0; uint64_t argmaxR = 0;
    uint64_t nr = 0;
    for (int c = 0; c < ncp; c++) {
        uint64_t Xc = cps[c];
        for (uint64_t a = a_done + 1; a <= Xc; a++) {
            uint32_t o = odd_min[a], q = four_min[a];
            if (!o && !q) continue;
            uint32_t n = o && (!q || o < q) ? o : q;
            double R = (double)n / (double)a;
            V++;
            if (o) Vodd++;
            else if (Vodd + 1 == V || noodd_listed < 20) {
                if (noodd_listed < 20) fprintf(stderr, "no odd preimage: a = %llu, least preimage %u\n", (unsigned long long)a, n);
                noodd_listed++;
            }
            if (R >= 2 && listf) fprintf(listf, "%llu %u %.12f %s\n", (unsigned long long)a, n, R, o ? "odd-preimage-exists" : "no-odd-preimage");
            unsigned k = cnt[a] < 8 ? cnt[a] : 8;
            Vk[k]++;
            if (R < 2) lt2++;
            if (n >= 2 && (n & (n - 1)) == 0) eq2++; /* n a power of 2, n >= 2 */
            if (n & 1) { least_odd++; if (R >= 2) least_odd_ge2++; }
            for (int e = 0; e < 4; e++) { if (R >= 2 && R <= 2 + eps[e]) in2[e]++; if (R > 2 + eps[e]) gt2[e]++; }
            for (int t = 0; t < 6; t++) if (R < th[t]) lt_th[t]++;
            for (int s = 0; s < NP_SMALL; s++) if (n % small_p[s] == 0) divs_small[s]++;
            if (!(n & 1)) {
                uint32_t m = n; while (!(m & 1)) m >>= 1;
                int cls = 7;
                if (m == 1) cls = 0;
                else if (m % 3 == 0) cls = 1;
                else if (m % 5 == 0) cls = 2;
                else if (m % 7 == 0) cls = 3;
                else {
                    /* smallest prime factor class, trial division capped at 10^4 */
                    uint32_t spf = 0;
                    for (uint32_t p = 11; p < 10000 && (uint64_t)p * p <= m; p += 2) if (m % p == 0) { spf = p; break; }
                    if (!spf) spf = (m < 10000) ? m : 10000; /* m prime below 10^4, or spf >= 10^4 */
                    if (!spf || (uint64_t)spf * spf > m) { /* nothing found below min(sqrt m, 10^4) */ }
                    cls = spf < 100 ? 4 : spf < 10000 ? 5 : 6;
                }
                even_spf_hist[cls]++;
            }
            sumR += R;
            if (R > maxR) { maxR = R; argmaxR = a; }
            int b = (int)floor((R - 1.0) * 1000.0);
            if (b < 0) b = 0;
            if (b >= NB) b = NB - 1;
            hist[b]++;
            rv[nr++] = R;
        }
        a_done = Xc;
        qsort(rv, nr, sizeof(double), cmp_double);
        double Vd = (double)V;
        printf("\n== X = %llu ==\n", (unsigned long long)Xc);
        printf("V(X) = %llu\n", (unsigned long long)V);
        printf("frac with an odd preimage            = %.6f  (totients without one: %llu)\n", Vodd / Vd, (unsigned long long)(V - Vodd));
        printf("frac R(a) < 2                        = %.6f  (totients with R >= 2: %llu)\n", lt2 / Vd, (unsigned long long)(V - lt2));
        printf("frac least preimage odd              = %.6f\n", least_odd / Vd);
        printf("frac least preimage odd and R >= 2   = %.6f  (count %llu)\n", least_odd_ge2 / Vd, (unsigned long long)least_odd_ge2);
        printf("frac R(a) = 2 (least preimage 2^k)   = %.6f  (count %llu)\n", eq2 / Vd, (unsigned long long)eq2);
        for (int e = 0; e < 4; e++)
            printf("frac 2 <= R <= 2+%.2f = %.6f   frac R > 2+%.2f = %.6f (count %llu)\n",
                   eps[e], in2[e] / Vd, eps[e], gt2[e] / Vd, (unsigned long long)gt2[e]);
        for (int t = 0; t < 6; t++) printf("frac R < %.2f = %.6f\n", th[t], lt_th[t] / Vd);
        printf("mean R = %.6f   max R = %.9f at a = %llu\n", sumR / Vd, maxR, (unsigned long long)argmaxR);
        const double qs[7] = {0.10, 0.25, 0.50, 0.75, 0.90, 0.99, 0.999};
        printf("quantiles:");
        for (int i = 0; i < 7; i++) {
            uint64_t idx = (uint64_t)floor(qs[i] * (nr - 1));
            printf(" q%.3f=%.6f", qs[i], rv[idx]);
        }
        printf("\n");
        printf("multiplicity ratios V_k/V:");
        for (int k = 1; k <= 7; k++) printf(" k=%d:%.6f", k, Vk[k] / Vd);
        printf(" k>=8:%.6f\n", Vk[8] / Vd);
        printf("frac least preimage divisible by p:");
        for (int s = 0; s < NP_SMALL; s++) printf(" %u:%.5f", small_p[s], divs_small[s] / Vd);
        printf("\n");
        uint64_t ne = V - least_odd;
        printf("even least preimages (%llu): odd part 1:%.5f 3|:%.5f 5|:%.5f 7|:%.5f spf in [11,100):%.5f spf in [100,1e4):%.5f spf>=1e4:%.5f\n",
               (unsigned long long)ne,
               even_spf_hist[0] / (double)ne, even_spf_hist[1] / (double)ne, even_spf_hist[2] / (double)ne,
               even_spf_hist[3] / (double)ne, even_spf_hist[4] / (double)ne, even_spf_hist[5] / (double)ne,
               even_spf_hist[6] / (double)ne);
        fflush(stdout);
    }
    if (listf) fclose(listf);
    printf("\n== histogram of R over all totients a <= %llu, bins [1+i/1000, 1+(i+1)/1000) ==\n", (unsigned long long)X);
    for (int b = 0; b < NB; b++) if (hist[b]) printf("H %d %llu\n", b, (unsigned long long)hist[b]);
    return 0;
}
