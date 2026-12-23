// Erdos Problem 51.  Scan of the multiples a of 2^SHIFT in [START, END]: prints the first a with
// R(a) > TARGET_RATIO, or 0 if there is none (Theorem 6(a) of erdos51_consolidated.tex).
// TARGET_RATIO = 2.0434470798 is just below T = R(387383296) = 2.04344707986...
//
// For each a: factor a (segmented sieve); list the primes p with p - 1 | a; branch and bound over the fibre
// for a preimage n < TARGET_RATIO * a.  If there is none, compute R(a) from the whole fibre (0 if a is not a
// totient).  Shortcuts, both exact: if a + 1 is prime then R(a) <= (a+1)/a; if the largest prime r of a has
// exponent 1 and r - 1 does not divide a, a preimage needs a prime p = 1 (mod r), p - 1 | a.
// (The preimages 2n with n odd are not listed: n is a smaller preimage.)
// Primality: Miller-Rabin with seven bases, exact below 2^64.
// Adapted from search_a393265.c of this project (range and step from the command line, threshold below T).
//
// Build: cc -O3 -DSHIFT=9 -o test_erdos51_scan test_erdos51_scan.c -lm      Run: ./test_erdos51_scan START END
// Needs 1 <= START and END / 2^SHIFT <= 6.3e11 (the prime table stops at 800000).  A range with no multiple of
// 2^SHIFT gives 0.  The program stops with "FATAL" if a has more than 32768 divisors (not possible below 10^13).
// Only the FIRST a is reported.  If it is not END, the rest of the range was not examined: run again from
// a + 2^SHIFT.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#define TARGET_RATIO 2.0434470798
static uint64_t START_A = 0, END_A = 0;
#define MAX_SIEVE 800000
#ifndef SHIFT
#define SHIFT 9
#endif
#define STEP (1ULL << SHIFT)
#define BLOCK_SIZE (1ULL << 18) // number of multiples of STEP in one sieve block
#define TABLE 32768             // size of the divisor and candidate tables

static uint32_t *spf = NULL;
static uint32_t *primes = NULL;
static size_t num_primes = 0;

void init_sieve(uint32_t limit) {
    spf = (uint32_t *)calloc(limit + 1, sizeof(uint32_t));
    primes = (uint32_t *)malloc((limit / 5 + 100) * sizeof(uint32_t));
    for (uint32_t i = 2; i <= limit; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            primes[num_primes++] = i;
        }
        for (size_t j = 0; j < num_primes && primes[j] <= spf[i] && (uint64_t)i * primes[j] <= limit; j++) {
            spf[i * primes[j]] = primes[j];
        }
    }
}

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static inline uint64_t powmod(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t res = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) res = mulmod(res, a, m);
        a = mulmod(a, a, m);
        d >>= 1;
    }
    return res;
}

bool is_prime(uint64_t n) {
    if (n < 2) return false;
    if (n <= MAX_SIEVE) return spf[n] == n;
    if ((n & 1) == 0) return false;
    if (n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 || n % 13 == 0) return false;

    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        s++;
    }

    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

typedef struct {
    uint64_t p[16];
    int e[16];
    int count;
} FactorList;

void gen_divisors(const FactorList *fl, int idx, uint64_t cur, uint64_t *divs, int *div_count) {
    if (idx == fl->count) {
        divs[(*div_count)++] = cur;
        return;
    }
    uint64_t mult = 1;
    for (int i = 0; i <= fl->e[idx]; i++) {
        gen_divisors(fl, idx + 1, cur * mult, divs, div_count);
        mult *= fl->p[idx];
    }
}

int cmp_u64_desc(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va < vb) - (va > vb);
}

void rec_preimages(uint64_t m, int idx, const uint64_t *cand, const double *ratios, int num_cand,
                   double cur_ratio, double *best_ratio, bool *found_any) {
    if (m == 1) {
        *found_any = true;
        if (cur_ratio < *best_ratio) *best_ratio = cur_ratio;
        return;
    }
    if (cur_ratio >= *best_ratio) return;

    for (int j = idx; j < num_cand; j++) {
        uint64_t p = cand[j];
        uint64_t pm1 = p - 1;
        if (pm1 > m || m % pm1 != 0) continue;

        double next_ratio = cur_ratio * ratios[j];
        if (next_ratio >= *best_ratio) continue;

        uint64_t mm = m / pm1;
        while (true) {
            rec_preimages(mm, j + 1, cand, ratios, num_cand, next_ratio, best_ratio, found_any);
            if (mm % p == 0) {
                mm /= p;
            } else {
                break;
            }
        }
    }
}

double exact_R_from_factors(uint64_t a, const FactorList *fl, double cap,
                            uint64_t *divs, uint64_t *cand, double *ratios) {
    uint64_t r_max = fl->p[fl->count - 1];
    bool is_rigid = (fl->e[fl->count - 1] == 1) && (a % (r_max - 1) != 0);

    uint64_t nd = 1;
    for (int i = 0; i < fl->count; i++) nd *= (uint64_t)(fl->e[i] + 1);
    if (nd > TABLE) { printf("FATAL: divisor table too small for a = %llu\n", (unsigned long long)a); fflush(stdout); exit(2); }

    int div_count = 0;
    gen_divisors(fl, 0, 1, divs, &div_count);

    int num_cand = 0;
    bool has_rigid_prime = !is_rigid;

    for (int i = 0; i < div_count; i++) {
        uint64_t d = divs[i];
        if (d > 1 && (d & 1)) continue;
        uint64_t q = d + 1;
        if (is_prime(q)) {
            cand[num_cand++] = q;
            if (is_rigid && (d % r_max == 0)) has_rigid_prime = true;
        }
    }

    if (!has_rigid_prime || num_cand == 0) return 0.0;

    qsort(cand, num_cand, sizeof(uint64_t), cmp_u64_desc);
    for (int i = 0; i < num_cand; i++) {
        ratios[i] = (double)cand[i] / (double)(cand[i] - 1);
    }

    double best = cap;
    bool found_any = false;
    rec_preimages(a, 0, cand, ratios, num_cand, 1.0, &best, &found_any);
    return found_any ? best : 0.0;
}

// R(a) for a single a, by trial division; used for the self-test
double exact_R_single(uint64_t a, double cap, uint64_t *divs, uint64_t *cand, double *ratios) {
    FactorList fl;
    fl.count = 1;
    fl.p[0] = 2;
    int v2 = __builtin_ctzll(a);
    fl.e[0] = v2;
    uint64_t m = a >> v2;
    for (size_t i = 1; i < num_primes; i++) {
        uint64_t p = primes[i];
        if (p * p > m) break;
        if (m % p == 0) {
            int e = 0;
            do { m /= p; e++; } while (m % p == 0);
            fl.p[fl.count] = p;
            fl.e[fl.count] = e;
            fl.count++;
        }
    }
    if (m > 1) {
        fl.p[fl.count] = m;
        fl.e[fl.count] = 1;
        fl.count++;
    }
    return exact_R_from_factors(a, &fl, cap, divs, cand, ratios);
}

int main(int argc, char **argv) {
    if (argc != 3) { printf("usage: %s START END\n", argv[0]); return 2; }
    START_A = strtoull(argv[1], 0, 10); END_A = strtoull(argv[2], 0, 10);
    if (START_A < 1) { printf("FATAL: START must be at least 1\n"); return 2; }
    if ((END_A >> SHIFT) > (uint64_t)MAX_SIEVE * MAX_SIEVE - BLOCK_SIZE) { printf("FATAL: END is too large for the prime table\n"); return 2; }
    init_sieve(MAX_SIEVE);

    uint64_t *t_divs = malloc(TABLE * sizeof(uint64_t));
    uint64_t *t_cand = malloc(TABLE * sizeof(uint64_t));
    double *t_ratios = malloc(TABLE * sizeof(double));

    double r1 = exact_R_single(387383296ULL, 10.0, t_divs, t_cand, t_ratios);
    double r2 = exact_R_single(575651577856ULL, 10.0, t_divs, t_cand, t_ratios);
    if (fabs(r1 - 3080145.0 / 1507328.0) > 1e-12 || fabs(r2 - 4580175615.0 / 2239889408.0) > 1e-12) { printf("SELF-TEST FAILED\n"); return 1; }
    free(t_divs); free(t_cand); free(t_ratios);

    uint64_t first = (START_A + (STEP - 1)) & ~(STEP - 1);
    if (END_A < START_A || first > END_A) {                  // no multiple of STEP in the range
        printf("CHUNK %llu %llu done in 0.0 s: first a with R > %.8f: 0 (R = %.12f)\n", (unsigned long long)START_A,
               (unsigned long long)END_A, TARGET_RATIO, 0.0);
        return 0;
    }
    uint64_t total_steps = (END_A - first) / STEP + 1;
    uint64_t num_blocks = (total_steps + BLOCK_SIZE - 1) / BLOCK_SIZE;

    uint64_t found_a = 0;
    double found_r = 0.0;

    struct timespec ts_start, ts_now;
    clock_gettime(CLOCK_MONOTONIC, &ts_start);

    #pragma omp parallel
    {
        uint64_t *divs = malloc(TABLE * sizeof(uint64_t));
        uint64_t *cand = malloc(TABLE * sizeof(uint64_t));
        double *ratios = malloc(TABLE * sizeof(double));
        uint64_t *rem = malloc(BLOCK_SIZE * sizeof(uint64_t));
        FactorList *fl_arr = malloc(BLOCK_SIZE * sizeof(FactorList));

        #pragma omp for schedule(dynamic, 1)
        for (uint64_t b = 0; b < num_blocks; b++) {
            uint64_t step_start = b * BLOCK_SIZE;
            uint64_t len = BLOCK_SIZE;
            if (step_start + len > total_steps) len = total_steps - step_start;

            uint64_t a0 = first + step_start * STEP;
            if (found_a != 0 && a0 > found_a) continue;

            // 1. Start of the block: remove the power of 2
            for (uint64_t i = 0; i < len; i++) {
                uint64_t a = a0 + i * STEP;
                int v2 = __builtin_ctzll(a);
                fl_arr[i].count = 1;
                fl_arr[i].p[0] = 2;
                fl_arr[i].e[0] = v2;
                rem[i] = a >> v2;
            }

            // 2. Segmented sieve by the odd primes p <= MAX_SIEVE.
            // The integers sieved are m = (a0 >> SHIFT) + i: a >> v2 and a >> SHIFT have the same odd prime factors.
            uint64_t m0 = a0 >> SHIFT;
            uint64_t max_m = m0 + len;
            for (size_t pi = 1; pi < num_primes; pi++) {
                uint64_t p = primes[pi];
                if (p * p > max_m) break;

                uint64_t r = m0 % p;
                uint64_t idx = (r == 0) ? 0 : (p - r);
                for (; idx < len; idx += p) {
                    uint64_t val = rem[idx];
                    int e = 0;
                    do {
                        val /= p;
                        e++;
                    } while (val % p == 0);
                    rem[idx] = val;
                    int c = fl_arr[idx].count;
                    fl_arr[idx].p[c] = p;
                    fl_arr[idx].e[c] = e;
                    fl_arr[idx].count = c + 1;
                }
            }

            // 3. Exact evaluation on the sieved block
            for (uint64_t i = 0; i < len; i++) {
                uint64_t a = a0 + i * STEP;
                if (found_a != 0 && a > found_a) break;

                if (rem[i] > 1) {
                    int c = fl_arr[i].count;
                    fl_arr[i].p[c] = rem[i];
                    fl_arr[i].e[c] = 1;
                    fl_arr[i].count = c + 1;
                }

                // Shortcut: if a + 1 is prime then R(a) <= (a+1)/a <= 2 < TARGET_RATIO
                if (is_prime(a + 1)) continue;

                if (exact_R_from_factors(a, &fl_arr[i], TARGET_RATIO, divs, cand, ratios) == 0.0) {
                    double true_r = exact_R_from_factors(a, &fl_arr[i], 10.0, divs, cand, ratios);
                    if (true_r > TARGET_RATIO) {
                        #pragma omp critical
                        {
                            if (found_a == 0 || a < found_a) {
                                found_a = a;
                                found_r = true_r;
                                printf("REPORT: a = %llu, R(a) = %.12f\n",
                                       (unsigned long long)a, true_r);
                                fflush(stdout);
                            }
                        }
                    }
                }
            }

        }

        free(divs); free(cand); free(ratios); free(rem); free(fl_arr);
    }

    clock_gettime(CLOCK_MONOTONIC, &ts_now);
    double total_sec = (ts_now.tv_sec - ts_start.tv_sec) + (ts_now.tv_nsec - ts_start.tv_nsec) * 1e-9;
    printf("CHUNK %llu %llu done in %.1f s: first a with R > %.8f: %llu (R = %.12f)\n", (unsigned long long)START_A, (unsigned long long)END_A,
           total_sec, TARGET_RATIO, (unsigned long long)found_a, found_r);
    return 0;
}
