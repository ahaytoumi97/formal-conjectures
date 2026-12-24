/*
 * Erdős Problem 51: exact branch and bound for strongly merge-free sets of odd primes.
 * Helper of search_adversarial_sf.py.
 *
 * A finite set D of odd primes is strongly merge-free if 1 + prod_{d in G} (d - 1) is composite
 * for every G in D with |G| >= 2.  The search finds the largest rho(D) = prod d / (d - 1) over all
 * strongly merge-free D whose elements are at most X, or lists every such D with rho(D) > T.
 *
 *   sfsearch X all   [T]   all odd primes <= X
 *   sfsearch X mod15 [T]   D = {3, 5} u E with E a set of primes p = 2 (mod 15), 17 <= p <= X.
 *                          Every group meeting {3, 5} is then divisible by 3 or by 5 (its least
 *                          element a has a - 1 = -1 and every other d has d - 1 = 1 mod a), so
 *                          only the groups inside E are tested.
 *
 * Without T the program maximises (branch and bound with the incumbent); with T it lists every
 * set with rho > T.  Sets are visited in increasing order of their elements; the candidates of
 * a node are the larger primes p such that adding p keeps the set strongly merge-free.  The bound
 * rho(S) * prod_{candidates} p / (p - 1) is exact for that subtree.  A subtree is pruned only when
 * its bound is below the incumbent (or the threshold T) by more than 1e-9 in log rho, which is far
 * above the rounding error of the sums, so pruning never discards a set that could be better.
 * In listing mode every set with log rho > log T - 1e-9 is printed; compare the listed sets with
 * T exactly.  Sets have at most MAXD - 1 primes; the program counts the nodes where this limit
 * stopped the search and prints the largest depth reached.
 *
 * Rigour.  A number n = 1 + y (q - 1) is declared composite only with a proof: a prime l <= 997
 * with l | n and n > l, or a Fermat witness 2^(n-1) != 1 (mod n).  It is declared prime only
 * with a proof: Lucas's test in Selfridge's form, using the factorisation of n - 1, which is the
 * product of the numbers d - 1 of the group (all factored by a sieve).  A number that passes
 * Fermat's test but whose Lucas certificate is not found with bases below 200 gets a Miller-Rabin
 * test with the same bases (Carmichael numbers land here); if that finds no proof of
 * compositeness either, the number is counted as "uncertified", printed on stderr, and treated as
 * prime (this would only remove sets).
 *
 * Build: cc -O2 -o sfsearch test_erdos51_sfsearch.c -I/opt/homebrew/include -L/opt/homebrew/lib -lgmp -lm
 */
#include <stdio.h>
#include <gmp.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXD 16          /* maximal depth: sets of at most 15 primes */
#define NSMALL 167       /* odd primes 3..997 */
#define LMAX 997

static uint32_t X;
static uint32_t *spf;            /* least prime factor, for factoring p - 1 */
static uint32_t *P;              /* candidate primes */
static double *W;                /* log(p / (p - 1)) */
static uint16_t *RES;            /* RES[i * NSMALL + j] = (P[i] - 1) mod small[j] */
static uint32_t (*FAC)[8];       /* distinct prime factors of P[i] - 1 */
static uint8_t *NFAC;
static uint32_t NP;
static uint32_t small_p[NSMALL];
static uint8_t is_small_prime[LMAX + 1];

static int mode_threshold = 0;   /* 1: list every set with log rho > T */
static double T = 0.0, best = 0.0, base_log = 0.0;
static int base_mode15 = 0;
static uint32_t best_set[MAXD], best_len = 0;
static uint32_t S[MAXD];
static uint64_t nodes = 0, tests = 0, by_small = 0, by_fermat = 0, n_lucas = 0, n_uncert = 0;
static uint64_t depth_limited = 0;
static int max_depth = 0;
#define MARGIN 1e-9      /* safety margin in log rho for pruning and listing */
static uint64_t n_listed = 0;

/* products of the subsets of the current set: level d holds 2^d products */
static mpz_t *prods;             /* prods[k] for k < 2^depth; children append */
static uint32_t *pmask;          /* subset mask (bits = positions in S) of prods[k] */
static uint16_t *pbad;           /* pbad[k * NSMALL + j]: residue r of q - 1 with l | 1 + y r, or 0xFFFF */
static mpz_t tn, te, tr, tb;

static uint32_t modinv(uint32_t a, uint32_t m) {
    int64_t t = 0, nt = 1, r = m, nr = a % m;
    while (nr) {
        int64_t qq = r / nr, x;
        x = t - qq * nt; t = nt; nt = x;
        x = r - qq * nr; r = nr; nr = x;
    }
    if (t < 0) t += m;
    return (uint32_t)t;
}

static void set_bad(uint32_t k) {
    for (int j = 0; j < NSMALL; j++) {
        uint32_t l = small_p[j];
        uint32_t ym = mpz_fdiv_ui(prods[k], l);
        pbad[(size_t)k * NSMALL + j] = ym ? (uint16_t)((l - modinv(ym, l)) % l) : 0xFFFF;
    }
}

/* Lucas: n prime iff for each prime r | n - 1 some b has b^(n-1) = 1 and b^((n-1)/r) != 1.
   Returns 1 (proved prime), 0 (proved composite), -1 (no certificate found). */
/* Miller-Rabin with bases below 200: returns 1 with a proof of compositeness (a base b with
   b^(n-1) != 1, or a square root of 1 other than +-1), else 0.  Used when Lucas's test finds no
   certificate, which happens for Carmichael numbers n with lambda(n) | (n - 1) / r. */
static mpz_t mt, mx, mb;
static int mr_composite(const mpz_t n) {
    mpz_sub_ui(mt, n, 1);
    unsigned long s = mpz_scan1(mt, 0);
    mpz_tdiv_q_2exp(mt, mt, s);
    for (uint32_t b = 2; b < 200; b++) {
        mpz_set_ui(mb, b);
        mpz_powm(mx, mb, mt, n);
        mpz_sub_ui(mb, n, 1);
        if (mpz_cmp_ui(mx, 1) == 0 || mpz_cmp(mx, mb) == 0) continue;
        int ok = 0;
        for (unsigned long i = 1; i < s; i++) {
            mpz_mul(mx, mx, mx);
            mpz_mod(mx, mx, n);
            if (mpz_cmp(mx, mb) == 0) { ok = 1; break; }
            if (mpz_cmp_ui(mx, 1) == 0) return 1;
        }
        if (!ok) return 1;
    }
    return 0;
}

static int lucas(const mpz_t n, const uint32_t *rs, int nr) {
    mpz_sub_ui(te, n, 1);
    for (int i = 0; i < nr; i++) {
        int done = 0;
        for (uint32_t b = 2; b < 200 && !done; b++) {
            mpz_set_ui(tb, b);
            mpz_powm(tr, tb, te, n);
            if (mpz_cmp_ui(tr, 1) != 0) return 0;          /* Fermat witness */
            mpz_divexact_ui(tr, te, rs[i]);
            mpz_powm(tr, tb, tr, n);
            if (mpz_cmp_ui(tr, 1) != 0) done = 1;
        }
        if (!done) return mr_composite(n) ? 0 : -1;
    }
    return 1;
}

/* is n = 1 + prods[k] * (P[qi] - 1) prime?  The group is the subset pmask[k] of S plus S[depth]
   (already folded into prods[k]) plus P[qi]. */
static int is_prime_candidate(uint32_t k, uint32_t qi, int depth) {
    tests++;
    uint32_t q = P[qi];
    const uint16_t *bad = pbad + (size_t)k * NSMALL;
    const uint16_t *res = RES + (size_t)qi * NSMALL;
    /* small n: decide exactly */
    if (mpz_cmp_ui(prods[k], 2000) < 0 && (uint64_t)mpz_get_ui(prods[k]) * (q - 1) + 1 <= LMAX) {
        uint64_t n = (uint64_t)mpz_get_ui(prods[k]) * (q - 1) + 1;
        return is_small_prime[n];
    }
    for (int j = 0; j < NSMALL; j++)
        if (res[j] == bad[j]) { by_small++; return 0; }   /* l | n and n > LMAX >= l */
    mpz_mul_ui(tn, prods[k], q - 1);
    mpz_add_ui(tn, tn, 1);
    mpz_sub_ui(te, tn, 1);
    mpz_set_ui(tb, 2);
    mpz_powm(tr, tb, te, tn);
    if (mpz_cmp_ui(tr, 1) != 0) { by_fermat++; return 0; }
    /* probable prime: Lucas certificate from the factorisation of n - 1 */
    uint32_t rs[8 * MAXD + 8];
    int nr = 0;
    uint32_t m = pmask[k];
    for (int pos = 0; pos <= depth; pos++) {
        if (pos < depth && !((m >> pos) & 1)) continue;
        uint32_t di = S[pos];
        for (int f = 0; f < NFAC[di]; f++) {
            uint32_t r = FAC[di][f];
            int seen = 0;
            for (int t = 0; t < nr; t++) if (rs[t] == r) { seen = 1; break; }
            if (!seen) rs[nr++] = r;
        }
    }
    for (int f = 0; f < NFAC[qi]; f++) {
        uint32_t r = FAC[qi][f];
        int seen = 0;
        for (int t = 0; t < nr; t++) if (rs[t] == r) { seen = 1; break; }
        if (!seen) rs[nr++] = r;
    }
    int v = lucas(tn, rs, nr);
    if (v == 1) { n_lucas++; return 1; }
    if (v == 0) { by_fermat++; return 0; }
    n_uncert++;
    gmp_fprintf(stderr, "uncertified %Zd\n", tn);
    return 1;
}

static void report(int depth, double logr) {
    printf("%s %.12f [", mode_threshold ? "set" : "best", exp(logr));
    if (base_mode15) printf("3, 5, ");
    for (int i = 0; i < depth; i++) printf("%u%s", P[S[i]], i + 1 < depth ? ", " : "");
    printf("]\n");
    fflush(stdout);
}

static void dfs(int depth, double logr, uint32_t *cand, uint32_t nc) {
    nodes++;
    if (depth > max_depth) max_depth = depth;
    if (mode_threshold) {
        if (logr > T - MARGIN) { n_listed++; report(depth, logr); }
    } else if (logr > best + 1e-15) {
        best = logr; best_len = depth;
        memcpy(best_set, S, sizeof(uint32_t) * depth);
        report(depth, logr);
    }
    if (depth + 1 >= MAXD) { if (nc) depth_limited++; return; }
    double rem = 0;
    for (uint32_t i = 0; i < nc; i++) rem += W[cand[i]];
    double floor_ = mode_threshold ? T : best;
    uint32_t np2 = 1u << depth;
    uint32_t *nxt = malloc(sizeof(uint32_t) * (nc ? nc : 1));
    for (uint32_t i = 0; i < nc; i++) {
        floor_ = mode_threshold ? T : best;
        if (logr + rem < floor_ - MARGIN) break;
        rem -= W[cand[i]];
        uint32_t pi = cand[i];
        S[depth] = pi;
        /* new products y = x * (p - 1) for every product x of the current level */
        for (uint32_t k = 0; k < np2; k++) {
            mpz_mul_ui(prods[np2 + k], prods[k], P[pi] - 1);
            pmask[np2 + k] = pmask[k] | (1u << depth);
            set_bad(np2 + k);
        }
        uint32_t nn = 0;
        for (uint32_t t = i + 1; t < nc; t++) {
            uint32_t qi = cand[t];
            int ok = 1;
            for (uint32_t k = 0; k < np2 && ok; k++)
                if (is_prime_candidate(np2 + k, qi, depth)) ok = 0;
            if (ok) nxt[nn++] = qi;
        }
        dfs(depth + 1, logr + W[pi], nxt, nn);
    }
    free(nxt);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s X all|mod15 [T]\n", argv[0]);
        return 1;
    }
    X = (uint32_t)strtoul(argv[1], 0, 10);
    base_mode15 = strcmp(argv[2], "mod15") == 0;
    if (argc > 3) { mode_threshold = 1; T = log(atof(argv[3])); }
    uint32_t SV = X > LMAX ? X : LMAX;          /* the sieve also serves the small primes */
    spf = calloc(SV + 1, sizeof(uint32_t));
    for (uint32_t i = 2; i <= SV; i++)
        if (!spf[i])
            for (uint64_t j = i; j <= SV; j += i)
                if (!spf[j]) spf[j] = i;
    for (int n = 2, c = 0; n <= LMAX; n++)
        if (spf[n] == (uint32_t)n) { is_small_prime[n] = 1; if (n > 2) small_p[c++] = n; }
    NP = 0;
    for (uint32_t p = 3; p <= X; p += 2)
        if (spf[p] == p && (!base_mode15 || (p % 15 == 2 && p >= 17))) NP++;
    P = malloc(sizeof(uint32_t) * NP);
    W = malloc(sizeof(double) * NP);
    RES = malloc(sizeof(uint16_t) * (size_t)NP * NSMALL);
    FAC = malloc(sizeof(*FAC) * NP);
    NFAC = malloc(NP);
    uint32_t c = 0;
    for (uint32_t p = 3; p <= X; p += 2) {
        if (spf[p] != p || (base_mode15 && !(p % 15 == 2 && p >= 17))) continue;
        P[c] = p;
        W[c] = log((double)p / (p - 1));
        for (int j = 0; j < NSMALL; j++) RES[(size_t)c * NSMALL + j] = (p - 1) % small_p[j];
        uint32_t m = p - 1;
        NFAC[c] = 0;
        while (m > 1) {
            uint32_t r = spf[m];
            FAC[c][NFAC[c]++] = r;
            while (m % r == 0) m /= r;
        }
        c++;
    }
    size_t cap = (size_t)1 << MAXD;
    prods = malloc(sizeof(mpz_t) * cap);
    pmask = malloc(sizeof(uint32_t) * cap);
    pbad = malloc(sizeof(uint16_t) * cap * NSMALL);
    for (size_t k = 0; k < cap; k++) mpz_init(prods[k]);
    mpz_inits(tn, te, tr, tb, mt, mx, mb, NULL);
    mpz_set_ui(prods[0], 1);
    pmask[0] = 0;
    set_bad(0);
    base_log = base_mode15 ? log(15.0 / 8.0) : 0.0;
    uint32_t *cand = malloc(sizeof(uint32_t) * NP);
    for (uint32_t i = 0; i < NP; i++) cand[i] = i;
    printf("X = %u, mode %s, %u candidate primes%s\n", X, argv[2], NP,
           mode_threshold ? ", listing every set above the threshold" : "");
    dfs(0, base_log, cand, NP);
    if (!mode_threshold) {
        printf("final ");
        memcpy(S, best_set, sizeof(uint32_t) * best_len);
        report(best_len, best);
    } else {
        printf("listed %llu sets\n", (unsigned long long)n_listed);
    }
    printf("nodes %llu, tests %llu, composite by a small prime %llu, by Fermat %llu, "
           "primes proved by Lucas %llu, uncertified %llu\n",
           (unsigned long long)nodes, (unsigned long long)tests, (unsigned long long)by_small,
           (unsigned long long)by_fermat, (unsigned long long)n_lucas,
           (unsigned long long)n_uncert);
    printf("largest depth %d (limit %d), nodes stopped by the depth limit %llu\n", max_depth,
           MAXD - 1, (unsigned long long)depth_limited);
    if (depth_limited) printf("WARNING: the depth limit was reached; the search is not exhaustive\n");
    return 0;
}
