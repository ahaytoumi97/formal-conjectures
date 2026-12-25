/*
 * Erdős Problem 51: exact branch and bound for strongly merge-free sets over a candidate list.
 * Helper of test_erdos51_window_smf.py (sprint II, erdos51_sprint2_probe.md).
 *
 * A finite set D of odd primes is strongly merge-free (SMF) if 1 + prod_{d in G} (d - 1) is
 * composite for every G in D with |G| >= 2.  Given a list of candidate primes, the program finds
 * the largest rho(D) = prod d / (d - 1) over all SMF sets D made of candidates (and containing
 * the anchors, if any), or lists every such D with rho(D) > T.
 *
 *   window_smf CANDFILE [-a a1,a2,...] [-T thr] [-q] [-r seed]
 *
 * CANDFILE has one candidate per line: the prime p, then the distinct prime factors of p - 1,
 * separated by spaces (all below 2^64).  The candidates must be odd primes in increasing order.
 * -a: anchors, candidates that every set must contain (they must form an SMF set).
 * -T: listing mode, print every SMF set with rho > thr.
 * -q: quiet, print only the final result.
 * -r: random model (Heuristic 4.12 of the preprint) instead of primality: a number with a prime
 *     factor <= 997 is composite; one below 997^2 without such a factor is prime; any other n is
 *     "prime" with probability e^gamma log(1000) / log(n), decided by a hash of (n, seed).  The
 *     result of such a run is a sample of the model, not a statement about the integers.
 *
 * The search follows test_erdos51_sfsearch.c of the preprint.  It visits sets in increasing
 * order; the candidates of a node are the larger candidates p that keep the set SMF, and
 * rho(S) * prod_{candidates} p / (p - 1) is an exact bound for the subtree.  A subtree is pruned
 * only when its bound is below the incumbent (or T) by more than 1e-9 in log rho.  Groups that
 * meet the anchors are tested like all other groups.
 *
 * Rigour.  n = 1 + y (p - 1) is declared composite only with a proof: a prime l <= 997 with
 * l | n and n > l, a Fermat witness 2^(n-1) != 1 (mod n), or a Miller-Rabin witness below 200.
 * It is declared prime only with a Lucas certificate (Selfridge's form) built from the
 * factorisation of n - 1, the product of the numbers d - 1 of the group.  The certificate trusts
 * that the factors listed in CANDFILE are prime; the driver test_erdos51_window_smf.py takes them
 * from a sieve or from the primes up to y.  A number with neither
 * proof is counted as "uncertified", printed on stderr and treated as prime: this can only remove
 * sets, so a run with uncertified numbers is not a proof of its upper bound.
 *
 * Build: cc -O2 -o window_smf test_erdos51_window_smf.c -I/opt/homebrew/include \
 *          -L/opt/homebrew/lib -lgmp -lm
 */
#include <stdio.h>
#include <gmp.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define MAXD 17          /* sets of at most 16 primes */
#define MAXF 16          /* distinct prime factors of p - 1 */
#define NSMALL 167       /* odd primes 3..997 */
#define LMAX 997

static uint64_t *P;              /* candidates */
static double *W;                /* log(p / (p - 1)) */
static uint16_t *RES;            /* RES[i * NSMALL + j] = (P[i] - 1) mod small[j] */
static uint64_t (*FAC)[MAXF];    /* distinct prime factors of P[i] - 1 */
static uint8_t *NFAC;
static uint32_t NP;
static uint32_t small_p[NSMALL];
static uint8_t is_small_prime[LMAX + 1];

static int mode_threshold = 0, quiet = 0;
static uint64_t model_seed = 0;      /* 0: true primality; otherwise the random model */
static uint64_t n_model_primes = 0;
static double T = 0.0, best = -1.0;
static uint32_t best_set[MAXD], best_len = 0;
static uint32_t S[MAXD];
static uint64_t nodes = 0, tests = 0, by_small = 0, by_fermat = 0, n_lucas = 0, n_uncert = 0;
static uint64_t depth_limited = 0, n_listed = 0;
static int max_depth = 0;
#define MARGIN 1e-9

static mpz_t *prods;             /* products of the subsets of S; level d holds 2^d of them */
static uint32_t *pmask;
static uint16_t *pbad;           /* pbad[k*NSMALL+j]: residue r of p-1 with l | 1 + y r, or 0xFFFF */
static mpz_t tn, te, tr, tb, mt, mx, mb;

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

/* Lucas (Selfridge): n prime iff for each prime r | n - 1 some b has b^(n-1) = 1 and
   b^((n-1)/r) != 1.  Returns 1 (proved prime), 0 (proved composite), -1 (no certificate). */
static int lucas(const mpz_t n, const uint64_t *rs, int nr) {
    mpz_sub_ui(te, n, 1);
    for (int i = 0; i < nr; i++) {
        int done = 0;
        for (uint32_t b = 2; b < 200 && !done; b++) {
            mpz_set_ui(tb, b);
            mpz_powm(tr, tb, te, n);
            if (mpz_cmp_ui(tr, 1) != 0) return 0;
            mpz_divexact_ui(tr, te, rs[i]);
            mpz_powm(tr, tb, tr, n);
            if (mpz_cmp_ui(tr, 1) != 0) done = 1;
        }
        if (!done) return mr_composite(n) ? 0 : -1;
    }
    return 1;
}

static void add_factors(uint64_t *rs, int *nr, uint32_t ci) {
    for (int f = 0; f < NFAC[ci]; f++) {
        uint64_t r = FAC[ci][f];
        int seen = 0;
        for (int t = 0; t < *nr; t++) if (rs[t] == r) { seen = 1; break; }
        if (!seen) rs[(*nr)++] = r;
    }
}

static uint64_t splitmix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

/* the random model's verdict for tn, which has no prime factor <= 997 */
static int model_prime(void) {
    if (mpz_cmp_ui(tn, 994009) < 0) return 1;        /* below 997^2: prime */
    long e;
    double m = mpz_get_d_2exp(&e, tn);
    double ln = log(m) + (double)e * log(2.0);
    double prob = 1.7810724179901979 * log(1000.0) / ln;   /* e^gamma log 1000 / log n */
    uint64_t lo = mpz_getlimbn(tn, 0);
    uint64_t h = splitmix64(lo ^ splitmix64(mpz_fdiv_ui(tn, 1000000007UL) + 0x1234567ULL * model_seed));
    h = splitmix64(h ^ model_seed);
    double u = (double)(h >> 11) * (1.0 / 9007199254740992.0);
    if (u < prob) { n_model_primes++; return 1; }
    return 0;
}

/* is n = 1 + prods[k] * (P[qi] - 1) prime?  prods[k] is the product over the subset pmask[k]
   of S[0..depth]. */
static int is_prime_candidate(uint32_t k, uint32_t qi, int depth) {
    tests++;
    uint64_t q1 = P[qi] - 1;
    const uint16_t *bad = pbad + (size_t)k * NSMALL;
    const uint16_t *res = RES + (size_t)qi * NSMALL;
    mpz_mul_ui(tn, prods[k], q1);
    mpz_add_ui(tn, tn, 1);
    if (mpz_cmp_ui(tn, LMAX) <= 0) return is_small_prime[mpz_get_ui(tn)];
    for (int j = 0; j < NSMALL; j++)
        if (res[j] == bad[j]) { by_small++; return 0; }    /* l | n and n > LMAX >= l */
    if (model_seed) return model_prime();
    mpz_sub_ui(te, tn, 1);
    mpz_set_ui(tb, 2);
    mpz_powm(tr, tb, te, tn);
    if (mpz_cmp_ui(tr, 1) != 0) { by_fermat++; return 0; }
    uint64_t rs[MAXF * MAXD + MAXF];
    int nr = 0;
    uint32_t m = pmask[k];
    for (int pos = 0; pos <= depth; pos++)
        if ((m >> pos) & 1) add_factors(rs, &nr, S[pos]);
    add_factors(rs, &nr, qi);
    int v = lucas(tn, rs, nr);
    if (v == 1) { n_lucas++; return 1; }
    if (v == 0) { by_fermat++; return 0; }
    n_uncert++;
    gmp_fprintf(stderr, "uncertified %Zd\n", tn);
    return 1;
}

static void report(const char *tag, int depth, double logr) {
    /* S holds indices; print the set sorted */
    uint64_t v[MAXD];
    for (int i = 0; i < depth; i++) v[i] = P[S[i]];
    for (int i = 1; i < depth; i++)
        for (int j = i; j > 0 && v[j - 1] > v[j]; j--) { uint64_t t = v[j]; v[j] = v[j - 1]; v[j - 1] = t; }
    printf("%s %.12f [", tag, exp(logr));
    for (int i = 0; i < depth; i++) printf("%llu%s", (unsigned long long)v[i], i + 1 < depth ? ", " : "");
    printf("]\n");
    fflush(stdout);
}

/* add candidate pi at position depth: fill level products */
static void push(int depth, uint32_t pi) {
    uint32_t np2 = 1u << depth;
    S[depth] = pi;
    for (uint32_t k = 0; k < np2; k++) {
        mpz_mul_ui(prods[np2 + k], prods[k], P[pi] - 1);
        pmask[np2 + k] = pmask[k] | (1u << depth);
        set_bad(np2 + k);
    }
}

/* can qi join S[0..depth] (with S[depth] just pushed)?  test the groups containing S[depth] */
static int compatible_new(int depth, uint32_t qi) {
    uint32_t np2 = 1u << depth;
    for (uint32_t k = 0; k < np2; k++)
        if (is_prime_candidate(np2 + k, qi, depth)) return 0;
    return 1;
}

/* can qi join S[0..depth-1]?  test every nonempty subset of S[0..depth-1] */
static int compatible_all(int depth, uint32_t qi) {
    for (int d = 0; d < depth; d++) {
        uint32_t np2 = 1u << d;
        for (uint32_t k = 0; k < np2; k++)
            if (is_prime_candidate(np2 + k, qi, d)) return 0;
    }
    return 1;
}

static void dfs(int depth, double logr, uint32_t *cand, uint32_t nc) {
    nodes++;
    if (depth > max_depth) max_depth = depth;
    if (mode_threshold) {
        if (logr > T - MARGIN) { n_listed++; report("set", depth, logr); }
    } else if (logr > best + 1e-15) {
        best = logr; best_len = depth;
        memcpy(best_set, S, sizeof(uint32_t) * depth);
        if (!quiet) report("best", depth, logr);
    }
    if (depth + 1 >= MAXD) { if (nc) depth_limited++; return; }
    double rem = 0;
    for (uint32_t i = 0; i < nc; i++) rem += W[cand[i]];
    uint32_t *nxt = malloc(sizeof(uint32_t) * (nc ? nc : 1));
    for (uint32_t i = 0; i < nc; i++) {
        double floor_ = mode_threshold ? T : best;
        if (logr + rem < floor_ - MARGIN) break;
        rem -= W[cand[i]];
        uint32_t pi = cand[i];
        push(depth, pi);
        uint32_t nn = 0;
        for (uint32_t t = i + 1; t < nc; t++)
            if (compatible_new(depth, cand[t])) nxt[nn++] = cand[t];
        dfs(depth + 1, logr + W[pi], nxt, nn);
    }
    free(nxt);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s CANDFILE [-a a1,a2,...] [-T thr] [-q]\n", argv[0]);
        return 1;
    }
    const char *anchors = NULL;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-a") && i + 1 < argc) anchors = argv[++i];
        else if (!strcmp(argv[i], "-T") && i + 1 < argc) { mode_threshold = 1; T = log(atof(argv[++i])); }
        else if (!strcmp(argv[i], "-q")) quiet = 1;
        else if (!strcmp(argv[i], "-r") && i + 1 < argc) model_seed = strtoull(argv[++i], 0, 10);
        else { fprintf(stderr, "unknown option %s\n", argv[i]); return 1; }
    }
    /* small primes */
    {
        uint8_t comp[LMAX + 1] = {0};
        int c = 0;
        for (int n = 2; n <= LMAX; n++) {
            if (comp[n]) continue;
            is_small_prime[n] = 1;
            if (n > 2) small_p[c++] = n;
            for (int m = 2 * n; m <= LMAX; m += n) comp[m] = 1;
        }
    }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror("candidates"); return 1; }
    size_t cap = 1024;
    P = malloc(sizeof(uint64_t) * cap);
    FAC = malloc(sizeof(*FAC) * cap);
    NFAC = malloc(cap);
    char line[4096];
    NP = 0;
    while (fgets(line, sizeof line, f)) {
        char *s = line, *e;
        unsigned long long p = strtoull(s, &e, 10);
        if (e == s) continue;
        if (NP == cap) {
            cap *= 2;
            P = realloc(P, sizeof(uint64_t) * cap);
            FAC = realloc(FAC, sizeof(*FAC) * cap);
            NFAC = realloc(NFAC, cap);
        }
        if (NP && p <= P[NP - 1]) { fprintf(stderr, "candidates not increasing at %llu\n", p); return 1; }
        if (p < 3 || p % 2 == 0) { fprintf(stderr, "bad candidate %llu\n", p); return 1; }
        P[NP] = p;
        NFAC[NP] = 0;
        uint64_t m = p - 1, prod = 1;
        s = e;
        for (;;) {
            unsigned long long r = strtoull(s, &e, 10);
            if (e == s) break;
            s = e;
            if (NFAC[NP] >= MAXF) { fprintf(stderr, "too many factors\n"); return 1; }
            if (r < 2 || m % r) { fprintf(stderr, "bad factor %llu of %llu - 1\n", r, p); return 1; }
            FAC[NP][NFAC[NP]++] = r;
            while (m % r == 0) { m /= r; prod *= r; }
        }
        if (m != 1) { fprintf(stderr, "incomplete factorisation of %llu - 1\n", p); return 1; }
        (void)prod;
        NP++;
    }
    fclose(f);
    W = malloc(sizeof(double) * NP);
    RES = malloc(sizeof(uint16_t) * (size_t)NP * NSMALL);
    for (uint32_t c = 0; c < NP; c++) {
        W[c] = log1p(1.0 / (double)(P[c] - 1));
        for (int j = 0; j < NSMALL; j++) RES[(size_t)c * NSMALL + j] = (uint16_t)((P[c] - 1) % small_p[j]);
    }
    size_t pc = (size_t)1 << MAXD;
    prods = malloc(sizeof(mpz_t) * pc);
    pmask = malloc(sizeof(uint32_t) * pc);
    pbad = malloc(sizeof(uint16_t) * pc * NSMALL);
    for (size_t k = 0; k < pc; k++) mpz_init(prods[k]);
    mpz_inits(tn, te, tr, tb, mt, mx, mb, NULL);
    mpz_set_ui(prods[0], 1);
    pmask[0] = 0;
    set_bad(0);
    /* anchors */
    uint8_t *is_anchor = calloc(NP, 1);
    int depth = 0;
    double logr = 0.0;
    if (anchors) {
        char *buf = strdup(anchors), *tok = strtok(buf, ",");
        while (tok) {
            unsigned long long a = strtoull(tok, 0, 10);
            uint32_t ai = NP;
            for (uint32_t c = 0; c < NP; c++) if (P[c] == a) { ai = c; break; }
            if (ai == NP) { fprintf(stderr, "anchor %llu not among the candidates\n", a); return 1; }
            if (depth >= MAXD - 2) { fprintf(stderr, "at most %d anchors\n", MAXD - 2); return 1; }
            /* the anchor must be compatible with the anchors so far */
            if (!compatible_all(depth, ai)) {
                fprintf(stderr, "anchors are not strongly merge-free (at %llu)\n", a); return 1;
            }
            push(depth, ai);
            is_anchor[ai] = 1;
            logr += W[ai];
            depth++;
            tok = strtok(NULL, ",");
        }
        free(buf);
    }
    uint32_t *cand = malloc(sizeof(uint32_t) * (NP ? NP : 1)), nc = 0;
    for (uint32_t c = 0; c < NP; c++) {
        if (is_anchor[c]) continue;
        if (compatible_all(depth, c)) cand[nc++] = c;
    }
    double tot = 0;
    for (uint32_t c = 0; c < NP; c++) tot += W[c];
    printf("candidates %u (from %llu to %llu), anchors %d, compatible %u, rho of all candidates %.9f%s\n",
           NP, NP ? (unsigned long long)P[0] : 0ULL, NP ? (unsigned long long)P[NP - 1] : 0ULL, depth, nc,
           exp(tot), mode_threshold ? ", listing" : "");
    fflush(stdout);
    dfs(depth, logr, cand, nc);
    if (!mode_threshold) {
        memcpy(S, best_set, sizeof(uint32_t) * best_len);
        report("final", best_len, best);
    } else {
        printf("listed %llu sets\n", (unsigned long long)n_listed);
    }
    printf("nodes %llu, tests %llu, composite by a small prime %llu, by Fermat or MR %llu, "
           "primes proved by Lucas %llu, uncertified %llu\n",
           (unsigned long long)nodes, (unsigned long long)tests, (unsigned long long)by_small,
           (unsigned long long)by_fermat, (unsigned long long)n_lucas, (unsigned long long)n_uncert);
    printf("largest depth %d (limit %d), nodes stopped by the depth limit %llu\n", max_depth, MAXD - 1,
           (unsigned long long)depth_limited);
    if (depth_limited) printf("WARNING: the depth limit was reached; the search is not exhaustive\n");
    if (n_uncert) printf("WARNING: uncertified numbers were treated as prime; not a proof\n");
    if (model_seed) printf("RANDOM MODEL, seed %llu: %llu model primes; not a statement about the integers\n",
                           (unsigned long long)model_seed, (unsigned long long)n_model_primes);
    return 0;
}
