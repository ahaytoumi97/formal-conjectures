"""Erdős Problem 51, sprint II: sliding windows and smooth shifted primes for strongly merge-free sets.

Notation as in erdos51_preprint.tex.  For a finite set D of odd primes, N_G = prod_{d in G} (d - 1)
and rho(D) = prod_{d in D} d / (d - 1).  D is strongly merge-free (SMF) if 1 + N_G is composite for
every G in D with |G| >= 2.  P_y is the set of odd primes p with p - 1 y-smooth.

Modes (all write their results to stdout; see erdos51_sprint2_probe.md)
  cands-primes LO HI OUT [-c RES MOD] [-x p1,p2,...]
                       candidate file for test_erdos51_window_smf.c: the primes p in [LO, HI],
                       optionally p = RES (mod MOD), without the excluded primes, each with the
                       distinct prime factors of p - 1
  cands-smooth Y B OUT candidate file: the odd primes p <= B with p - 1 Y-smooth
  window X0 X [-c RES MOD] [-x ...] [-a ...]
                       exact search (C helper) over the primes in [X0, X]
  smooth Y B           exact search over P_Y up to B, plus the rigorous tail bound (mode tail)
  tail Y B BENUM       a proved upper bound for prod_{p in P_Y, p > B} p / (p - 1): the product
                       over the enumerated p in (B, BENUM] times exp of Rankin's bound for
                       sum_{m >= BENUM, m Y-smooth} 1/m
  certify d1,d2,...    proofs that D is SMF: a factor below 10^6, a Fermat witness 2 or a
                       Miller-Rabin witness for every 1 + N_G, and a primality proof for every d
  chain X0 [K]         the greedy chain q1 = least prime >= X0, q_{i+1} = least prime = 2 (mod
                       q1...qi), and the chain ceiling (q1 + 1) / (q1 - 1)
  model X0 X NSEEDS    the exact search over the primes in [X0, X] in the random model of the
                       C helper (-r), for the seeds 1..NSEEDS, beside the true maximum
  profile d1,d2,...    who kills the candidates 1 + N_G of D (Track 2, Case C)
  reference window X0 X | reference smooth Y B
                       an independent exact search (sympy primality, no certificates), to
                       cross-check the C helper

Rigour.  The C helper proves every verdict (Lucas certificates for primes, factors or witnesses for
composites).  Window candidates come from a sieve.  Smooth candidates use sympy.isprime, which is
deterministic below 2^64 and never rejects a prime above it: a composite that slipped into a list
could only enlarge the search, so the upper bounds stay valid; every element of a reported set gets
its own primality proof from `certify`.
"""
import math
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

import sympy

HERE = os.path.dirname(os.path.abspath(__file__))
HELPER_SRC = os.path.join(HERE, "test_erdos51_window_smf.c")
TMP = os.environ.get("TMPDIR", "/tmp")
HELPER = os.path.join(TMP, "erdos51_window_smf")


# ---------------------------------------------------------------- helpers

def c_helper():
    """Build the C helper if it is missing or older than its source.  It is compiled under a
    unique name and then renamed, so concurrent runs never see a half-written binary."""
    if not os.path.exists(HELPER) or os.path.getmtime(HELPER) < os.path.getmtime(HELPER_SRC):
        fd, tmp = tempfile.mkstemp(dir=TMP, prefix="erdos51_window_smf.")
        os.close(fd)
        subprocess.check_call(["cc", "-O2", "-o", tmp, HELPER_SRC, "-I/opt/homebrew/include",
                               "-L/opt/homebrew/lib", "-lgmp", "-lm"])
        os.replace(tmp, HELPER)
    return HELPER


def spf_sieve(n):
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def distinct_factors_spf(m, spf):
    fs = []
    while m > 1:
        r = spf[m]
        fs.append(r)
        while m % r == 0:
            m //= r
    return fs


def rho(D):
    r = Fraction(1)
    for d in D:
        r *= Fraction(d, d - 1)
    return r


def smooth_numbers(primes, bound):
    out = [1]
    for p in primes:
        new = []
        for m in out:
            x = m
            while x <= bound:
                new.append(x)
                x *= p
        out = new
    out.sort()
    return out


def write_cands(path, rows):
    with open(path, "w") as f:
        for p, fs in rows:
            f.write(str(p) + " " + " ".join(map(str, fs)) + "\n")
    return len(rows)


def run_on_rows(rows, extra=()):
    """Run the C helper on a candidate list written to a fresh temporary file."""
    fd, path = tempfile.mkstemp(dir=TMP, prefix="erdos51_cands.", suffix=".txt")
    os.close(fd)
    try:
        write_cands(path, rows)
        return run_helper(path, extra)
    finally:
        os.remove(path)


def primes_rows(lo, hi, res=None, mod=None, excl=()):
    spf = spf_sieve(hi)
    excl = set(excl)
    rows = []
    for p in range(max(3, lo), hi + 1):
        if p % 2 == 0 or spf[p] != p or p in excl:
            continue
        if mod is not None and p % mod != res % mod:
            continue
        rows.append((p, distinct_factors_spf(p - 1, spf)))
    return rows


def smooth_rows(y, bound):
    ps = list(sympy.primerange(2, y + 1))
    rows = []
    for m in smooth_numbers(ps, bound - 1):
        if m < 2 or m + 1 > bound:
            continue
        if sympy.isprime(m + 1):
            rows.append((m + 1, [p for p in ps if m % p == 0]))
    return rows


def run_helper(candfile, extra=()):
    out = subprocess.run([c_helper(), candfile, "-q"] + list(extra), capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(out.stderr)
    return out.stdout


def parse_opts(args):
    res = mod = None
    excl, anchors = [], []
    i = 0
    while i < len(args):
        if args[i] == "-c":
            res, mod = int(args[i + 1]), int(args[i + 2])
            i += 3
        elif args[i] == "-x":
            excl = [int(x) for x in args[i + 1].split(",")]
            i += 2
        elif args[i] == "-a":
            anchors = [int(x) for x in args[i + 1].split(",")]
            i += 2
        else:
            raise SystemExit("unknown option " + args[i])
    return res, mod, excl, anchors


# ---------------------------------------------------------------- certificates

SMALL = list(sympy.primerange(3, 10 ** 6))


def composite_proof(n):
    """A proof that n is composite: ('factor', l) with l | n, 1 < l < n, or ('fermat', 2), or
    ('mr', b).  None if no proof is found (then n is a strong probable prime to bases < 200)."""
    for l in SMALL:
        if l * l > n:
            break
        if n % l == 0:
            return ("factor", l)
    if n > 2 and pow(2, n - 1, n) != 1:
        return ("fermat", 2)
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in range(2, 200):
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
            if x == 1:
                return ("mr", b)
        else:
            return ("mr", b)
    return None


def lucas_proof(n, factors):
    """Lucas's test (Selfridge): for each prime r | n - 1, a base b with b^(n-1) = 1 and
    b^((n-1)/r) != 1.  `factors` must be all the prime factors of n - 1."""
    m = n - 1
    for r in factors:
        assert m % r == 0
    t = n - 1
    for r in set(factors):
        while t % r == 0:
            t //= r
    assert t == 1, "incomplete factorisation"
    wit = {}
    for r in set(factors):
        for b in range(2, 1000):
            if pow(b, n - 1, n) != 1:
                return None
            if pow(b, (n - 1) // r, n) != 1:
                wit[r] = b
                break
        else:
            return None
    return wit


MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def is_prime_proved(n):
    """Deterministic Miller-Rabin with the first 13 primes, correct below 3.3*10^24
    (Sorenson-Webster); above that a Lucas proof from a full factorisation of n - 1."""
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    if n < 3317044064679887385961981:
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for b in MR_BASES:
            x = pow(b, d, n)
            if x in (1, n - 1):
                continue
            for _ in range(s - 1):
                x = x * x % n
                if x == n - 1:
                    break
            else:
                return False
        return True
    fs = list(sympy.factorint(n - 1).keys())
    return lucas_proof(n, fs) is not None


def certify(D):
    D = sorted(D)
    for d in D:
        assert d % 2 == 1 and is_prime_proved(d), d
    k = len(D)
    stats = {"factor": 0, "fermat": 0, "mr": 0}
    worst = 0
    for mask in range(1, 1 << k):
        if bin(mask).count("1") < 2:
            continue
        n = 1
        for i in range(k):
            if mask >> i & 1:
                n *= D[i] - 1
        n += 1
        pr = composite_proof(n)
        if pr is None:
            return False, "no compositeness proof for 1 + N_G = %d" % n
        stats[pr[0]] += 1
        if pr[0] == "factor":
            worst = max(worst, pr[1])
    return True, stats, worst


# ---------------------------------------------------------------- modes

def mode_cands_primes(args):
    lo, hi, out = int(float(args[0])), int(float(args[1])), args[2]
    res, mod, excl, _ = parse_opts(args[3:])
    print("wrote", write_cands(out, primes_rows(lo, hi, res, mod, excl)), "candidates to", out)


def mode_cands_smooth(args):
    y, bound, out = int(args[0]), int(float(args[1])), args[2]
    print("wrote", write_cands(out, smooth_rows(y, bound)), "candidates to", out)


def mode_window(args):
    x0, x = int(float(args[0])), int(float(args[1]))
    res, mod, excl, anchors = parse_opts(args[2:])
    rows = primes_rows(x0, x, res, mod, excl)
    have = {p for p, _ in rows}
    spf = spf_sieve(max(anchors) if anchors else 2)
    for a in anchors:
        if a not in have:
            rows.append((a, distinct_factors_spf(a - 1, spf)))
    rows.sort()
    extra = ["-a", ",".join(map(str, anchors))] if anchors else []
    sys.stdout.write(run_on_rows(rows, extra))


def rankin_tail(y, x):
    """A proved upper bound for sum_{m >= x, m y-smooth} 1/m: x^(-s) prod_{l <= y} 1/(1 - l^(s-1)),
    minimised over a grid of s in (0, 1).  It is evaluated in floating point and then enlarged by
    the relative margin 1e-9, far above the rounding error."""
    ps = list(sympy.primerange(2, y + 1))
    best = None
    for i in range(1, 200):
        s = i / 200
        v = math.exp(-s * math.log(x))
        for l in ps:
            v /= 1 - l ** (s - 1)
        if best is None or v < best:
            best = v
    return best * (1 + 1e-9)


def tail_bound(y, bound, benum):
    """An upper bound for T - 1, where T = prod_{p in P_y, p > B} p / (p - 1).  T - 1 is returned
    instead of T, because T - 1 can be far below the precision of a float near 1.  The relative
    margin 1e-9 covers the rounding errors of the sum."""
    rows = smooth_rows(y, benum)
    logt = sum(math.log1p(1 / (p - 1)) for p, _ in rows if p > bound)
    r = rankin_tail(y, benum)
    return math.expm1((logt + r) * (1 + 1e-9)) * (1 + 1e-9), len(rows), r


def up(x, sig=4):
    """x rounded up to sig significant digits, as a string."""
    if x <= 0:
        return "0"
    e = math.floor(math.log10(x)) - sig + 1
    return "%.*e" % (sig - 1, math.ceil(x / 10.0 ** e * (1 + 1e-12)) * 10.0 ** e)


def mode_tail(args):
    y, bound, benum = int(args[0]), int(float(args[1])), int(float(args[2]))
    tm1, n, r = tail_bound(y, bound, benum)
    print("y %d: %d primes of P_y up to %.3g; Rankin tail beyond it %.3e; "
          "prod over P_y above %.3g is at most 1 + %s" % (y, n, benum, r, bound, up(tm1)))


def mode_smooth(args):
    y, bound = int(args[0]), int(float(args[1]))
    benum = int(float(args[2])) if len(args) > 2 else bound
    rows = smooth_rows(y, bound)
    out = run_on_rows(rows)
    sys.stdout.write("P_%d up to %.3g: %d primes\n" % (y, bound, len(rows)) + out)
    if benum > bound:
        tm1, n, r = tail_bound(y, bound, benum)
        print("tail factor over P_%d above %.3g: at most 1 + %s (Rankin beyond %.3g: %.3e)"
              % (y, bound, up(tm1), benum, r))


def mode_model(args):
    """Samples of the random model (Heuristic 4.12 of the preprint) against the true maximum."""
    import statistics
    from concurrent.futures import ThreadPoolExecutor
    x0, x, nseeds = int(float(args[0])), int(float(args[1])), int(args[2])
    rows = primes_rows(x0, x)
    c_helper()  # build the helper once, before the threads start

    def final(extra):
        out = run_on_rows(rows, extra)
        m = re.search(r"final ([0-9.]+) (\[.*\])", out)
        return float(m.group(1)), m.group(2)

    true_value, true_set = final([])
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 1) as ex:
        samples = list(ex.map(lambda seed: final(["-r", str(seed)]), range(1, nseeds + 1)))
    vals = [v for v, _ in samples]
    print("true maximum over the primes in [%d, %d]: %.12f %s" % (x0, x, true_value, true_set))
    print("model, %d seeds: min %.9f, median %.9f, max %.9f" % (nseeds, min(vals),
          statistics.median(vals), max(vals)))
    print("share of samples below the true maximum: %.2f (equal: %d)" % (
        sum(v < true_value - 1e-12 for v in vals) / nseeds,
        sum(abs(v - true_value) <= 1e-12 for v in vals)))


def mode_reference(args):
    """An independent exact search, for cross-checks of the C helper: plain branch and bound with
    sympy's isprime and no certificates.  `reference window X0 X` or `reference smooth Y B`."""
    if args[0] == "window":
        rows = primes_rows(int(float(args[1])), int(float(args[2])))
    elif args[0] == "smooth":
        rows = smooth_rows(int(args[1]), int(float(args[2])))
    else:
        raise SystemExit("reference window X0 X | reference smooth Y B")
    cands = [p for p, _ in rows]
    W = [math.log1p(1 / (p - 1)) for p in cands]
    best = [0.0, []]
    nodes = [0]
    cache = {}

    def isp(n):
        if n not in cache:
            cache[n] = sympy.isprime(n)
        return cache[n]

    def dfs(S, prods, logr, cand):
        # prods: N_H for every subset H of S, the empty one included; cand: the candidates that
        # keep S strongly merge-free
        nodes[0] += 1
        if logr > best[0]:
            best[0], best[1] = logr, list(S)
        rem = sum(W[i] for i in cand)
        for t, i in enumerate(cand):
            if logr + rem < best[0] - 1e-9:
                break
            rem -= W[i]
            new = [x * (cands[i] - 1) for x in prods]
            nxt = [j for j in cand[t + 1:] if not any(isp(x * (cands[j] - 1) + 1) for x in new)]
            dfs(S + [i], prods + new, logr + W[i], nxt)

    dfs([], [1], 0.0, list(range(len(cands))))
    D = [cands[i] for i in best[1]]
    r = rho(D)
    print("reference search (sympy primality, no certificates): candidates %d, nodes %d, "
          "max %.12f %s" % (len(cands), nodes[0], r.numerator / r.denominator, D))


def mode_certify(args):
    D = [int(x) for x in args[0].split(",")]
    res = certify(D)
    r = rho(D)
    print("D =", sorted(D), " rho = %.15f" % (r.numerator / r.denominator))
    print("SMF certified:", res)


def mode_chain(args):
    x0 = int(args[0])
    K = int(args[1]) if len(args) > 1 else 6
    q = sympy.nextprime(x0 - 1)
    chain, P = [q], q
    while len(chain) < K:
        c = P + 2
        while not (c % 2 == 1 and sympy.isprime(c)):
            c += P
            if c > 10 ** 40:
                break
        if c > 10 ** 40:
            break
        chain.append(c)
        P *= c
    r = rho(chain)
    print("chain from %d: %s" % (x0, chain))
    print("rho = %.15f, ceiling (q1+1)/(q1-1) = %.15f" % (r.numerator / r.denominator,
                                                       (chain[0] + 1) / (chain[0] - 1)))


def mode_profile(args):
    """Who kills the candidates 1 + N_G (|G| >= 2) of D: an element of D, a small prime outside D,
    an algebraic factorisation (N_G = X^k with k odd >= 3, or 4 Y^4), or only a large factor."""
    D = sorted(int(x) for x in args[0].split(","))
    z = int(args[1]) if len(args) > 1 else 1000
    Dset = set(D)
    k = len(D)
    cnt = {"element of D": 0, "small prime outside D": 0, "algebraic only": 0, "large factor only": 0}
    first_killer = {}
    for mask in range(1, 1 << k):
        if bin(mask).count("1") < 2:
            continue
        N = 1
        for i in range(k):
            if mask >> i & 1:
                N *= D[i] - 1
        n = N + 1
        lpf = None
        for l in SMALL:
            if l > z:
                break
            if n % l == 0:
                lpf = l
                break
        killers_in_D = [d for d in D if n % d == 0 and n > d]
        if killers_in_D:
            cnt["element of D"] += 1
            first_killer[min(killers_in_D)] = first_killer.get(min(killers_in_D), 0) + 1
        elif lpf is not None:
            cnt["small prime outside D"] += 1
        elif is_binomial(N):
            cnt["algebraic only"] += 1
        else:
            cnt["large factor only"] += 1
    tot = sum(cnt.values())
    print("D =", D, " groups:", tot, " z =", z)
    for key, v in cnt.items():
        print("  %-24s %6d  (%.1f%%)" % (key, v, 100 * v / tot))
    print("  least killing element of D:", dict(sorted(first_killer.items())))


def is_binomial(N):
    """N = X^k (k >= 3 odd, X >= 2) or N = 4 Y^4 (Y >= 2)."""
    for k in range(3, N.bit_length() + 1, 2):
        x = sympy.integer_nthroot(N, k)
        if x[1] and x[0] >= 2:
            return True
    if N % 4 == 0:
        y, exact = sympy.integer_nthroot(N // 4, 4)
        if exact and y >= 2:
            return True
    return False


MODES = {
    "cands-primes": mode_cands_primes, "cands-smooth": mode_cands_smooth, "window": mode_window,
    "smooth": mode_smooth, "tail": mode_tail, "certify": mode_certify, "chain": mode_chain,
    "profile": mode_profile, "model": mode_model, "reference": mode_reference,
}

if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in MODES:
        print(__doc__)
        sys.exit(1)
    MODES[sys.argv[1]](sys.argv[2:])
