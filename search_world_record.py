"""Erdős Problem 51, Track 3: search for a squarefree record above rho(D*) = 2.0449755486.

A *record* is a finite set D of odd primes such that n = prod D is the least preimage of
a = phi(n) = prod (d - 1) and n / a > rho(D*).  Then sup R >= n / a.

The search extends a base set B (E_8, E_8^+ = E_8 u {12658967}, or D*) by safe primes
p = 47 (mod 60), the shape of every element of D* above 17.  Two filters apply:

1. strong merge-freeness: 1 + (p - 1) * prod_{d in G} (d - 1) composite for every nonempty
   G in B (C scanner test_erdos51_recordscan.c; groups meeting {3, 5} are composite by
   Lemma 4.1 of the preprint, since every other element is 2 mod 15);
2. least preimage: an exhaustive dynamic program over the divisors of a (two independent
   implementations, `lp_dp` and `lp_memo`).

Rigour.  A positive least-preimage verdict is a proof once the elements of D are proved prime:
each method may wrongly *include* a composite candidate prime (a probable-prime test), which
can only lower the minimum, but never wrongly excludes a prime (Miller-Rabin and BPSW never
reject a prime).  `certify` proves the primes of D by deterministic Miller-Rabin (the first 13
primes as bases are correct below 3.3 * 10^24, Sorenson and Webster 2015) and gives every
1 + N_G a factor or the Fermat witness 2.  A negative verdict of the scanner (a candidate
declared prime) is not proved, so a scan is a search, not a census.

Modes
  scan BASE LO HI [JOBS]    scan [LO, HI] for extensions of BASE (comma separated, with 3, 5),
                            then test least preimages
  lp D                      least preimage of phi(prod D) by both methods
  certify D                 full certificate for a candidate record D
  windows BASE              how far one or two further primes may lie and still beat rho(D*)
  probe                     subset-product statistics for E_8, D*, D_10 and the Fermat set
"""
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction
from functools import lru_cache

from sympy import divisors, factorint, isprime

HERE = os.path.dirname(os.path.abspath(__file__))
SCANNER = os.path.join(HERE, 'test_erdos51_recordscan.c')

E8 = [3, 5, 17, 47, 347, 1187, 1367, 5387]
E8P = E8 + [12658967]
DSTAR = E8P + [687830867]
D10 = E8 + [378977, 57998597]
FERMAT = [3, 5, 17, 257, 65537]


def rho(D):
    return math.prod(Fraction(d, d - 1) for d in D)


RHO_DSTAR = rho(DSTAR)

# ---------------------------------------------------------------- primality


def miller_rabin(n, bases):
    """Strong probable-prime test to the given bases (never rejects a prime)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    if n < 43 * 43:
        return True
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in bases:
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


FIRST13 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def proved_prime(n):
    """Deterministic for n < 3.3 * 10^24 (first 13 primes as bases)."""
    if n >= 33 * 10 ** 23:
        raise ValueError('outside the deterministic range')
    return miller_rabin(n, FIRST13)


def probable_prime(n):
    """Miller-Rabin to 20 fixed bases; deterministic below 3.3 * 10^24."""
    return miller_rabin(n, FIRST13 + [43, 47, 53, 59, 61, 67, 71])


# ---------------------------------------------------------------- least preimage


def lp_dp(a):
    """Least n with phi(n) = a: bottom-up over the divisors of a, primes in decreasing order,
    sympy's BPSW for the candidate primes."""
    primes = [d + 1 for d in divisors(a) if isprime(d + 1)]
    best = {1: 1}
    for p in sorted(primes, reverse=True):
        opts = []
        ph, pk = p - 1, p
        while a % ph == 0:
            opts.append((ph, pk))
            ph *= p
            pk *= p
        new = dict(best)
        for d, n in best.items():
            for ph, pk in opts:
                e = d * ph
                if a % e:
                    break
                if e not in new or n * pk < new[e]:
                    new[e] = n * pk
        best = new
    return best.get(a)


def lp_memo(a):
    """Least n with phi(n) = a: top-down recursion on (remaining totient, next prime index),
    primes in increasing order, own Miller-Rabin for the candidate primes.  Independent of
    `lp_dp` in traversal, data structure and primality routine.  The factorization of `a` is
    checked (product and deterministic primality of each factor), so the divisors are exact."""
    fa = factorint(a)
    # certify the factorization, so that the divisor list is exactly right
    assert math.prod(q ** e for q, e in fa.items()) == a
    assert all(proved_prime(q) for q in fa)
    divs = [1]
    for p, e in fa.items():
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    cands = sorted(d + 1 for d in divs if probable_prime(d + 1))
    ncand = len(cands)
    INF = None

    @lru_cache(maxsize=None)
    def least(m, i):
        # least n with phi(n) = m, all prime factors from cands[i:]
        if m == 1:
            return 1
        out = INF
        for j in range(i, ncand):
            p = cands[j]
            if p - 1 > m:
                break
            if m % (p - 1):
                continue
            ph, pk = p - 1, p
            while m % ph == 0:
                sub = least(m // ph, j + 1)
                if sub is not None:
                    val = sub * pk
                    if out is None or val < out:
                        out = val
                ph *= p
                pk *= p
        return out

    sys.setrecursionlimit(10000)
    return least(a, 0)


def lp_check(D):
    """(n is least by lp_dp, n is least by lp_memo, least found)."""
    n = math.prod(D)
    a = math.prod(d - 1 for d in D)
    m1 = lp_dp(a)
    return m1 == n, m1


# ---------------------------------------------------------------- scanning


def scanner():
    exe = os.path.join(tempfile.gettempdir(), 'erdos51_recordscan')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(SCANNER):
        subprocess.run(['cc', '-O2', '-o', exe, SCANNER, '-I/opt/homebrew/include',
                        '-L/opt/homebrew/lib', '-lgmp', '-lm'], check=True)
    return exe


def scan(base, lo, hi, jobs=1):
    """Safe primes p = 47 (mod 60) in [lo, hi] extending base strongly merge-freely."""
    assert 3 in base and 5 in base
    rest = [d for d in base if d not in (3, 5)]
    assert all(d % 15 == 2 for d in rest)
    exe = scanner()
    width = (hi - lo + jobs) // jobs
    procs = []
    for j in range(jobs):
        a, b = lo + j * width, min(hi, lo + (j + 1) * width - 1)
        if a > b:
            continue
        procs.append(subprocess.Popen([exe, str(a), str(b), '60', '47', '1'] +
                                      [str(d) for d in rest], stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, text=True))
    found, tested = [], 0
    for pr in procs:
        out, err = pr.communicate()
        found += [int(ln.split()[1]) for ln in out.splitlines() if ln.startswith('ext')]
        tested += int(err.split()[1])
    return sorted(found), tested


def mode_scan(args):
    base = [int(x) for x in args[0].split(',')]
    lo, hi = int(float(args[1])), int(float(args[2]))
    jobs = int(args[3]) if len(args) > 3 else 1
    found, tested = scan(base, lo, hi, jobs)
    print(f'base {base}: {tested} safe primes p = 47 (mod 60) in [{lo}, {hi}], '
          f'{len(found)} strongly merge-free extensions')
    for p in found:
        D = sorted(base + [p])
        ok, m = lp_check(D)
        r = rho(D)
        print(f'  p = {p}: rho = {float(r):.10f}, beats rho(D*): {r > RHO_DSTAR}, '
              f'least preimage: {ok}' +
              ('' if ok else f' (least {dict(factorint(m))}, R = {float(Fraction(m, math.prod(d - 1 for d in D))):.6f})'),
              flush=True)


def mode_lp(args):
    D = [int(x) for x in args[0].split(',')]
    n, a = math.prod(D), math.prod(d - 1 for d in D)
    m1, m2 = lp_dp(a), lp_memo(a)
    print(f'D = {D}\n  a = phi(prod D) = {a}\n  prod D = {n}\n  lp_dp:   {m1}\n  lp_memo: {m2}\n'
          f'  methods agree: {m1 == m2}; prod D is the least preimage: {m1 == n and m2 == n}; '
          f'least R = {float(Fraction(m1, a)):.12f}')


# ---------------------------------------------------------------- certificates


def small_factor(x, bound=10 ** 6):
    for p in (2, 3, 5, 7):
        if x % p == 0:
            return p if p < x else None
    f = 11
    while f <= bound and f * f <= x:
        if x % f == 0:
            return f
        f += 2
    return None


def mode_certify(args):
    D = sorted(int(x) for x in args[0].split(','))
    k = len(D)
    print(f'D = {D} ({k} primes), rho = {float(rho(D)):.12f}, rho(D*) = {float(RHO_DSTAR):.12f}')
    # 1. primality
    for d in D:
        assert proved_prime(d), d
    print(f'  1. every element is prime (deterministic Miller-Rabin, first 13 primes as bases)')
    # 2. compositeness of 1 + N_G
    nf = nw = 0
    factors = set()
    for mask in range(1, 1 << k):
        if mask & (mask - 1) == 0:
            continue
        x = 1 + math.prod(D[i] - 1 for i in range(k) if mask >> i & 1)
        f = small_factor(x)
        if f is not None:
            nf += 1
            factors.add(f)
        elif pow(2, x - 1, x) != 1:
            nw += 1
        else:
            raise SystemExit(f'  no certificate for 1 + N_G = {x}')
    print(f'  2. all {nf + nw} numbers 1 + N_G (|G| >= 2) are composite: {nf} by a factor '
          f'below 10^6, {nw} by the Fermat witness 2; {len(factors)} distinct factors used')
    print(f'     factor list: {sorted(factors)}')
    # 3. least preimage
    n, a = math.prod(D), math.prod(d - 1 for d in D)
    m1, m2 = lp_dp(a), lp_memo(a)
    print(f'  3. least preimage of a = {a}: lp_dp {m1 == n}, lp_memo {m2 == n}')
    if m1 == n and m2 == n:
        print(f'  R(a) = {float(Fraction(n, a)):.12f} > rho(D*): {Fraction(n, a) > RHO_DSTAR}')


# ---------------------------------------------------------------- windows and probe


def mode_windows(args):
    base = [int(x) for x in args[0].split(',')]
    q = RHO_DSTAR / rho(base) - 1   # need prod (1 + 1/(t - 1)) > 1 + q
    print(f'base {base}: rho = {float(rho(base)):.12f}, deficit 1 + {float(q):.6e}')
    print(f'  one prime: t - 1 < {float(1 / q):.6e}')
    print(f'  two primes: smaller one t - 1 < {float(2 / q):.6e} '
          f'(then the larger lies below 1 / (q - 1/(t - 1)))')


def mode_probe(args):
    """Track 1: subset products of {d - 1} and the expected number of primes 1 + N_G under the
    random model (local sieve to L0 = 1000)."""
    L0 = 1000
    small = [p for p in range(3, L0) if isprime(p)]
    eg = math.exp(0.5772156649015329)
    for name, D in (('Fermat', FERMAT), ('E_8', E8), ('E_8^+', E8P), ('D*', DSTAR), ('D_10', D10)):
        k = len(D)
        prods = {}
        for mask in range(1, 1 << k):
            if mask & (mask - 1) == 0:
                continue
            N = math.prod(D[i] - 1 for i in range(k) if mask >> i & 1)
            prods[N] = prods.get(N, 0) + 1
        groups = sum(prods.values())
        expected = killed = primes = 0
        for N, c in prods.items():
            x = N + 1
            if any(x % l == 0 and x != l for l in small):
                killed += c
                continue
            expected += c * eg * math.log(L0) / math.log(x)
            primes += c * (1 if isprime(x) else 0)
        print(f'{name:7s} k={k:2d} groups={groups:5d} distinct products={len(prods):5d} '
              f'killed below {L0}: {killed:5d} ({killed / groups:.1%}) '
              f'expected primes {expected:7.2f} actual {primes}  P(0) ~ {math.exp(-expected):.2e}')


if __name__ == '__main__':
    modes = {'scan': mode_scan, 'lp': mode_lp, 'certify': mode_certify,
             'windows': mode_windows, 'probe': mode_probe}
    if len(sys.argv) < 2 or sys.argv[1] not in modes:
        print(__doc__)
        sys.exit(1)
    modes[sys.argv[1]](sys.argv[2:])
