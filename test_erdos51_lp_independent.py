"""Least preimage of Euler phi for a = prod(d - 1), written independently of search_world_record.py.

Usage: python3 test_erdos51_lp_independent.py [d1,d2,...] ...  (no argument: the sets below).

Method.
  1. Factor a exactly: factor each d - 1 (sympy.factorint), merge, certify each prime factor by
     deterministic Miller-Rabin (all factors are < 3.3e24), and check the product equals a.
  2. Enumerate every divisor e of a from the exponent vector (exact).
  3. Candidate primes: p = e + 1.  Primality is decided EXACTLY: deterministic MR for
     p < 3.317e24, and for larger p a Brillhart-Lehmer-Selfridge (generalised Lucas) proof using the
     known factorisation of p - 1 = e.  Composites are rejected by MR.  (sympy.isprime is run as a
     cross-check only.)
  4. Knapsack DP over the divisor lattice: best[m] = least n with phi(n) = m using only the primes
     processed so far, each prime with one exponent k >= 1 (contribution p^(k-1)(p-1)).
     best_i[m] = min(best_{i-1}[m], min_k best_{i-1}[m / c_k] * p^k).  This is exhaustive: every n
     with phi(n) | a factors into prime powers p^k with p - 1 | a and p^(k-1) | a.
  5. Cross-check by an independent top-down recursion (memoised on (m, index), primes descending).
"""
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from itertools import product as iproduct

from sympy import factorint, isprime as sympy_isprime

getcontext().prec = 40

MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
MR_LIMIT = 3317044064679887385961981  # bases above are deterministic below this


def mr(n, bases):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_prime_exact(n, nminus1_fact=None):
    """Exact primality. Below MR_LIMIT deterministic MR; above it BLS with the given factorisation
    of n - 1 (dict prime -> exponent).  Returns (bool, method)."""
    if n < MR_LIMIT:
        return mr(n, MR_BASES), 'MR-det'
    if not mr(n, MR_BASES):
        return False, 'MR-composite'
    assert nminus1_fact is not None
    # check factorisation of n - 1
    prod = 1
    for q, e in nminus1_fact.items():
        prod *= q ** e
    assert prod == n - 1, 'bad factorisation of n-1'
    # BLS / Lucas: for every prime q | n-1 find g with g^(n-1) = 1 and g^((n-1)/q) != 1 (mod n)
    for q in nminus1_fact:
        ok = False
        for g in range(2, 2000):
            if pow(g, n - 1, n) != 1:
                return False, 'Fermat-composite'
            if pow(g, (n - 1) // q, n) != 1:
                ok = True
                break
        if not ok:
            raise RuntimeError(f'no BLS witness found for q={q} (n={n})')
    return True, 'BLS'


def factor_a(D):
    fac = {}
    for d in D:
        for q, e in factorint(d - 1).items():
            fac[q] = fac.get(q, 0) + e
    a = 1
    for d in D:
        a *= d - 1
    chk = 1
    for q, e in fac.items():
        ok, how = is_prime_exact(q)
        assert ok, f'factor {q} of a is not prime'
        chk *= q ** e
    assert chk == a, 'factorisation of a does not multiply back'
    return a, dict(sorted(fac.items()))


def divisors_with_vec(fac):
    primes = list(fac)
    out = []
    for exps in iproduct(*[range(fac[q] + 1) for q in primes]):
        e = 1
        for q, x in zip(primes, exps):
            e *= q ** x
        out.append((e, {q: x for q, x in zip(primes, exps) if x}))
    return out


def least_preimage(D):
    for d in D:
        ok, _ = is_prime_exact(d)
        assert ok, f'{d} is not prime'
    a, fac = factor_a(D)
    return least_preimage_core(a, fac, D)


def least_preimage_core(a, fac, D=None):
    t0 = time.perf_counter()
    divs = divisors_with_vec(fac)
    divset = {e for e, _ in divs}
    # candidate primes
    cands = []
    nbls = 0
    for e, ev in divs:
        p = e + 1
        ok, how = is_prime_exact(p, ev if p >= MR_LIMIT else None)
        if how == 'BLS':
            nbls += 1
        sp = sympy_isprime(p)
        if ok != sp:
            raise RuntimeError(f'primality disagreement at {p}: exact={ok} sympy={sp}')
        if ok:
            cands.append(p)
    cands.sort()
    t1 = time.perf_counter()

    # bottom-up DP keyed by divisor value; also track the factorisation of the best n
    best = {1: (1, ())}
    for p in cands:
        # contributions c_k = p^(k-1)(p-1) dividing a
        contribs = []
        k = 1
        c = p - 1
        pk = p
        while a % c == 0:
            contribs.append((c, pk, k))
            k += 1
            c *= p
            pk *= p
        if not contribs:
            continue
        snapshot = list(best.items())
        for m, (n, f) in snapshot:
            q = a // m
            for c, pk, k in contribs:
                if q % c:
                    break  # c increases by factor p; once it fails, larger k fail too
                mm = m * c
                nn = n * pk
                cur = best.get(mm)
                if cur is None or nn < cur[0]:
                    best[mm] = (nn, f + ((p, k),))
    t2 = time.perf_counter()
    n_dp, fact_dp = best.get(a, (None, ()))

    # independent top-down recursion, primes descending
    desc = sorted(cands, reverse=True)
    sys.setrecursionlimit(100000)

    @lru_cache(maxsize=None)
    def f(m, i):
        # least n with phi(n) = m using primes desc[i:], or None
        if m == 1:
            return 1
        if i == len(desc):
            return None
        res = f(m, i + 1)
        p = desc[i]
        c = p - 1
        pk = p
        while m % c == 0:
            sub = f(m // c, i + 1)
            if sub is not None:
                cand = sub * pk
                if res is None or cand < res:
                    res = cand
            c *= p
            pk *= p
        return res

    # restrict recursion: m always a divisor of a, so memo size <= |divs| * |cands|
    n_td = f(a, 0)
    t3 = time.perf_counter()

    if n_dp is None:
        assert n_td is None
        return None, None, ()
    # verify phi(n_dp) = a from its tracked factorisation, with certified primes
    phi = 1
    prod_chk = 1
    for p, k in fact_dp:
        ok, _ = is_prime_exact(p, factorint(p - 1) if p >= MR_LIMIT else None)
        assert ok
        phi *= p ** (k - 1) * (p - 1)
        prod_chk *= p ** k
    assert prod_chk == n_dp and phi == a, 'phi check failed'

    if D is None:
        return n_dp, n_td, fact_dp
    nD = 1
    for d in D:
        nD *= d
    res = dict(a=a, fac=fac, ndiv=len(divs), ncand=len(cands), nbls=nbls, n=n_dp, n_td=n_td,
               fact=fact_dp, nD=nD, equal=(n_dp == nD), agree=(n_dp == n_td),
               ratio=Decimal(n_dp) / Decimal(a), ratioD=Decimal(nD) / Decimal(a),
               t_cand=t1 - t0, t_dp=t2 - t1, t_td=t3 - t2, t_total=t3 - t0)
    return res


SETS = {
    'D11 (record)': [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867, 1470399611987],
    'D* (Leshner)': [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867],
    'E8+ and 941758127 (not LP)': [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 941758127],
    'D* and 102788840387 (not LP)': [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867,
                                     102788840387],
}

if __name__ == '__main__':
    todo = [(arg, [int(x) for x in arg.split(',')]) for arg in sys.argv[1:]] or list(SETS.items())
    for name, D in todo:
        r = least_preimage(D)
        print(f'=== {name}: D = {D}')
        print(f'  a = {r["a"]}')
        print(f'  a = ' + ' * '.join(f'{q}^{e}' if e > 1 else f'{q}' for q, e in r['fac'].items()))
        print(f'  divisors of a: {r["ndiv"]}, candidate primes p (p-1 | a): {r["ncand"]} '
              f'(of which {r["nbls"]} proved by BLS)')
        print(f'  least preimage (DP)       n_a = {r["n"]}')
        print(f'  least preimage (top-down)     = {r["n_td"]}  agree={r["agree"]}')
        print('  factorisation of n_a: '
              + ' * '.join(f'{p}^{k}' if k > 1 else f'{p}' for p, k in r['fact']))
        print(f'  prod(D)                       = {r["nD"]}')
        print(f'  n_a == prod(D): {r["equal"]}')
        print(f'  n_a / a     = {r["ratio"]:.20f}')
        print(f'  prod(D) / a = {r["ratioD"]:.20f}')
        print(f'  time: candidates {r["t_cand"]:.2f}s, DP {r["t_dp"]:.2f}s, '
              f'top-down {r["t_td"]:.2f}s, '
              f'total {r["t_total"]:.2f}s', flush=True)
