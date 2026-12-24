"""
Erdős Problem 51: larger families of moves (Track 1 of the seventh sprint).  Needs sympy, numpy.

  python3 test_erdos51_moves.py classify [X]   odd n <= X with rho(n) > 2: merge-free numbers
                                               against least odd preimages, and the moves that
                                               reduce the merge-free numbers that are not least
  python3 test_erdos51_moves.py small [X]      the same classification for every odd n <= X
  python3 test_erdos51_moves.py barrier        the preimage barrier for n = M^K, checked on small cases

An odd n is a *least odd preimage* if no odd m < n has phi(m) = phi(n).  Every phi-preserving move
that makes an odd number smaller is then excluded, so these are the irreducible numbers of the
largest possible family of moves.  Every least odd preimage is merge-free (a merge gives a smaller
odd preimage).  A pair n > m with phi(n) = phi(m) splits as n = u g, m = u' h, where u and u' are
the parts of n and m on their common primes.  Then g, h are the deleted and the new parts, and
t = u / u' is what the kept primes give up (t > 1: absorption; t < 1: emission, as with the
carriers of erdos51_consolidated.tex).  As phi(m) = phi(n) and u, u' have the same primes,
phi(h) = t phi(g) and m < n exactly when rho(h) < rho(g).

Rigour: phi, the least odd preimages and the primality of every candidate below X come from exact
sieves.  The merge-free test is the single-block criterion of erdos51_bridge.tex, Theorem 2(b),
reused from test_erdos51_merge.py.
"""
import math
import sys
from collections import Counter
from fractions import Fraction

import numpy as np
from sympy import factorint, isprime, divisors

from test_erdos51_merge import find_merge

RSTAR = math.prod(Fraction(d, d - 1) for d in
                  [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867])


def rho_exact(fac):
    return math.prod(Fraction(p, p - 1) for p in fac)


def odd_sieves(X):
    """phi(2i+1), least prime factor (0 for primes) and primality for the odd numbers <= X."""
    H = (X + 1) // 2
    isp = np.ones(H, dtype=bool)
    isp[0] = False
    spf = np.zeros(H, dtype=np.uint16 if X < 1 << 32 else np.uint32)
    for p in range(3, math.isqrt(X) + 1, 2):
        if isp[(p - 1) // 2]:
            isp[(p * p - 1) // 2::p] = False
            v = spf[(p * p - 1) // 2::p]
            v[v == 0] = p
    phi = (2 * np.arange(H, dtype=np.int64) + 1)
    for i in np.flatnonzero(isp).tolist():
        p = 2 * i + 1
        sl = phi[i::p]
        sl -= sl // p
    return phi, spf, isp


def factor_odd(n, spf):
    fac = {}
    while n > 1:
        p = int(spf[(n - 1) // 2]) or n
        fac[p] = fac.get(p, 0) + 1
        n //= p
    return fac


def move_type(fn, fm):
    """Describe the move n -> m: the deleted part g, the new part h and t = u / u'."""
    common = set(fn) & set(fm)
    u = math.prod(p ** fn[p] for p in common)
    u2 = math.prod(p ** fm[p] for p in common)
    g = {p: e for p, e in fn.items() if p not in common}
    h = {p: e for p, e in fm.items() if p not in common}
    t = Fraction(u, u2)
    if t == 1:
        kind_t = "pure"
    elif t.denominator == 1:
        kind_t = "absorption"
    elif t.numerator == 1:
        kind_t = "emission"
    else:
        kind_t = "mixed"
    if len(h) == 1 and max(h.values()) == 1:
        kind_h = "one new prime"
    elif all(e == 1 for e in h.values()):
        kind_h = f"{len(h)} new primes"
    elif len(h) == 1:
        kind_h = "one new prime power"
    else:
        kind_h = "new part not squarefree, not a prime power"
    return kind_h, kind_t, g, h, t


def classify(X, rho_min=2.0):
    print(f"1. odd n <= {X} with rho(n) > {rho_min}: merge-free against least odd preimage")
    phi, spf, isp = odd_sieves(X)
    H = len(phi)
    vals, first = np.unique(phi, return_index=True)
    lop = np.zeros(H, dtype=bool)
    lop[first] = True
    n_arr = 2 * np.arange(H, dtype=np.int64) + 1
    rho = n_arr / phi
    cand = np.flatnonzero(rho > rho_min - 1e-9)
    print(f"  {len(cand)} odd n <= {X} have rho(n) > {rho_min}; "
          f"{int(lop[cand].sum())} of them are least odd preimages")
    odd_isp = lambda q: bool(isp[(q - 1) // 2])
    mf, mf_not_lop = [], []
    types = Counter()
    examples = {}
    for i in cand.tolist():
        n = 2 * i + 1
        fac = factor_odd(n, spf)
        is_mf = find_merge(fac, n, odd_isp, True) is None
        if lop[i]:
            assert is_mf, n                        # a least odd preimage is merge-free
        if not is_mf:
            continue
        mf.append(n)
        if not lop[i]:
            j = int(first[np.searchsorted(vals, phi[i])])
            m = 2 * j + 1
            fm = factor_odd(m, spf)
            kh, kt, g, h, t = move_type(fac, fm)
            assert rho_exact(h) < rho_exact(g)    # m < n exactly when rho(h) < rho(g)
            mf_not_lop.append((n, m))
            types[(kh, kt)] += 1
            examples.setdefault((kh, kt), (n, fac, m, fm, g, h, t))
    lops = [n for n in mf if lop[(n - 1) // 2]]
    r_mf = sorted(((rho_exact(factor_odd(n, spf)), n) for n in mf), reverse=True)
    r_lop = sorted(((rho_exact(factor_odd(n, spf)), n) for n in lops), reverse=True)
    print(f"  merge-free: {len(mf)}; least odd preimages: {len(lops)}; "
          f"merge-free but not least: {len(mf_not_lop)}")
    for name, r in (("merge-free", r_mf), ("least odd preimage", r_lop)):
        above = sum(1 for x, _ in r if x > RSTAR)
        print(f"  largest ratios ({name}; {above} above rho(D*)):")
        for x, n in r[:3]:
            print(f"    n = {n} = {factor_odd(n, spf)}: rho = {float(x):.7f}")
    if mf_not_lop:
        print("  moves to the least odd preimage m of phi(n), for merge-free n that are not least:")
        for (kh, kt), c in types.most_common():
            n, fn, m, fm, g, h, t = examples[(kh, kt)]
            print(f"    {c:5d}  {kh}, {kt}; e.g. n = {fn} -> m = {fm}, g = {g}, h = {h}, t = {t}")
    return mf, lops, mf_not_lop


def small(X):
    print(f"2. every odd n <= {X}")
    phi, spf, isp = odd_sieves(X)
    H = len(phi)
    vals, first = np.unique(phi, return_index=True)
    lop = np.zeros(H, dtype=bool)
    lop[first] = True
    odd_isp = lambda q: bool(isp[(q - 1) // 2])
    n_mf = 0
    types = Counter()
    examples = {}
    for i in range(1, H):
        n = 2 * i + 1
        fac = factor_odd(n, spf)
        is_mf = find_merge(fac, n, odd_isp, True) is None
        if lop[i]:
            assert is_mf, n
        if is_mf:
            n_mf += 1
            if not lop[i]:
                j = int(first[np.searchsorted(vals, phi[i])])
                m = 2 * j + 1
                kh, kt, g, h, t = move_type(fac, factor_odd(m, spf))
                types[(kh, kt)] += 1
                examples.setdefault((kh, kt), (n, m, g, h, t))
    print(f"  {H - 1} odd n in [3, {X}]: {n_mf} merge-free, {int(lop[1:].sum())} least odd preimages")
    for (kh, kt), c in types.most_common():
        print(f"    {c:6d}  {kh}, {kt}; first n = {examples[(kh, kt)]}")


# ---------------------------------------------------------------------------------------------
# 3. The preimage barrier.  If only finitely many primes q have q - 1 y-smooth (y = max P), then
# every preimage of phi(M^K), M = prod P, is divisible by M once K - 1 exceeds
# c_p = sum_{q in S_y} v_p(q - 1) for every p in P.  We check the mechanism with the finite set
# S_y(B) of such primes q <= B: every preimage m of phi(M^K) supported on S_y(B) is divisible by M
# for K - 1 > c_p(B), and we exhibit preimages missing a prime of P when larger q are allowed.
def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def barrier():
    print("3. the preimage barrier for n = M^K")
    P = [3, 5, 7]
    y = max(P)
    for B in (10 ** 3, 10 ** 4, 10 ** 5):
        S = [q for q in range(3, B + 1, 2) if isprime(q) and max(factorint(q - 1)) <= y]
        c = {p: sum(vp(q - 1, p) for q in S) for p in P}
        print(f"  P = {P}: {len(S)} primes q <= {B} with q - 1 {y}-smooth; "
              f"c_p = {c}; so for K > {max(c.values()) + 1} every preimage of phi(M^K) supported "
              f"on these primes is divisible by {math.prod(P)}")
    # with exponent K, a preimage that drops the prime 3 needs v_3(prod (q - 1)) >= K - 1
    for K in (5, 10, 20):
        S = [q for q in range(3, 10 ** 6, 2) if isprime(q) and max(factorint(q - 1)) <= y]
        best = max(vp(q - 1, 3) for q in S)
        print(f"  K = {K}: dropping 3 needs new primes q with v_3 of prod(q - 1) >= {K - 1}; "
              f"the largest v_3(q - 1) among the {len(S)} such q < 10^6 is {best}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "classify"
    if cmd == "classify":
        classify(int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 8)
    elif cmd == "small":
        small(int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 5)
    elif cmd == "barrier":
        barrier()
