"""
Erdős Problem 51: can covering congruences certify the criterion for "21 divides every preimage of
4 * 3^Y * 7^Z"?  (Proposition 2 of erdos51_squarefree.tex.)   Run: python3 test_erdos51_cover.py   (about a minute)

Let f(v, w) = 2 * 3^v * 7^w + 1.  The criterion asks that f be composite on row Z, on column Y - 1, and at
one point of each pair x, (Y, Z) - x.

Part A.  For a period N, let Lambda_N be the set of all primes l with ord_l(3) | N and ord_l(7) | N, and U_N
         the set of classes x mod N such that no l in Lambda_N divides f(x).  The script lists Lambda_N from the
         complete factorisation of gcd(3^N - 1, 7^N - 1) and computes, exactly,
             min over tau of |U_N  ∩  (tau - U_N)|,   and the number of rows and columns that miss U_N.
         A positive minimum means: no covering of period N certifies the no-complementary-pair condition.
Part B.  A complete depth-first search for a "Sierpinski column": v such that every f(v, w), w >= 0, has a
         prime factor l < bound with ord_l(7) | T.  The class of w covered by l is fixed by v mod ord_l(3).
         The same with 3 and 7 exchanged ("Sierpinski row").
"""
import sys
from math import gcd

import numpy as np
from sympy import factorint, isprime, n_order, primerange

sys.setrecursionlimit(10000)


def torus(N):
    g = gcd(3**N - 1, 7**N - 1)
    fac = factorint(g, limit=10**7)
    assert all(isprime(p) for p in fac), "gcd not completely factored"
    primes = sorted(p for p in fac if p not in (2, 3, 7))
    covered = np.zeros((N, N), dtype=bool)
    for l in primes:
        o3, o7 = n_order(3, l), n_order(7, l)
        dlog = {pow(7, w, l): w for w in range(o7)}
        x = 2 % l
        for v in range(o3):
            w = dlog.get((-pow(x, -1, l)) % l)          # 2 * 3^v * 7^w = -1 (mod l)
            if w is not None:
                covered[v::o3, w::o7] = True
            x = x * 3 % l
    U = ~covered
    ft = np.fft.rfft2(U.astype(float))
    auto = np.rint(np.fft.irfft2(ft * ft, s=U.shape)).astype(np.int64)   # auto[tau] = |U ∩ (tau - U)|
    rows = int((U.sum(axis=0) == 0).sum())
    cols = int((U.sum(axis=1) == 0).sum())
    return g, primes, float(U.mean()), int(auto.min()), rows, cols


def sierpinski(base, other, T, bound, limit=3 * 10**7, start=5):
    """Complete search for v with: every 2 * other^v * base^w + 1 (w >= 0) divisible by a prime l < bound, ord_l(base) | T."""
    data = []
    for l in primerange(start, bound):
        if base % l == 0 or other % l == 0:
            continue
        o = n_order(base, l)
        if T % o:
            continue
        per = n_order(other, l)
        dlog = {pow(base, w, l): w for w in range(o)}
        cls = [sum(1 << w for w in range(w0, T, o)) for w0 in range(o)]
        act, x = {}, 2 % l
        for v in range(per):
            w = dlog.get((-pow(x, -1, l)) % l)
            if w is not None:
                act[v] = cls[w]
            x = x * other % l
        data.append((o, l, per, act))
    data.sort()
    suffix = [0] * (len(data) + 1)
    for i in range(len(data) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + T // data[i][0]
    full, nodes = (1 << T) - 1, 0

    def crt(r, M, r2, M2):
        g = gcd(M, M2)
        t = ((r2 - r) // g * pow(M // g, -1, M2 // g)) % (M2 // g)
        return (r + M * t) % (M // g * M2), M // g * M2

    def rec(i, r, M, mask):
        nonlocal nodes
        nodes += 1
        if nodes > limit:
            raise RuntimeError("node limit")
        if mask == full:
            return r, M
        if i == len(data) or T - mask.bit_count() > suffix[i]:
            return None
        o, l, per, act = data[i]
        g = gcd(M, per)
        for v, m in act.items():
            if (v - r) % g or (m | mask) == mask:
                continue
            found = rec(i + 1, *crt(r, M, v, per), mask | m)
            if found:
                return found
        return rec(i + 1, r, M, mask)

    try:
        return len(data), rec(0, 0, 1, 0), nodes
    except RuntimeError:
        return len(data), "node limit", nodes


if __name__ == "__main__":
    print("A. pair coverings on the torus (Z/N)^2")
    for N in (720, 1440, 2520, 5040, 10080):
        g, primes, u, mn, rows, cols = torus(N)
        assert mn > 0 and rows == 0 and cols == 0
        print(f"  N = {N}: gcd(3^N-1, 7^N-1) has {len(str(g))} digits and {len(primes)} primes outside 2, 3, 7; "
              f"density of U = {u:.4f}; min |U ∩ (tau - U)| = {mn} = {mn / N**2:.4f} N^2; "
              f"rows missing U: {rows}, columns: {cols}")
    print("B. Sierpinski columns (base 7, multiplier 2 * 3^v) and rows (base 3, multiplier 2 * 7^w)")
    # positive control: Selfridge's covering {3, 5, 7, 13, 19, 37, 73} of 78557 * 2^w + 1, period 36
    M = 3 * 5 * 7 * 13 * 19 * 37 * 73
    other = 78557 * pow(2, -1, M) % M                      # then 2 * other^1 = 78557 modulo every covering prime
    k, res, nodes = sierpinski(2, other, 36, 100, start=3)
    assert res is not None
    v = res[0]
    assert all(any((2 * pow(other, v, l) * pow(2, w, l) + 1) % l == 0 for l in (3, 5, 7, 13, 19, 37, 73)) for w in range(72))
    print(f"  control: the search recovers Selfridge's covering of 78557 * 2^w + 1 (v = {v} mod {res[1]})")
    for T, bound in ((720, 5000), (1440, 5000), (5040, 100000), (25200, 100000)):
        for base, other in ((7, 3), (3, 7)):
            k, res, nodes = sierpinski(base, other, T, bound)
            assert res is None
            print(f"  base {base}, period {T}, {k} primes below {bound}: no covering ({nodes} nodes, complete)")
    print("all checks passed")
