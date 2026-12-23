"""
Erdos Problem 51: checks for Theorem 6(a) of erdos51_consolidated.tex.

1. Exact values of R at the two record totients, as fractions, by enumeration of the whole fibre.
2. Test of test_erdos51_lowv2 against a direct enumeration.  For B' = 2*10^6 the least preimage of every totient a <= B' is
found by a totient sieve up to 1.3*10^7 (a preimage of a <= 2*10^6 is below 6.5 * a).  The set
{a <= B' : v_2(a) <= X, R(a) > T'} must equal the list of exceptions printed by  ./test_erdos51_lowv2 X B' T'.

Usage: python3 test_erdos51_lowv2_control.py [path to the binary]   (default ./test_erdos51_lowv2)
"""
import subprocess, sys
from fractions import Fraction
import numpy as np
from sympy import factorint, isprime

BIN = sys.argv[1] if len(sys.argv) > 1 else "./test_erdos51_lowv2"


def least_preimage(a):
    """Least n with phi(n) = a, by enumeration of the whole fibre (exact integers)."""
    f = factorint(a)
    ds = [1]
    for p, e in f.items():
        ds = [d * p**i for d in ds for i in range(e + 1)]
    cand = sorted([d + 1 for d in ds if isprime(d + 1)], reverse=True)
    best = [None]

    def rec(m, idx, n):
        if m == 1:
            if best[0] is None or n < best[0]:
                best[0] = n
            return
        for j in range(idx, len(cand)):
            p = cand[j]
            if m % (p - 1):
                continue
            mm, nn = m // (p - 1), n * p
            while True:
                rec(mm, j + 1, nn)
                if mm % p == 0:
                    mm //= p
                    nn *= p
                else:
                    break

    rec(a, 0, 1)
    return best[0]


for a, n_expected, r_expected in [(387383296, 791597265, Fraction(3080145, 1507328)),
                                  (575651577856, 1177105133055, Fraction(4580175615, 2239889408))]:
    n = least_preimage(a)
    assert n == n_expected and Fraction(n, a) == r_expected
    print(a, "=", dict(factorint(a)), " least preimage", n, "=", dict(factorint(n)), " R =", Fraction(n, a))

BP = 2_000_000
NMAX = 13_000_000
phi = np.arange(NMAX + 1, dtype=np.int64)
for p in range(2, NMAX + 1):
    if phi[p] == p:
        phi[p::p] -= phi[p::p] // p
least = np.zeros(BP + 1, dtype=np.int64)
ns = np.arange(NMAX, 0, -1, dtype=np.int64)
ok = phi[ns] <= BP
least[phi[ns][ok]] = ns[ok]            # descending n: the last write is the least preimage
a = np.nonzero(least)[0]
R = least[a] / a
v2 = np.zeros(len(a), dtype=np.int64)
t = a.copy()
while True:
    even = (t % 2 == 0) & (t > 0)
    if not even.any(): break
    v2[even] += 1; t[even] //= 2
print(len(a), "totients <=", BP, "; max R =", R.max())
allok = True
for X, T in [(3, 1.4000001), (4, 1.6000001), (6, 1.8500001), (6, 1.9500001), (8, 1.9000001), (8, 2.0000001), (25, 1.9700001), (25, 2.0050001)]:
    want = sorted(int(x) for x in a[(v2 <= X) & (R > T - 1e-9)])
    out = subprocess.run([BIN, str(X), str(BP), repr(T)], capture_output=True, text=True).stdout
    got = sorted(set(int(l.split()[3]) for l in out.splitlines() if l.startswith("EXCEPTION")))
    unres = [l for l in out.splitlines() if l.startswith("UNRESOLVED")]
    same = (want == got) and not unres
    allok &= same
    print(f"X = {X}, T' = {T}: direct enumeration {len(want)} totients, lowv2 {len(got)} distinct exceptions, equal: {same}; {out.splitlines()[-1].split(': ',1)[1]}")
print("ALL EQUAL" if allok else "MISMATCH")
