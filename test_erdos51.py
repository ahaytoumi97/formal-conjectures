"""
Erdős Problem 51: exact checks for least totient preimages.  Run: python3 test_erdos51.py  (needs sympy)

Notation.  F(a) = {n : phi(n) = a} (the fibre), L(a) = min F(a), R(a) = L(a)/a.
phi(n) = a iff the prime set P of n satisfies  prod_{p in P}(p-1) | a  and the cofactor is supported
on P; then n/a = prod_{p in P} p/(p-1).  So R(a) = min over admissible P of prod p/(p-1).

Every fibre below is computed completely.  A strong-pseudoprime test never rejects a prime, so the
computed fibre contains the true one; each claimed least preimage has only small prime factors, so
its totient is checked exactly.  Hence the minima and the "all preimages divisible by k" claims are
rigorous.  The primes counted in the certificate of check 4 are proved prime by Lucas's test.

Checks:
  1. powers of 2 (Fermat primes): R(2^k) for k <= 40
  2. totients all of whose preimages are divisible by one prime (Ford 1998, and p^(6t+1)(p-1))
  3. the record chain up to R = 2.0449755486 (fibres = M * F(128))
  4. a totient all of whose preimages are divisible by 21:  a = 4 * 21^15
  5. other pairs of forced primes, and the triple {2, 257, 65537}; inside {2,3,5,7} only {3,7} is known
  6. the seeds phi(210^K) collapse: phi(210^K) + 1 is prime for K = 3, 4, 5
  7. cross primes: {23, 41} fails because 2^6*23*41 + 1 is prime
  8. S = {2, 257}: R(phi(514^K)) = 2 * 257/256 exactly for K = 15, 16 and for no other K <= 20
  9. a rigid prime extends a forced set; least preimages that are even; five compatible chain primes
"""
import sys
from fractions import Fraction
from functools import reduce
from math import gcd, prod

from sympy import divisors, factorint, isprime, totient

sys.setrecursionlimit(10000)


def preimages(m):
    """All n with phi(n) = m (classical recursion over the primes d + 1, d | m)."""
    cand = sorted((d + 1 for d in divisors(m) if isprime(d + 1)), reverse=True)
    out = []

    def rec(m, i, n):
        if m == 1:
            out.append(n)
        for j in range(i, len(cand)):
            p = cand[j]
            if m % (p - 1):
                continue
            mm, pk = m // (p - 1), p
            while True:
                rec(mm, j + 1, n * pk)
                if mm % p:
                    break
                mm //= p
                pk *= p

    rec(m, 0, 1)
    return sorted(out)


def fibre_gcd(a):
    pre = preimages(a)
    return pre, reduce(gcd, pre)


def lucas_prime(q, rs):
    """Primality proof for q from the set rs of all primes dividing q - 1 (Lucas's test, Selfridge's form)."""
    for r in rs:
        for g in range(2, min(q, 400)):
            if pow(g, q - 1, q) != 1:
                return False
            if pow(g, (q - 1) // r, q) != 1:
                break
        else:
            return False
    return True


def show(label, a, pre):
    n = pre[0]
    print(f"  {label}: a = {a}, |F(a)| = {len(pre)}, L(a) = {dict(factorint(n))}, R = {float(Fraction(n, a)):.10f}")


# 1. Powers of 2.  F(2^k) = {2^j * (product of distinct Fermat primes)}.
print("1. powers of 2")
FERMAT = [3, 5, 17, 257, 65537]
for k in range(1, 41):
    pre = preimages(2**k)
    bits = [i for i in range(6) if k >> i & 1]
    if k <= 31:
        expect = Fraction(prod(FERMAT[i] for i in bits), 2**k)
    else:
        expect = Fraction(2)
    assert Fraction(pre[0], 2**k) == expect, k
print("  R(2^k) = prod_{i in bits(k)} F_i/(F_i - 1) < 2 for k <= 31, and R(2^k) = 2 for 32 <= k <= 40")
assert Fraction(preimages(2**31)[0], 2**31) == Fraction(2**32 - 1, 2**31)

# 2. One forced prime.
print("2. one forced prime")
for k, a in [(3, 54), (5, 12500), (7, 294), (11, 110)]:
    pre, g = fibre_gcd(a)
    assert g % k == 0 and len(pre) == 2
    show(f"all preimages divisible by {k}", a, pre)
for p in (3, 7, 11):
    for t in (1, 2):
        a = p ** (6 * t + 1) * (p - 1)
        assert (a + 1) % (p * p - p + 1) == 0
        assert preimages(a) == [p ** (6 * t + 2), 2 * p ** (6 * t + 2)]
print("  F(p^(6t+1)(p-1)) = {p^(6t+2), 2p^(6t+2)} for p = 3, 7, 11 and t = 1, 2 (p^2-p+1 divides a+1)")
pre, g = fibre_gcd(2**16 * 257)
assert g == 4 * 257**2 and len(pre) == 8 and pre[0] == 2**9 * 257**2
show("all preimages divisible by 4 * 257^2", 2**16 * 257, pre)

# 3. Records.
print("3. records")
B = preimages(128)
assert B == [255, 256, 272, 320, 340, 384, 408, 480, 510]
for a, n in [(2**8 * 23, 3 * 5 * 17 * 47), (2**9 * 23 * 173, 3 * 5 * 17 * 47 * 347),
             (2**16 * 23 * 257, 3 * 5 * 17 * 47 * 257**2),
             (2**17 * 23 * 257 * 743, 3 * 5 * 17 * 47 * 257**2 * 1487),
             (2**20 * 23 * 257 * 743 * 2837, 3 * 5 * 17 * 47 * 257**2 * 1487 * 22697)]:
    pre = preimages(a)
    assert pre[0] == n and totient(n) == a
    show("record-type value", a, pre)
a0 = 2**12 * 23 * 173 * 593 * 683 * 2693
M0 = 47 * 347 * 1187 * 1367 * 5387
p1, p2 = 12658967, 687830867
for a, M in [(a0, M0), (a0 * (p1 - 1), M0 * p1), (a0 * (p1 - 1) * (p2 - 1), M0 * p1 * p2)]:
    pre = preimages(a)
    assert pre == [M * b for b in B]
    show("chain: F(a) = M * F(128)", a, pre)
assert Fraction(255 * M0 * p1 * p2, a0 * (p1 - 1) * (p2 - 1)) == Fraction(
    316529106053289771704124156440865, 154783809649342591634564440506368)

# 4. Two forced odd primes: every preimage of 4 * 21^15 is divisible by 21.
print("4. a = 4 * 21^15")
Y = Z = 15
a = 4 * 3**Y * 7**Z
pre = preimages(a)
assert pre == [3**Y * 7 ** (Z + 1), 2 * 3**Y * 7 ** (Z + 1)]
show("all preimages divisible by 21", a, pre)
# The certificate behind it.  v_2(a) = 2, so a preimage has at most two odd prime factors.
P1 = {(v, w) for v in range(Y + 1) for w in range(Z + 1) if isprime(2 * 3**v * 7**w + 1)}
assert len(P1) == 33
assert all(lucas_prime(2 * 3**v * 7**w + 1, [2] + [3] * (v > 0) + [7] * (w > 0)) for v, w in P1)
assert (4 * 21**15 + 1) % 5 == 0                              # n = q, q = a + 1
assert not any(w == Z for v, w in P1)                          # n = 3^i q and n = 4q
assert not any(v == Y - 1 for v, w in P1)                      # n = 7^j q
assert not any((Y - v, Z - w) in P1 for v, w in P1)            # n = q q'
print("  certificate: 33 primes 2*3^v*7^w+1 with v, w <= 15; none has w = 15, none has v = 14,")
print("  no two sit at complementary positions (v, w), (15-v, 15-w); and 5 divides a + 1")

# 5. Other forced pairs.
print("5. other forced pairs")
for k, a in [(57, 2**2 * 3**4 * 19**2), (187, 2**5 * 5 * 17**2), (55, 2**3 * 5**2 * 11**8),
             (133, 2**2 * 3**3 * 7**2 * 19**5), (129, 2**2 * 3**4 * 7 * 43**5), (301, 2**2 * 3**2 * 7**4 * 43),
             (817, 2**2 * 3**3 * 7 * 19 * 43**4), (381, 2**2 * 3**9 * 7 * 127**2), (4369, 2**12 * 17**2 * 257**5)]:
    pre, g = fibre_gcd(a)
    assert g % k == 0
    show(f"all preimages divisible by {k}", a, pre)
pre, g = fibre_gcd(2**32 * 257 * 65537)
assert g == 4 * 257**2 * 65537**2 and pre[0] == 2**9 * 257**2 * 65537**2
show("all preimages divisible by 2 * 257 * 65537", 2**32 * 257 * 65537, pre)

# 6. The seeds phi(210^K).
print("6. seeds phi(210^K), where 210^K itself has ratio 4.375")
for K in range(1, 6):
    a = 2 ** (K + 3) * 3**K * 5 ** (K - 1) * 7 ** (K - 1)
    assert totient(210**K) == a
    pre = preimages(a)
    show(f"K = {K}", a, pre)
    assert (pre[0] == a + 1) == (K >= 3)

# 7. Cross primes.
print("7. cross primes")
assert preimages(2**8 * 41)[0] == 3 * 5 * 17 * 83
assert isprime(2**6 * 23 * 41 + 1) and preimages(2**9 * 23 * 41)[0] == 3 * 5 * (2**6 * 23 * 41 + 1)
assert totient(5 * 13 * 17 * 19 * 257 * 65537) == 54 * 2**32
print("  23 and 41 each work alone, but L(2^9*23*41) = 3*5*60353 with 60353 = 2^6*23*41 + 1")
print("  54 forces 3 and 2^32 forces 2, but 54 * 2^32 = phi(5*13*17*19*257*65537)")

# 8. S = {2, 257}.  The fresh primes 2^6*257^2 + 1 and 2^16*257^8 + 1 undercut most K.
print("8. S = {2, 257}")
good = []
for K in range(2, 21):
    a = totient(514**K)
    pre = preimages(a)
    if all(n % 514 == 0 for n in pre):
        assert Fraction(pre[0], a) == Fraction(2 * 257, 256) and pre[0] == 514**K
        good.append(K)
assert good == [15, 16]
assert isprime(2**6 * 257**2 + 1) and isprime(2**16 * 257**8 + 1)
print("  L(phi(514^K)) = 514^K and every preimage is divisible by 514, exactly for K = 15, 16 among K <= 20")
# 9. Rigid extensions, even least preimages, and two compatible sets of five chain primes.
print("9. rigid extensions, even least preimages, sets of five")
pre, g = fibre_gcd(2**6 * 5 * 17**2 * 83)
assert pre == [11 * 17**3 * 167, 2 * 11 * 17**3 * 167]
pre, g = fibre_gcd(2**17 * 173 * 257)
assert g == 4 * 257**2 * 347 and pre[0] == 2**9 * 257**2 * 347
assert preimages(2**38 * 83**2)[0] == 2**33 * 167 * 2657
assert preimages(43 * 2**64)[0] == 2**33 * (43 * 2**32 + 1)
print("  7675840 = 2^6*5*17^2*83 forces 11*17*167;  2^17*173*257 forces 2*257*347, R = 2.01362")
print("  L(2^38*83^2) = 2^33*167*2657, R = 2.01281;  R(43*2^64) = 2 + 1.1e-11")
for chain, us in (((2393, 10733, 15773, 16553, 19373), (1, 1, 1, 1, 1)), ((557, 2003, 3863, 6173, 14783), (3, 1, 1, 1, 1))):
    a = 2 ** (8 + sum(us)) * 23 * prod(chain)
    M = 47 * prod(2**u * l + 1 for l, u in zip(chain, us))
    assert preimages(a) == [M * n for n in preimages(128)]
    print(f"  chain 23, {chain}: fibre = M * F(128), R = {float(Fraction(255 * M, a)):.10f}")
print("all checks passed")
