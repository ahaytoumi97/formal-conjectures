"""
Erdős Problem 51 at the squarefree primorial totients a_y = phi(prod_{p <= y} p) = prod_{p <= y} (p - 1).
Run: python3 test_erdos51_squarefree.py   (needs sympy; about three minutes)

Part A.  Certified upper bounds for R(a_y).  For each prime y <= 400 the script finds a divisor d of a_y with
         d + 1 and a_y/d + 1 both prime (or a_y + 1 prime).  Then n = (d + 1)(a_y/d + 1) is a preimage of
         a_y, so R(a_y) <= n/a_y.  The primes are proved prime by Lucas's test (q - 1 is y-smooth).
         For y <= 23 the exact value of R(a_y) is computed from the whole fibre.
Part B.  The carrier construction of erdos51_squarefree.tex, run end to end at finite height.
         Delete 2 and the odd primes p <= z.  For each such p add a prime q = 1 + 2^k (p-1) s_1...s_k > y.
         For each s_i delete a carrier P_i = 1 + 2 s_i c_i <= y, with c_i odd and free of primes <= z, and
         raise the exponent of every prime of c_i in m.  The script checks phi(m) = phi(N) exactly.
         This tests the identity (Lemma 1 of the note), not the analytic lemmas.
"""
import random
from fractions import Fraction
from math import prod

from sympy import divisors, factorint, isprime, primerange

random.seed(51)


def preimages(m):
    """All n with phi(n) = m (the recursion of test_erdos51.py)."""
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
    return out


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


def two_prime_preimage(ps, tries=200000):
    """A divisor d of a = prod (p - 1) with d + 1 and a/d + 1 prime, found by random balanced splits."""
    fac = {}
    for p in ps:
        for r, e in factorint(p - 1).items():
            fac[r] = fac.get(r, 0) + e
    a = prod(r**e for r, e in fac.items())
    rs = sorted(fac)
    if lucas_prime(a + 1, rs):
        return a, 1
    for _ in range(tries):
        d = 1
        for r in rs:
            e = fac[r]
            lo, hi = max(0, e // 2 - 3), min(e, e // 2 + 3)
            d *= r ** random.randint(lo, hi)
        if isprime(d + 1) and isprime(a // d + 1):
            assert lucas_prime(d + 1, [r for r in rs if d % r == 0])
            assert lucas_prime(a // d + 1, [r for r in rs if (a // d) % r == 0])
            return a, d
    return a, None


print("A. squarefree primorial totients: exact R for y <= 23, certified upper bounds for y <= 400")
worst = 0
for y in primerange(2, 401):
    ps = list(primerange(2, y + 1))
    a = prod(p - 1 for p in ps)
    if y <= 23:
        n = min(preimages(a))
        print(f"  y = {y:3d}: a = {a}, least preimage {n} = {dict(factorint(n))}, R = {float(Fraction(n, a)):.9f}")
        continue
    a, d = two_prime_preimage(ps)
    assert d is not None, y
    n = a + 1 if d == 1 and isprime(a + 1) else (d + 1) * (a // d + 1)
    bound = Fraction(n - a, a)
    digits = len(str(bound.denominator // bound.numerator))
    worst = max(worst, bound)
    if y in (29, 31, 37, 41, 43, 47, 97, 199, 397):
        print(f"  y = {y:3d}: a has {len(str(a))} digits; preimage with {1 if n == a + 1 else 2} prime factors; R - 1 < 10^-{digits - 1}")
print(f"  all primes 29 <= y <= 400: R(a_y) - 1 <= {float(worst):.3e}")


def carrier_construction(y, z):
    primes = list(primerange(2, y + 1))
    small = [p for p in primes if 2 < p <= z]

    def rough(c):                                   # odd and free of primes <= z
        return c % 2 == 1 and all(c % r for r in primerange(3, z + 1))

    carriers_of = {}                                # s -> carriers P = 1 + 2 s c, c odd and z-rough
    for P in primes:
        if P <= z or P % 4 != 3:
            continue
        for s in factorint((P - 1) // 2):
            if s > z and rough((P - 1) // (2 * s)):
                carriers_of.setdefault(s, []).append(P)
    usable = sorted(carriers_of)
    used_carriers, dumped, new_primes, dump = set(), set(), {}, {}

    def take_carrier(s):
        for P in reversed(carriers_of.get(s, [])):  # large carriers first
            c = (P - 1) // (2 * s)
            cf = factorint(c)
            if P in used_carriers or P in dumped or any(r in used_carriers for r in cf):
                continue
            return P, cf
        return None

    for p in small:
        done = False
        for i, s1 in enumerate(usable):
            if done:
                break
            for s2 in usable[i + 1:]:
                q = 1 + 4 * (p - 1) * s1 * s2
                if q <= y:
                    continue
                if q > 40 * y * z:
                    break
                if q in new_primes.values() or not isprime(q):
                    continue
                c1 = take_carrier(s1)
                if c1 is None:
                    break
                used_carriers.add(c1[0])
                c2 = take_carrier(s2)
                if c2 is None:
                    used_carriers.discard(c1[0])
                    continue
                used_carriers.add(c2[0])
                for _, cf in (c1, c2):
                    for r, e in cf.items():
                        dump[r] = dump.get(r, 0) + e
                        dumped.add(r)
                new_primes[p] = q
                done = True
                break
        assert done, (y, z, p)
    deleted = {2} | set(small) | used_carriers
    assert not (set(dump) & deleted)
    m = {p: 1 + dump.get(p, 0) for p in primes if p not in deleted}
    for q in new_primes.values():
        assert q not in m
        m[q] = 1
    phi_m = prod(p ** (e - 1) * (p - 1) for p, e in m.items())
    phi_N = prod(p - 1 for p in primes)
    assert phi_m == phi_N
    ratio_m = prod(Fraction(p, p - 1) for p in m)
    ratio_N = prod(Fraction(p, p - 1) for p in primes)
    target = prod(Fraction(p, p - 1) for p in primes if p > z)
    print(f"  y = {y}, z = {z}: deleted 2, {len(small)} odd primes <= z and {len(used_carriers)} carriers; "
          f"phi(m) = phi(N) exactly; N/phi(N) = {float(ratio_N):.4f}, m/phi(m) = {float(ratio_m):.4f} "
          f"(prod over z < p <= y: {float(target):.4f})")


print("B. carrier construction, phi(m) = phi(N) checked exactly")
for y, z in ((10**4, 20), (10**5, 50), (10**6, 100), (10**6, 300)):
    carrier_construction(y, z)
print("all checks passed")
