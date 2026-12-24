"""Data for the Lean proof that prod D_11 is the least preimage of its totient.

Usage: python3 test_erdos51_lp_lean.py

The Lean theorem `isLeast_prod_recordSet11` in erdos51_bridge.lean does not depend on this script.
The script produces the data that the Lean file contains and mirrors the two kernel checks.

1. a = phi(prod D_11) = prod (d - 1) and its factorisation (`recordTotientFactors11`).
2. The divisors d of a, from the exponent vectors (`divisorsOfFactors`). The candidates are the
   numbers d + 1 that are prime (`recordCandidates11`). Every other d + 1 must have a
   compositeness certificate: a prime factor below 100 (`primesBelow100`) or the Fermat witness 2
   (`compositeCert`). This mirrors `recordDivisors11_cert`.
3. A Python copy of `lpCover` and `lpCheck`, with node counts. This mirrors `recordCover11_cert`.
4. The Lean lists, printed for copying.
"""
import math
import textwrap
from itertools import product

from sympy import factorint, isprime, primerange

D11 = [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867, 1470399611987]
PRIMES_BELOW_100 = list(primerange(2, 100))


def composite_cert(x):
    """The Lean `compositeCert primesBelow100 x`: 'factor', 'fermat' or None."""
    if any(1 < p < x and x % p == 0 for p in PRIMES_BELOW_100):
        return 'factor'
    if x > 2 and pow(2, x - 1, x) != 1:
        return 'fermat'
    return None


def divisors_of_factors(fs):
    """The Lean `divisorsOfFactors`: all divisors of prod p^e, from the exponent vectors."""
    out = []
    for exps in product(*[range(e + 1) for _, e in fs]):
        d = 1
        for (p, _), i in zip(fs, exps):
            d *= p ** i
        out.append(d)
    return out


class Search:
    """Python copies of `lpCheck`, `lpCover` and `powLoop`, with node counts."""

    def __init__(self, N, L):
        self.N, self.L = N, L
        self.nodes = {'lpCheck': 0, 'lpCover': 0}

    def pow_loop(self, f, p, m, P):
        c, q = p - 1, p
        while c != 0 and m % c == 0:
            if not f(m // c, P * q):
                return False
            c, q = c * p, q * p
        return True

    def check(self, T, m, P):
        self.nodes['lpCheck'] += 1
        if not T:
            return m != 1 or self.N <= P
        if self.N <= P * m:
            return True
        p, rest = T[0], T[1:]
        return (self.check(rest, m, P)
                and self.pow_loop(lambda m2, P2: self.check(rest, m2, P2), p, m, P))

    def cover(self, Q, m, P):
        self.nodes['lpCover'] += 1
        if not Q:
            T = [r for r in self.L if r != 1 and m % (r - 1) == 0]
            return self.check(T, m, P)
        if self.N <= P * m:
            return True
        q, rest = Q[0], Q[1:]
        if m % q != 0:
            return self.cover(rest, m, P)
        if q in self.L:
            return False
        return all(self.pow_loop(lambda m2, P2: self.cover(rest, m2, P2), p, m, P)
                   for p in self.L if (p - 1) % q == 0)


def lean_list(xs, indent=2):
    body = textwrap.fill(', '.join(map(str, xs)), 96 - indent - 1)
    return '[' + body.replace('\n', '\n' + ' ' * (indent + 1)) + ']'


def main():
    N = math.prod(D11)
    a = math.prod(d - 1 for d in D11)
    fac = {}
    for d in D11:
        for q, e in factorint(d - 1).items():
            fac[q] = fac.get(q, 0) + e
    fs = sorted(fac.items())
    assert all(isprime(q) for q, _ in fs) and math.prod(q ** e for q, e in fs) == a
    divs = divisors_of_factors(fs)
    assert len(set(divs)) == len(divs)
    candidates = sorted(d + 1 for d in divs if isprime(d + 1))
    certs = {'factor': 0, 'fermat': 0}
    for d in divs:
        if d + 1 in candidates:
            continue
        kind = composite_cert(d + 1)
        assert kind is not None, f'no certificate for {d + 1}'
        certs[kind] += 1
    odd_primes = sorted((q for q, _ in fs if q != 2), reverse=True)
    search = Search(N, candidates)
    ok = search.cover(odd_primes, a, 1)

    print(f'prod D_11 = {N}')
    print(f'a = phi(prod D_11) = {a}')
    print('a = ' + ' * '.join(f'{q}^{e}' if e > 1 else str(q) for q, e in fs))
    print(f'divisors of a: {len(divs)}; candidates d + 1 prime: {len(candidates)}')
    print(f'compositeness certificates: {certs["factor"]} by a prime factor below 100, '
          f'{certs["fermat"]} by the Fermat witness 2')
    print(f'lpCover {lpcover_result(ok)}; nodes: {search.nodes}')
    print()
    print('recordTotientFactors11 :=')
    print('  ' + lean_list([f'({q}, {e})' for q, e in fs]))
    print('recordCandidates11 :=')
    print('  ' + lean_list(candidates))
    print('recordOddPrimes11 :=')
    print('  ' + lean_list(odd_primes))


def lpcover_result(ok):
    return 'returns true: prod D_11 <= n for every n with phi(n) = a' if ok else 'FAILS'


if __name__ == '__main__':
    main()
