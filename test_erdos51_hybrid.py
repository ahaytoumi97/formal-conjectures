"""
Erdős Problem 51: exact check of the hybrid construction (Theorem 3 of erdos51_consolidated.tex).
Run: python3 test_erdos51_hybrid.py   (needs sympy; about ten seconds)

Seed: N = prod_{p <= y} p^{e_p} with e_p = 1 for p <= Y = y^lambda and e_p in {2, 3} for Y < p <= y.
Construction (every new prime has exactly one carried prime; its power of two is that of the carrier):
  deleted     2, every odd prime p <= z, and the carriers
  blocks      b = p - 1 for each odd p <= z
  new primes  q = 1 + 2^j * b * sigma * s > y, one per block, with
                sigma  a carried prime: it has a carrier P = 1 + 2^j * sigma * c in (Y/2, Y],
                       c odd and free of primes <= z (so e_P = 1 and the primes of c are kept primes <= Y);
                s      an absorbed prime of (Y, y], used once; its exponent drops from e_s >= 2 to e_s - 1
  m           = prod over kept r of r^(e_r + v_r(C) - [r absorbed]) * prod q,   C = product of the c
The script checks phi(m) = phi(N) exactly (as factorisations) and prints both ratios.
"""
import random
from collections import Counter

from sympy import factorint, isprime, primerange


def phi_factored(fac):
    out = Counter()
    for p, e in fac.items():
        if e > 1:
            out[p] += e - 1
        for r, k in factorint(p - 1).items():
            out[r] += k
    return out


def ratio(primes):
    x = 1.0
    for p in primes:
        x *= p / (p - 1)
    return x


def run(y, lam, z, seed):
    rng = random.Random(seed)
    Y = int(y ** lam)
    primes = list(primerange(2, y + 1))
    N = {p: (1 if p <= Y else rng.choice((2, 2, 3))) for p in primes}
    odd_small = list(primerange(3, z + 1))
    assert z < Y // 2

    carriers_of = {}
    for P in primerange(Y // 2 + 1, Y + 1):
        j = ((P - 1) & -(P - 1)).bit_length() - 1
        for sigma in factorint((P - 1) >> j):
            c = ((P - 1) >> j) // sigma
            if all(c % r for r in odd_small):
                carriers_of.setdefault(sigma, []).append((P, j, c))
    carried = sorted(carriers_of)
    absorbable = [s for s in primes if s > Y]

    used_carriers, used_absorbed, new_primes, C = set(), set(), [], Counter()
    for p in odd_small:
        b = p - 1
        found = False
        for sigma in carried:
            for P, j, c in carriers_of[sigma]:
                if P in used_carriers:
                    continue
                for s in absorbable:
                    q = 1 + 2 ** j * b * sigma * s
                    if q > 2 * y * b:
                        break
                    if q <= y or s in used_absorbed or q in new_primes or not isprime(q):
                        continue
                    found = True
                    break
                if found:
                    break
            if found:
                used_carriers.add(P)
                used_absorbed.add(s)
                C.update(factorint(c))
                new_primes.append(q)
                break
        assert found, (y, lam, z, p)

    deleted = {2} | set(odd_small) | used_carriers
    assert all(N[P] == 1 for P in deleted)                      # every deleted prime has exponent 1
    assert all(r not in deleted and r <= Y for r in C)          # C is supported on kept primes <= Y
    m = {}
    for r, e in N.items():
        if r in deleted:
            continue
        m[r] = e + C[r] - (1 if r in used_absorbed else 0)
        assert m[r] >= 1
    for q in new_primes:
        assert q > y and q not in m
        m[q] = 1
    assert phi_factored(m) == phi_factored(N)
    print(f"  y = {y}, lambda = {lam}, Y = {Y}, z = {z}: {len(new_primes)} new primes, "
          f"{len(used_carriers)} carriers in ({Y // 2}, {Y}], {len(used_absorbed)} absorbed primes; "
          f"phi(m) = phi(N) exactly; N/phi(N) = {ratio(N):.4f}, m/phi(m) = {ratio(m):.4f}")


if __name__ == "__main__":
    print("exponent 1 up to Y = y^lambda, exponent 2 or 3 above")
    run(10**5, 0.50, 20, 1)
    run(10**6, 0.40, 20, 2)
    run(10**6, 0.45, 30, 3)
    run(10**6, 0.50, 50, 4)
    run(3 * 10**6, 0.55, 70, 5)
    print("all checks passed")
