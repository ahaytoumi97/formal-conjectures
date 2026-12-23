"""
Erdős Problem 51: exact check of the construction of Theorem A in erdos51_sparse_note.tex.
Run: python3 test_erdos51_sparse.py   (needs sympy; under a minute)

Seed: N = prod_{p in PP} p^{e_p}, where PP contains every prime of (z, y], an arbitrary subset of the primes
<= z (holes), exponents e_p in {1, 2, 3} for p <= y/2 and e_p = 1 on the carrier window (y/2, y].
Construction (with e = 2, so every cofactor is d = s1 * s2 and every carrier has j = 1):
  blocks      b = p - 1 once and b = p (e_p - 1 times) for each p in PP with p <= z   (for p = 2: b = 2 only)
  new primes  q = 1 + 4 * b * s1 * s2 > y, one per block
  carriers    P = 1 + 2 * s * c in the window, P = 3 (mod 4), c odd and free of primes <= z
  m           = prod over kept r of r^(e_r + v_r(C)) * prod q,   C = product of the c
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


def run(y, z, hole_prob, seed):
    rng = random.Random(seed)
    primes = list(primerange(2, y + 1))
    small_all = [p for p in primes if p <= z]
    holes = {p for p in small_all if rng.random() < hole_prob}
    N = {p: (1 if 2 * p > y else rng.choice((1, 1, 2, 3))) for p in primes if p not in holes}
    odd_small = list(primerange(3, z + 1))

    carriers_of = {}
    for P in primes:
        if 2 * P <= y or P % 4 != 3:
            continue
        for s in factorint((P - 1) // 2):
            c = (P - 1) // (2 * s)
            if s > z and c % 2 == 1 and all(c % r for r in odd_small):
                carriers_of.setdefault(s, []).append((P, c))
    usable = sorted(carriers_of)

    blocks = []
    for p in small_all:
        if p in holes:
            continue
        if p > 2:
            blocks.append(p - 1)
        blocks += [p] * (N[p] - 1)

    used, new_primes, C = set(), [], Counter()

    def take(s):
        for P, c in carriers_of[s]:
            if P not in used:
                return P, c
        return None

    for b in blocks:
        found = False
        for i, s1 in enumerate(usable):
            for s2 in usable[i + 1:]:
                q = 1 + 4 * b * s1 * s2
                if q <= y or q in new_primes or not isprime(q):
                    continue
                c1 = take(s1)
                if c1 is None:
                    break
                used.add(c1[0])
                c2 = take(s2)
                if c2 is None:
                    used.discard(c1[0])
                    continue
                used.add(c2[0])
                for _, c in (c1, c2):
                    C.update(factorint(c))
                new_primes.append(q)
                found = True
                break
            if found:
                break
        assert found, (y, z, b)

    deleted = {p for p in small_all if p in N} | used
    assert all(r in N and r not in deleted for r in C)          # C is supported on kept primes of PP
    m = {r: e + C[r] for r, e in N.items() if r not in deleted}
    for q in new_primes:
        assert q not in N and q not in m
        m[q] = 1
    assert phi_factored(m) == phi_factored(N)
    print(f"  y = {y}, z = {z}: {len(holes)} holes <= z, {len(blocks)} blocks, {len(used)} carriers; "
          f"phi(m) = phi(N) exactly; N/phi(N) = {ratio(N):.4f}, m/phi(m) = {ratio(m):.4f}")


if __name__ == "__main__":
    print("mixed exponents, holes below z, exponent 1 on (y/2, y]")
    run(10**5, 30, 0.0, 1)
    run(10**5, 50, 0.3, 2)
    run(10**6, 100, 0.3, 3)
    run(10**6, 200, 0.5, 4)
    print("all checks passed")
