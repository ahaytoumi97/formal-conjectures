"""
Erdos Problem 51: exact test of the bookkeeping in the proof of Theorem 3 of erdos51_consolidated.tex,
as written there (written by the independent referee of 22 December 2026, not by the author of the proof):

  q - 1 = 2^e * b * 3 * sigma_2 ... sigma_k * a_q,   j_1 = e - k + 1,  j_i = 1 (i >= 2),
  carriers P_i in (Y/2, Y] with e_P = 1, v_2(P_i - 1) = j_i, c_i = (P_i - 1)/(2^j sigma_i) free of primes <= z,
  blocks: p - 1 (p odd, p <= z) and e_p - 1 copies of p (mixed exponents below Y/2), block 2 when e_2 >= 2.

It checks phi(m) = phi(N) as exact factorisations and the valuation balance of Proposition 2 at every prime.
The seed is all primes <= Y and a sample of primes above Y, which is enough for the identity.
It tests the identity and the bookkeeping, not the analytic lemmas.

Run: python3 test_erdos51_hybrid_exact.py   (needs sympy)
"""
import random, math
from collections import Counter
from sympy import factorint, isprime, primerange

def phi_fac(fac):
    out = Counter()
    for p, e in fac.items():
        if e > 1: out[p] += e - 1
        for r, k in factorint(p - 1).items(): out[r] += k
    return +out

def run(y, lam, z, e, seed):
    rng = random.Random(seed)
    Y = int(y ** lam)
    primes = list(primerange(2, Y + 1))
    N = {}
    extra = set()
    while len(extra) < 300:
        t = rng.randrange(Y + 1, y)
        if isprime(t): extra.add(t)
    for p in primes + sorted(extra):
        if p <= z: N[p] = rng.choice((1, 1, 2, 3))
        elif p <= Y // 2: N[p] = rng.choice((1, 1, 2))
        elif p <= Y: N[p] = 1
        else: N[p] = rng.choice((2, 2, 3, 5))
    small = [p for p in primes if p <= z]
    # carriers
    K = {}
    for P in primerange(Y // 2 + 1, Y + 1):
        t = P - 1; j = (t & -t).bit_length() - 1; t >>= j
        if j > e: continue
        for s in factorint(t):
            c = t // s
            if all(c % r for r in small):
                K.setdefault((s, j), []).append(P)
    blocks = []
    for p in small:
        if p > 2: blocks.append(p - 1)
        blocks += [p] * (N[p] - 1)
    used_car, used_abs, newp, C, A = set(), set(), [], Counter(), Counter()
    for b in blocks:
        M = 3 * 2 ** e * b
        ok = False
        n = (y // M) | 1
        while not ok:
            n += 2
            q = M * n + 1
            assert q <= 2 * y, ("no candidate in (y,2y]", b)
            if q <= y or q in newp or not isprime(q): continue
            f = factorint(n)
            lowp = [s for s, k in f.items() for _ in range(k) if s <= Y]
            hi = [s for s in f if s > Y]
            if any(f[s] > 1 or s in used_abs or s > y for s in hi): continue
            sig = [3] + sorted(lowp); k = len(sig)
            if k > e: continue
            js = [e - k + 1] + [1] * (k - 1)
            pick = []
            for s, j in zip(sig, js):
                cand = [P for P in K.get((s, j), []) if P not in used_car and P not in pick]
                if not cand: break
                pick.append(cand[0])
            else:
                ok = True
        for P, s, j in zip(pick, sig, js):
            used_car.add(P); C.update(factorint((P - 1) // (2 ** j * s)))
        for s in hi:
            used_abs.add(s); A[s] += 1
            if s not in N: N[s] = rng.choice((2, 2, 3, 5))   # (H4): primes of (Y,y] are in the seed with e >= 2
        newp.append(q)
    D = set(small) | used_car
    assert all(N[P] == 1 for P in used_car)
    assert all(r in N and r not in D for r in C) and all(r in N and r not in D for r in A)
    m = {}
    for r, er in N.items():
        if r in D: continue
        m[r] = er + C[r] - A[r]; assert m[r] >= 1
    for q in newp:
        assert q not in N and q not in m; m[q] = 1
    assert phi_fac(m) == phi_fac(N), "phi mismatch"
    # Pval balance, every prime sigma occurring anywhere
    sigs = set(phi_fac(N)) | set(m) | set(N)
    for s in sigs:
        v = lambda t: factorint(t).get(s, 0)
        delta = sum(v(q - 1) for q in newp) - sum(v(P - 1) for P in D)
        assert delta == max(N.get(s, 0) - 1, 0) - max(m.get(s, 0) - 1, 0), s
    rat = math.prod(p / (p - 1) for p in m)
    odd_b = sum(1 for b in blocks if b % 2); three_b = sum(1 for b in blocks if b % 3 == 0)
    print(f"y={y} lam={lam} Y={Y} z={z} e={e}: {len(blocks)} blocks ({odd_b} odd, {three_b} divisible by 3), "
          f"{len(used_car)} carriers, {len(used_abs)} absorbed; phi(m)=phi(N) exact, Pval balance holds; m/phi(m)={rat:.3f}")

run(10**8, 0.5, 20, 4, 1)
run(10**8, 0.5, 30, 5, 2)
run(10**9, 0.45, 30, 5, 3)
run(10**9, 0.54, 40, 6, 4)
