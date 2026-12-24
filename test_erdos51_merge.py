"""
Erdős Problem 51: computations for erdos51_bridge.tex.  Needs sympy and numpy.

  python3 test_erdos51_merge.py merges [y]    randomised greedy pure merges on prime sets below y
  python3 test_erdos51_merge.py big [y]       the same for all odd primes below y only (y = 10^5)
  python3 test_erdos51_merge.py absorb [K]    n = prod_{3<=p<=19} p^K: no pure merge, absorption works
  python3 test_erdos51_merge.py mergefree     the record set is merge-free; greedy merge-free search
  python3 test_erdos51_merge.py mfmax [P0]    largest ratio of a merge-free set of odd primes <= P0
  python3 test_erdos51_merge.py scan [X]      merge-free odd n <= X of large ratio (X = 10^8)

A merge system for an odd n deletes pairwise coprime unitary blocks g of n and inserts the primes
q = phi(g) * s + 1 (s absorbed from the kept part; a prime block needs s >= 2).  For squarefree n
every merge is pure (s = 1), so no block is prime.
A set D of odd primes is merge-free if, for every G in D with |G| >= 2, the number
1 + prod_{d in G} (d - 1) is composite or lies in D; it is strongly merge-free if that number is
always composite.  Rigour: a "composite" verdict is always proved (sympy's tests and our
Miller-Rabin witnesses never call a prime composite).  Every prime that a conclusion depends on is
proved prime by Lucas's test, using the known factorisation of q - 1: the new primes in "merges"
and "absorb", and all prime blocks in "mfmax".  In "scan" every candidate is below X, and a sieve
decides it.  The greedy searches in "mergefree" only find examples; their merge-freeness rests on
composite verdicts alone.
"""
import itertools
import math
import random
import sys
from fractions import Fraction

import numpy as np
from sympy import factorint, isprime, primerange, totient


def rho(S):
    return math.prod(p / (p - 1) for p in S)


def lucas_prime(q, rs):
    """Proof that q is prime, given the set rs of all primes dividing q - 1 (Lucas's test in
    Selfridge's form: for each r some base b has b^(q-1) = 1 and b^((q-1)/r) != 1 mod q)."""
    assert all(isprime(r) and (q - 1) % r == 0 for r in rs)
    m = q - 1
    for r in rs:
        while m % r == 0:
            m //= r
    assert m == 1, "rs must contain every prime factor of q - 1"
    for r in rs:
        for b in range(2, min(q, 1000)):
            if pow(b, q - 1, q) != 1:
                return False
            if pow(b, (q - 1) // r, q) != 1:
                break
        else:
            return False
    return True


def primes_of(n):
    return set(factorint(n))


# ---------------------------------------------------------------------------------------------
# 1. Randomised greedy pure merges.
def greedy_merge(D, e=None, kmax=6, tries=400, seed=1):
    """Greedy merge system for n = prod d^{e_d}; returns rho(D), rho(U), rho(Q), U, group sizes.
    Valid in the sense of IsMerge with s = 1: blocks are disjoint, every q is prime, q is not in D,
    and the q are distinct."""
    e = e or {d: 1 for d in D}
    rnd = random.Random(seed)
    Dset, alive, used, groups = set(D), sorted(D), set(), []
    phi = lambda d: d ** (e[d] - 1) * (d - 1)
    for d in sorted(D):
        if d not in alive:
            continue
        if e[d] >= 2:
            q = phi(d) + 1
            if q not in Dset and q not in used and isprime(q):
                groups.append(([d], q)); used.add(q); alive.remove(d)
                continue
        others = [x for x in alive if x != d]
        done = False
        for k in range(2, kmax + 1):
            if len(others) < k - 1:
                break
            for _ in range(tries):
                pool = others[len(others) // 2:] if len(others) > 2 * k else others
                part = rnd.sample(pool, k - 1)
                q = phi(d) * math.prod(phi(x) for x in part) + 1
                if q not in Dset and q not in used and isprime(q):
                    groups.append(([d] + part, q)); used.add(q); alive.remove(d)
                    for x in part:
                        alive.remove(x)
                    done = True
                    break
            if done:
                break
    sizes = {}
    for G, q in groups:
        sizes[len(G)] = sizes.get(len(G), 0) + 1
        rs = set().union(*(primes_of(x - 1) | ({x} if e[x] >= 2 else set()) for x in G))
        assert lucas_prime(q, rs), q
    return rho(D), rho(alive), rho([q for _, q in groups]), alive, dict(sorted(sizes.items()))


def show(label, D, e=None, **kw):
    rD, rU, rQ, U, sizes = greedy_merge(D, e, **kw)
    print(f"  {label:34s} |D|={len(D):5d} rho(D)={rD:7.3f} rho(U)={rU:.4f} cost={rQ:.5f} "
          f"rho(m)={rU * rQ:.4f} sizes={sizes}", flush=True)


def merges(y):
    print(f"1. greedy pure merges, primes below {y} (every new prime proved by Lucas's test)")
    odd = list(primerange(3, y))
    show("all odd primes", odd)
    show("p = 1 mod 4", [p for p in odd if p % 4 == 1])
    show("p = 3 mod 4", [p for p in odd if p % 4 == 3])
    show("p = 3 mod 5 (pairs blocked by 5)", [p for p in odd if p % 5 == 3])
    show("safe primes", [p for p in odd if isprime((p - 1) // 2)])
    show("random half", sorted(random.Random(7).sample(odd, len(odd) // 2)))
    show("all odd primes, e = 2", odd, {d: 2 for d in odd})
    rnd = random.Random(7)
    show("all odd primes, e in 1..5", odd, {d: rnd.randint(1, 5) for d in odd})
    # residue classes that block small group sizes
    D = [p for p in primerange(3, 40 * y) if p % 595 == 88]
    for d in D:
        assert (d - 1) % 5 == 2 and (d - 1) % 7 == 3 and (d - 1) % 17 == 2
    show("88 mod 595 (sizes 2..4 blocked)", D)
    D = [p for p in primerange(3, 1500 * y) if p % 6545 == 1873]
    for d in D:
        assert (d - 1) % 5 == 2 and (d - 1) % 7 == 3 and (d - 1) % 17 == 2 and (d - 1) % 11 == 2
    show("1873 mod 6545 (sizes 2..6 blocked)", D, kmax=9, tries=300)


# ---------------------------------------------------------------------------------------------
# 2. Pure merges fail for large exponents; absorption repairs them.
def mr_composite(n, bases=(2, 3, 5, 7, 11)):
    """True if a Miller-Rabin base proves the odd number n >= 3 composite.  Bases divisible by n
    are skipped, so a prime is never called composite."""
    assert n >= 3 and n % 2 == 1
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return True
    return False


def absorb(K):
    print(f"2. n = prod_(3<=p<=19) p^{K}")
    P = [3, 5, 7, 11, 13, 17, 19]
    phik = {p: p ** (K - 1) * (p - 1) for p in P}
    open_blocks = [G for r in range(1, 8) for G in itertools.combinations(P, r)
                   if not mr_composite(math.prod(phik[p] for p in G) + 1)]
    print(f"  pure merges: 127 blocks, not proved composite: {open_blocks}")
    rnd = random.Random(1)
    A = B = 0
    qs = []
    for p in [3, 5, 7, 11, 13]:
        tries = 0
        while True:
            tries += 1
            a, b = rnd.randint(0, 40), rnd.randint(0, 40)
            q = phik[p] * 17 ** a * 19 ** b + 1
            if not mr_composite(q) and isprime(q):
                rs = primes_of(p - 1) | {p} | ({17} if a else set()) | ({19} if b else set())
                assert lucas_prime(q, rs)
                qs.append(q); A += a; B += b
                print(f"  p={p}: q = 1 + phi(p^K) 17^{a} 19^{b}, {len(str(q))} digits, {tries} tries,"
                      f" proved prime")
                break
    assert A <= K - 1 and B <= K - 1
    phi_n = math.prod(phik.values())
    phi_m = 17 ** (K - A - 1) * 16 * 19 ** (K - B - 1) * 18 * math.prod(q - 1 for q in qs)
    print(f"  v = 17^{K - A} 19^{K - B};  phi(m) == phi(n): {phi_m == phi_n};  rho(n) = {rho(P):.4f}, "
          f"rho(u) = {rho([17, 19]):.7f}, rho(m) = {rho([17, 19]) * math.prod(q / (q - 1) for q in qs):.7f}")


# ---------------------------------------------------------------------------------------------
# 3. Merge-free sets.
def strongly_merge_free(D):
    return all(not isprime(math.prod(d - 1 for d in G) + 1)
               for r in range(2, len(D) + 1) for G in itertools.combinations(D, r))


def greedy_merge_free(order):
    """Add primes in the given order while the set stays strongly merge-free."""
    D, prods = [], [1]
    for d in order:
        if all(not isprime(x * (d - 1) + 1) for x in prods[1:]):
            D.append(d)
            prods += [x * (d - 1) for x in prods]
            if len(prods) > 1 << 14:
                break
    return sorted(D)


def mergefree():
    print("3. merge-free sets")
    chain = [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867]
    assert all(isprime(d) for d in chain) and strongly_merge_free(chain)
    blocks = [math.prod(d - 1 for d in G) + 1
              for r in range(2, len(chain) + 1) for G in itertools.combinations(chain, r)]
    base2 = sum(mr_composite(x, bases=(2,)) for x in blocks)
    r = math.prod(Fraction(d, d - 1) for d in chain)
    print(f"  record set {chain}: strongly merge-free; base 2 is a Miller-Rabin witness for "
          f"{base2} of the {len(blocks)} blocks; rho = {float(r):.14f}")
    print(f"  Fermat primes 3,5,17,257,65537: strongly merge-free "
          f"{strongly_merge_free([3, 5, 17, 257, 65537])}, "
          f"rho = {rho([3, 5, 17, 257, 65537]):.10f}")
    primes = list(primerange(3, 10 ** 5))
    D = greedy_merge_free(primes)
    print(f"  greedy strongly merge-free set below 1e5, increasing order: {D}, rho = {rho(D):.10f}")
    best = D
    for seed in range(1, 40):
        rnd = random.Random(seed)
        E = greedy_merge_free(sorted(primes, key=lambda p: p * rnd.uniform(0.3, 3)))
        if rho(E) > rho(best):
            best = E
    print(f"  best of 39 randomised orders: {best}, rho = {rho(best):.10f}")


# ---------------------------------------------------------------------------------------------
# 4. Largest ratio of a merge-free set of odd primes <= P0, by exhaustion over all subsets.
def sos_or(a, k):
    """b[D] = OR of a[G] over all G contained in D (sum over subsets), in place."""
    for i in range(k):
        v = a.reshape(-1, 2, 1 << i)
        v[:, 1, :] |= v[:, 0, :]
    return a


def mfmax(P0):
    print(f"4. merge-free sets of odd primes <= {P0}, all subsets")
    ps = list(primerange(3, P0 + 1))
    k = len(ps)
    index = {p: i for i, p in enumerate(ps)}
    pr = math.prod(primerange(3, 1000))
    small = set(primerange(3, 1000))
    rs_of = [primes_of(p - 1) for p in ps]
    prodm1 = [1] * (1 << k)
    good = np.zeros(1 << k, dtype=np.uint8)        # 1 if |G| >= 2 and 1 + prod(d - 1) is prime
    target = {}                                     # good G whose prime lies in the universe
    n_good = 0
    for mask in range(1, 1 << k):
        low = mask & -mask
        x = prodm1[mask ^ low] * (ps[low.bit_length() - 1] - 1)
        prodm1[mask] = x
        if mask & (mask - 1):
            g = math.gcd(x + 1, pr)
            if (g == 1 or (g == x + 1 and x + 1 in small)) and isprime(x + 1):
                rs = set().union(*(rs_of[i] for i in range(k) if mask >> i & 1))
                assert lucas_prime(x + 1, rs), x + 1
                good[mask] = 1
                n_good += 1
                if x + 1 in index:
                    target[mask] = index[x + 1]
    print(f"  {n_good} prime blocks, all proved prime by Lucas's test; "
          f"{len(target)} of them give a prime <= {P0}")
    logrho = np.zeros(1 << k)
    for i, p in enumerate(ps):
        logrho[1 << i: 2 << i] = logrho[: 1 << i] + math.log(p / (p - 1))
    # strongly merge-free: no prime block at all
    bad_strong = sos_or(good.copy(), k)
    # merge-free: every prime block G of D has its prime in D
    forb = good.copy()
    for m in target:
        forb[m] = 0
    bad = sos_or(forb, k)
    masks = np.arange(1 << k, dtype=np.int64)
    for j in sorted(set(target.values())):
        a = np.zeros(1 << k, dtype=np.uint8)
        for m, t in target.items():
            if t == j:
                a[m] = 1
        sos_or(a, k)
        bad |= a & ((masks >> j) & 1 ^ 1).astype(np.uint8)
    for name, b in (("strongly merge-free", bad_strong), ("merge-free", bad)):
        free = np.flatnonzero(b == 0)
        order = free[np.argsort(-logrho[free])][:3]
        print(f"  {name}: {len(free)} sets; largest ratios:")
        for m in order:
            D = [ps[i] for i in range(k) if m >> i & 1]
            exact = math.prod(Fraction(d, d - 1) for d in D)
            # direct check of the set itself: every block composite (proved) or a prime in D
            for r in range(2, len(D) + 1):
                for G in itertools.combinations(D, r):
                    q = math.prod(d - 1 for d in G) + 1
                    assert mr_composite(q, bases=tuple(primerange(2, 100))) or \
                        (name == "merge-free" and q in D), (D, G)
            print(f"    {D}: rho = {exact} = {float(exact):.9f}")


# ---------------------------------------------------------------------------------------------
# 5. Odd n <= X.  By Theorem 2(b), an odd n is merge-free unless some unitary divisor g > 1 and
# some t | w, where w = prod p^(e_p - 1) over the primes p of u = n / g, give a prime
# q = phi(g) t + 1 not dividing n; a prime block g needs t >= 2.  Always q < n, so a sieve decides.
def divisors(pairs):
    ds = [1]
    for p, a in pairs:
        ds = [d * p ** i for d in ds for i in range(a + 1)]
    return ds


def find_merge(fac, n, isp, prime_blocks=True):
    """A candidate (g, t, q) with q prime (isp decides) not dividing n, or None.  Without
    prime_blocks, prime blocks are not allowed (the variant of Definition 1 without them)."""
    ps = sorted(fac)
    for mask in range(1, 1 << len(ps)):
        G = [p for i, p in enumerate(ps) if mask >> i & 1]
        if len(G) == 1 and fac[G[0]] == 1:
            if not prime_blocks:
                continue
            tmin = 2
        else:
            tmin = 1
        phig = math.prod(p ** (fac[p] - 1) * (p - 1) for p in G)
        for t in divisors([(p, fac[p] - 1) for i, p in enumerate(ps) if not mask >> i & 1]):
            q = phig * t + 1
            if t >= tmin and isp(q) and n % q:
                return math.prod(p ** fac[p] for p in G), t, q
    return None


def set_partitions(items):
    if not items:
        yield []
        return
    for part in set_partitions(items[1:]):
        for i in range(len(part)):
            yield part[:i] + [[items[0]] + part[i]] + part[i + 1:]
        yield [[items[0]]] + part


def direct_has_merge(n, prime_blocks=True):
    """Definition 1 directly: some merge system with at least one block merges n."""
    fac = factorint(n)
    ps = sorted(fac)
    for r in range(1, len(ps) + 1):
        for S in itertools.combinations(ps, r):         # the primes that go into blocks
            kept = [p for p in ps if p not in S]
            u = math.prod(p ** fac[p] for p in kept)
            for part in set_partitions(list(S)):
                blocks = [math.prod(p ** fac[p] for p in b) for b in part]
                for ex in itertools.product(*[range(1, fac[p] + 1) for p in kept]):
                    v = math.prod(p ** a for p, a in zip(kept, ex))
                    A = u // v
                    divs = [d for d in range(1, A + 1) if A % d == 0]
                    for ss in itertools.product(divs, repeat=len(blocks)):
                        if math.prod(ss) != A:
                            continue
                        qs = []
                        for g, t in zip(blocks, ss):
                            q = int(totient(g)) * t + 1
                            if (isprime(g) and (not prime_blocks or t < 2)) or not isprime(q) \
                                    or v % q == 0 or q in qs:
                                break
                            qs.append(q)
                        else:
                            return True
    return False


def scan(X):
    print(f"5. odd n <= {X}: merge-free numbers with rho(n) > 2")
    H = X // 2 + 1                                  # index i stands for the odd number 2 i + 1
    isp = np.ones(H, dtype=bool)
    isp[0] = False
    spf = np.zeros(H, dtype=np.uint16)              # least prime factor of a composite 2 i + 1
    for p in range(3, math.isqrt(X) + 1, 2):
        if isp[(p - 1) // 2]:
            isp[(p * p - 1) // 2::p] = False
            v = spf[(p * p - 1) // 2::p]
            v[v == 0] = p
    logrho = np.zeros(H, dtype=np.float32)
    for i in np.flatnonzero(isp).tolist():
        p = 2 * i + 1
        logrho[i::p] += math.log(p / (p - 1))
    rstar = math.prod(Fraction(d, d - 1) for d in
                      [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867])
    cand = np.flatnonzero(logrho > math.log(2.0) - 1e-5)
    cand = cand[np.argsort(-logrho[cand], kind="stable")]
    print(f"  {len(cand)} odd n <= {X} have rho(n) > 2 - 1e-5 (single precision)")
    odd_isp = lambda q: bool(isp[(q - 1) // 2])     # every candidate q is odd and below n
    found = {True: [], False: []}
    for i in cand.tolist():
        n = 2 * i + 1
        fac, m = {}, n
        while m > 1:
            p = int(spf[(m - 1) // 2]) or m
            fac[p] = fac.get(p, 0) + 1
            m //= p
        for pb in (True, False):
            if find_merge(fac, n, odd_isp, pb) is None:
                found[pb].append(n)
    for pb, name in ((True, "Definition 1"), (False, "no prime blocks")):
        L = found[pb]
        r = [math.prod(Fraction(p, p - 1) for p in factorint(n)) for n in L]
        L, r = [n for n, x in zip(L, r) if x > 2], [x for x in r if x > 2]
        above = [n for n, x in zip(L, r) if x > rstar]
        print(f"  {name}: {len(L)} merge-free n with rho > 2; {len(above)} with rho > rho(D*)"
              + (f", the least {min(above)}" if above else ""))
        for n, x in list(zip(L, r))[:4]:
            print(f"    n = {n} = {factorint(n)}: rho = {x} = {float(x):.7f}")
    for n in range(3, 10 ** 5, 2):
        for pb in (True, False):
            assert direct_has_merge(n, pb) == (find_merge(factorint(n), n, isprime, pb) is not None), n
    print("  the single-block test agrees with Definition 1 for every odd n < 10^5")
    # two numbers that are merge-free only without prime blocks
    for fac in ({3: 1, 5: 1, 7: 3}, {3: 1, 5: 1, 7: 32, 19: 25}):
        n = math.prod(p ** e for p, e in fac.items())
        r = math.prod(Fraction(p, p - 1) for p in fac)
        assert find_merge(fac, n, isprime, False) is None
        g, t, q = find_merge(fac, n, isprime, True)
        assert lucas_prime(q, primes_of(q - 1))
        print(f"  n = {fac}: rho = {r} = {float(r):.7f}; every candidate with g not prime is "
              f"composite; the prime block g = {g} with t = {t} gives the prime q = {q}")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "all"
    if cmd in ("merges", "all"):
        merges(int(sys.argv[2]) if len(sys.argv) > 2 and cmd == "merges" else 20000)
    if cmd == "big":
        print("1'. greedy pure merges, all odd primes (every new prime proved by Lucas's test)")
        show("all odd primes", list(primerange(3, int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 5)))
    if cmd in ("absorb", "all"):
        absorb(int(sys.argv[2]) if len(sys.argv) > 2 and cmd == "absorb" else 300)
    if cmd in ("mergefree", "all"):
        mergefree()
    if cmd in ("mfmax", "all"):
        mfmax(int(sys.argv[2]) if len(sys.argv) > 2 and cmd == "mfmax" else 83)
    if cmd == "scan":
        scan(int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 8)
