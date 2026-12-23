"""
Erdős Problem 51: exact forcing criterion on boxes of smooth totients with the least possible v_2.

Let T = {p_1 < ... < p_d} (d = 2 or 3) be primes p_i = 2 m_i + 1 = 3 (mod 4) with every m_i T-smooth.
For tau in N^d put a(tau) = 2^d * prod p_i^tau_i.  Since v_2(a) = d, a preimage n has at most d odd
primes.  Write u_i for the exponent vector of m_i and V_t for the set of vectors v <= tau such that
2^t * prod p_i^v_i + 1 is a prime outside T.  Then n is a preimage of a(tau) iff

    n = 2^k * prod_{i in U} p_i^(1+f_i) * (distinct primes of V_t1, ..., V_ts),
    sum_{i in U} (u_i + f_i e_i) + (sum of the chosen vectors) = tau,
    |U| + t1 + ... + ts + max(k-1, 0) = d.

So every preimage of a(tau) is divisible by every prime of T iff no solution has U != T.  This file
evaluates that criterion for all tau in a box at once (exact integer convolutions), and checks it
against a brute-force enumeration of the fibres.

Run:  python3 test_erdos51_forced_box.py            (self-test, then the boxes used in the note; about a minute)
      python3 test_erdos51_forced_box.py 3,7 120    (one box: T = {3, 7}, all exponents <= 120)

A "forced" answer is rigorous (a strong-pseudoprime test never rejects a prime, so no preimage is missed).
A "not forced" answer relies on the primes reported by sympy's Baillie-PSW test being prime.
"""
import sys
from itertools import combinations, product
from math import prod

import numpy as np
from sympy import factorint, isprime


def conv(a, b):
    """Exact convolution of two integer arrays on the box (truncated to the box)."""
    shape = [s + t - 1 for s, t in zip(a.shape, b.shape)]
    ax = list(range(a.ndim))
    c = np.fft.irfftn(np.fft.rfftn(a.astype(float), shape, ax) * np.fft.rfftn(b.astype(float), shape, ax), shape, ax)
    c = np.rint(c).astype(np.int64)
    return c[tuple(slice(0, s) for s in a.shape)]


def dilate(a, k):
    """b[v] = a[v / k] if k | v, else 0."""
    b = np.zeros_like(a)
    idx = tuple(slice(0, None, k) for _ in a.shape)
    sub = a[tuple(slice(0, (s - 1) // k + 1) for s in a.shape)]
    b[idx] = sub
    return b


def shift(a, u):
    """b[v] = a[v - u] (zero outside the box)."""
    b = np.zeros_like(a)
    src = tuple(slice(0, s - x) if x else slice(None) for s, x in zip(a.shape, u))
    dst = tuple(slice(x, None) if x else slice(None) for x in u)
    if all(x < s for s, x in zip(a.shape, u)):
        b[dst] = a[src]
    return b


def box_tables(T, E):
    """V[t][v] = 1 iff 2^t * prod p_i^v_i + 1 is a prime outside T, for t = 1..d and v in [0, E]^d."""
    d = len(T)
    V = [None] + [np.zeros((E + 1,) * d, dtype=np.int64) for _ in range(d)]
    pw = [[p**e for e in range(E + 1)] for p in T]
    for v in product(range(E + 1), repeat=d):
        m = prod(pw[i][v[i]] for i in range(d))
        for t in range(1, d + 1):
            q = (m << t) + 1
            if q not in T and isprime(q):
                V[t][v] = 1
    return V


def forced_box(T, E, V=None):
    """Boolean array F over [0, E]^d: F[tau] iff a(tau) is a totient all of whose preimages are divisible by prod T."""
    d = len(T)
    V = V or box_tables(T, E)
    u = []
    for p in T:
        f = factorint((p - 1) // 2)
        assert p % 4 == 3 and all(r in T for r in f), "T must be closed, with all primes 3 mod 4"
        u.append(tuple(f.get(r, 0) for r in T))
    zero = np.zeros((E + 1,) * d, dtype=np.int64)
    delta = zero.copy()
    delta[(0,) * d] = 1
    # W[j] > 0 iff some set of distinct primes outside T, of total 2-type exactly j, has vector sum v
    W = [delta, V[1]]
    if d >= 2:
        pairs = conv(V[1], V[1]) - dilate(V[1], 2)                 # ordered pairs of distinct type-1 primes
        W.append(V[2] + pairs)
    if d >= 3:
        c3 = conv(conv(V[1], V[1]), V[1])
        rep = conv(dilate(V[1], 2), V[1])                           # (x, x, z)
        triples = c3 - 3 * rep + 2 * dilate(V[1], 3)                # ordered triples of distinct type-1 primes
        W.append(V[3] + conv(V[2], V[1]) + triples)
    others = [sum(W[: r + 1]) for r in range(d + 1)]                # total type <= r (a power of 2 fills the rest)
    bad = zero.copy()
    for size in range(d):
        for U in combinations(range(d), size):
            x = others[d - size]
            for i in U:
                x = np.cumsum(shift(x, u[i]), axis=i)               # free exponent f_i >= 0 on the axis of p_i
            bad = bad + (x > 0)
    tot = delta
    for i in range(d):
        tot = np.cumsum(shift(tot, u[i]), axis=i)                   # the preimages prod p_i^(1+f_i)
    return (bad == 0) & (tot > 0), V


def preimages(m):
    """All n with phi(n) = m (the recursion of test_erdos51.py)."""
    from sympy import divisors
    cand = sorted((dd + 1 for dd in divisors(m) if isprime(dd + 1)), reverse=True)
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


def selftest():
    for T, E in (((3, 7), 9), ((3, 19), 7), ((3, 7, 19), 4), ((3, 7, 43), 3)):
        F, _ = forced_box(T, E)
        k = prod(T)
        for tau in product(range(E + 1), repeat=len(T)):
            a = 2 ** len(T) * prod(p**e for p, e in zip(T, tau))
            pre = preimages(a)
            assert bool(F[tau]) == (bool(pre) and all(n % k == 0 for n in pre)), (T, tau)
    F, _ = forced_box((3, 7), 15)
    assert F[15, 15]                                                 # check 4 of test_erdos51.py
    F, _ = forced_box((3, 19), 4)
    assert F[4, 2]                                                   # 116964 = 2^2 * 3^4 * 19^2 forces 57
    print("self-test passed: the criterion agrees with brute-force fibres on four boxes")


def has_preimage_avoiding(a, p):
    """Is there n with phi(n) = a and p not dividing n?  Depth-first; stops at the first one."""
    from sympy import divisors
    cand = sorted((d + 1 for d in divisors(a) if d + 1 != p and isprime(d + 1)), reverse=True)
    dead = set()

    def rec(m, i):
        if m == 1:
            return True
        if (m, i) in dead:
            return False
        for j in range(i, len(cand)):
            q = cand[j]
            if m % (q - 1):
                continue
            mm = m // (q - 1)
            while True:
                if rec(mm, j + 1):
                    return True
                if mm % q:
                    break
                mm //= q
        dead.add((m, i))
        return False

    return rec(a, 0)


def report(T, E, show=60):
    F, V = forced_box(T, E)
    hits = [tuple(int(x) for x in t) for t in np.argwhere(F)]
    npr = [int(V[t].sum()) for t in range(1, len(T) + 1)]
    print(f"T = {T}, exponents <= {E}: primes by 2-type {npr}; forced at {len(hits)} of {(E + 1) ** len(T)} points")
    if hits:
        print("  ", [h for h in hits if max(h) <= show], f"(those with exponents <= {show})")
    return F, V


def model(F, V, E):
    """Poisson model for T = {3, 7}: independent primes with probability kappa / log."""
    from math import log
    v, w = np.arange(E + 1)[:, None], np.arange(E + 1)[None, :]
    ln1 = log(2) + v * log(3) + w * log(7)
    k1, k2 = V[1].sum() / (1 / ln1).sum(), V[2].sum() / (1 / (ln1 + log(2))).sum()
    p1, p2 = np.minimum(1, k1 / ln1), np.minimum(1, k2 / (ln1 + log(2)))
    p1[0, 0] = p1[1, 0] = 0
    pred = np.zeros((E + 1, E + 1))
    for Y in range(3, E + 1):
        for Z in range(1, E + 1):
            sub = p1[: Y + 1, : Z + 1]
            lam = (p1[: Y + 1, Z].sum(), p1[Y - 1, : Z + 1].sum(), 0.5 * (sub * sub[::-1, ::-1]).sum(), p2[Y, Z])
            pred[Y, Z] = np.exp(-sum(lam))
            if Y == Z and Y in (100, 200):
                print(f"  lambda at ({Y},{Z}): row {lam[0]:.2f} + column {lam[1]:.2f} + pairs {lam[2]:.2f} + (a+1 prime) {lam[3]:.3f}")
    print(f"  fitted kappa = {k1:.2f} (primes 2*3^v*7^w+1), {k2:.2f} (primes 4*3^v*7^w+1)")
    for B in (50, 100, 150, 200):
        if B <= E:
            print(f"  box of side {B}: forced {int(F[: B + 1, : B + 1].sum())}, model {pred[: B + 1, : B + 1].sum():.1f}")


if __name__ == "__main__":
    if len(sys.argv) == 3:
        report(tuple(int(x) for x in sys.argv[1].split(",")), int(sys.argv[2]))
        sys.exit()
    selftest()
    print("1. T = {3, 7}: totients 4 * 3^Y * 7^Z")
    F, V = report((3, 7), 200)
    assert int(F.sum()) == 144 and F[15, 15] and not F[:15, :].any() and not F[:, :15].any()
    cols = np.bincount(np.argwhere(F)[:, 0])
    print(f"   most frequent Y: {int(cols.argmax())} ({int(cols.max())} times); column {int(cols.argmax()) - 1} has "
          f"{int(V[1][int(cols.argmax()) - 1, :].sum())} primes")
    model(F, V, 200)
    print("2. three primes, totients 8 * p1^X * p2^Y * p3^Z")
    for T, E in (((3, 7, 19), 24), ((3, 7, 43), 24), ((3, 7, 127), 20), ((3, 19, 163), 20), ((3, 7, 379), 16), ((3, 19, 487), 16)):
        F3, V3 = report(T, E)
        assert not F3.any()
        if T == (3, 7, 19):
            c3 = conv(conv(V3[1], V3[1]), V3[1]) - 3 * conv(dilate(V3[1], 2), V3[1]) + 2 * dilate(V3[1], 3)
            print("   competing preimages q1*q2*q3 at (t,t,t), t = 4, 6, 8, 12, 16, 24:",
                  [int(c3[t, t, t]) // 6 for t in (4, 6, 8, 12, 16, 24)])
            alt = (c3 // 6 + conv(V3[2], V3[1]) + V3[3])[3:, 1:, 1:]
            print(f"   points with X >= 3, Y, Z >= 1 and no preimage q1*q2*q3, q1*q2 or q1: {int((alt == 0).sum())} of {alt.size}")
    print("3. T = {3, 11, 17}: totients 2^6 * 5 * 3^X * 11^Y * 17^Z, X <= 12, Y, Z <= 6 (depth-first search)")
    assert not has_preimage_avoiding(4 * 21**15, 3) and not has_preimage_avoiding(4 * 21**15, 7)
    assert not any(has_preimage_avoiding(103240, p) for p in (11, 59, 179))
    count = {}
    for X, Y, Z in product(range(13), range(7), range(7)):
        a = 2**6 * 5 * 3**X * 11**Y * 17**Z
        key = tuple(p for p in (3, 11, 17) if not has_preimage_avoiding(a, p))
        count[key] = count.get(key, 0) + 1
    assert all(len(k) <= 1 for k in count)
    print("   forced subsets and their frequencies:", count)
    print("all checks passed")
