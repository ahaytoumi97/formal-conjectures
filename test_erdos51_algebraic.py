"""Erdős Problem 51, Track 2: sets of primes blocked by algebraic identities alone.

For a finite set D of odd primes and G in D with |G| >= 2 put N_G = prod_{d in G} (d - 1).  Call
G *binomially blocked* if N_G = X^k with k odd, k >= 3, X >= 2, or N_G = 4 Y^4 with Y >= 2.  Then
1 + N_G is composite: X + 1 divides X^k + 1, and 4Y^4 + 1 = (2Y^2 + 2Y + 1)(2Y^2 - 2Y + 1).  By
Capelli's theorem these are exactly the cases in which c T^n + 1 is reducible over Q (c = N_G,
specialised).  Call D *algebraically merge-free* (AMF) if every G with |G| >= 2 is binomially
blocked.  The Fermat primes {3, 5, 17, 257, 65537} are AMF with rho = 2 - 2^-31.

Main computation (mode `bound`): for each possible least element d0 <= M, every other element e
has b = e - 1 in L(a0) = {X^k / a0} u {4 Y^4 / a0}, a0 = d0 - 1, because the pair {d0, e} must be
blocked.  We list L(a0) n (a0, B] with b + 1 prime, find the AMF cliques exactly, and bound the
elements above B by an explicit tail sum.  For d0 > M an analytic bound applies.  The result is
an upper bound for rho over all AMF sets.

Rigour.  The tail sums are rigorous upper bounds (no primality used, all b in L(a0) counted).
Primality of b + 1 is decided by sympy.isprime; a composite b + 1 wrongly called prime only adds
candidates, which can only raise the bound, and a prime wrongly called composite cannot happen
(BPSW never rejects a prime).  Exact rational arithmetic is used for rho of cliques; the tail
factor exp(T) is computed in floating point with a relative safety margin of 1e-12.

Modes
  bound [M] [B]       the upper bound described above (defaults M = 2000, B = 10^12)
  graph X             the AMF graph on odd primes <= X (pairs), its largest cliques
  pairs d             the blocked partners of a prime d up to 10^12
"""
import math
import sys
from fractions import Fraction
from functools import lru_cache

from sympy import factorint, isprime, primerange


def vec(n):
    return dict(factorint(n))


def add(u, v):
    w = dict(u)
    for p, e in v.items():
        w[p] = w.get(p, 0) + e
    return w


def blocked_vec(v):
    """Is the number with exponent vector v (and > 4) binomially blocked?"""
    g = 0
    for e in v.values():
        g = math.gcd(g, e)
    # odd prime factor of g -> X^k with k odd >= 3
    h = g
    while h % 2 == 0 and h > 0:
        h //= 2
    if h > 1:
        return True
    # 4 Y^4: v_2 = 2 (mod 4), odd exponents = 0 (mod 4), and the number exceeds 4
    if v.get(2, 0) % 4 != 2:
        return False
    if any(e % 4 for p, e in v.items() if p != 2):
        return False
    n_is_4 = v.get(2, 0) == 2 and all(e == 0 for p, e in v.items() if p != 2)
    return not n_is_4


def blocked(n):
    return n > 4 and blocked_vec(vec(n))


def rk(v, k):
    """Least X with a | X^k, for a with exponent vector v."""
    return math.prod(p ** (-(-e // k)) for p, e in v.items())


def s4(v):
    """Least Y with a | 4 Y^4."""
    out = 1
    for p, e in v.items():
        need = max(e - 2, 0) if p == 2 else e
        out *= p ** (-(-need // 4))
    return out


def partners(a0, lo, hi):
    """The b in L(a0) with lo < b <= hi (any b, primality not checked), as a sorted list."""
    v = vec(a0)
    out = set()
    k = 3
    while 2 ** k <= a0 * hi:
        r = rk(v, k)
        t = 1
        while True:
            X = r * t
            Xk = X ** k
            if Xk > a0 * hi:
                break
            b = Xk // a0  # a0 divides r^k
            if b > lo:
                out.add(b)
            t += 1
        k += 2
    s = s4(v)
    t = 1 if s >= 2 else 2  # Y >= 2
    while True:
        Y = s * t
        N = 4 * Y ** 4
        if N > a0 * hi:
            break
        if N % a0 == 0:
            b = N // a0
            if b > lo:
                out.add(b)
        t += 1
    return sorted(out)


def tail(a0, B):
    """Rigorous upper bound for sum 1/b over b in L(a0) with b > B."""
    v = vec(a0)
    total = 0.0
    k = 3
    rad = math.prod(v)
    while True:
        r = rk(v, k)
        # smallest t with (r t)^k > a0 B
        t0 = max(1, int(((a0 * B) ** (1.0 / k)) / r) - 2)
        while t0 > 1 and (r * (t0 - 1)) ** k > a0 * B:
            t0 -= 1
        while (r * t0) ** k <= a0 * B:
            t0 += 1
        # sum_{t >= t0} a0 / (r t)^k <= a0 r^-k (t0^-k + t0^(1-k)/(k-1))
        term = a0 / r ** k * (t0 ** -k + t0 ** (1 - k) / (k - 1))
        total += term
        if r == rad and t0 == 1 and k > 8:
            # remaining odd k' > k: each term <= a0 rad^-k' * (1 + 1/(k'-1)) <= 2 a0 rad^-k'
            total += 2 * a0 * rad ** -(k + 2) / (1 - rad ** -2.0)
            break
        k += 2
    s = s4(v)
    t0 = 1
    while 4 * (s * t0) ** 4 <= a0 * B:
        t0 += 1
    total += a0 / (4 * s ** 4) * (t0 ** -4 + t0 ** -3 / 3)
    return total


def amf(ws):
    """Are all groups of size >= 2 of the vectors ws binomially blocked?  (ws: list of vectors.)"""
    n = len(ws)
    for mask in range(1, 1 << n):
        if mask & (mask - 1) == 0:
            continue
        v = {}
        for i in range(n):
            if mask >> i & 1:
                v = add(v, ws[i])
        if not blocked_vec(v):
            return False
    return True


def best_clique(d0, B):
    """Largest rho over AMF sets with least element d0 and all elements <= B + 1.  Returns
    (rho as Fraction, the set, the number of candidates)."""
    a0 = d0 - 1
    cand = [b for b in partners(a0, a0, B) if isprime(b + 1)]
    cv = {b: vec(b) for b in cand}
    v0 = vec(a0)
    # pair graph among candidates
    adj = {b: set() for b in cand}
    for i, b in enumerate(cand):
        for c in cand[i + 1:]:
            if blocked_vec(add(cv[b], cv[c])):
                adj[b].add(c)
                adj[c].add(b)
    best = [Fraction(d0, a0), [d0]]

    def grow(chosen, ws, r, pool):
        if r > best[0]:
            best[0], best[1] = r, [d0] + [b + 1 for b in chosen]
        # bound: r * prod over pool
        ub = r
        for b in pool:
            ub *= Fraction(b + 1, b)
        if ub <= best[0]:
            return
        for i, b in enumerate(pool):
            nws = ws + [cv[b]]
            if not amf(nws):
                continue
            grow(chosen + [b], nws, r * Fraction(b + 1, b),
                 [c for c in pool[i + 1:] if c in adj[b]])

    grow([], [v0], Fraction(d0, a0), cand)
    return best[0], best[1], len(cand)


def mode_bound(args):
    M = int(float(args[0])) if args else 2000
    B_small = int(float(args[1])) if len(args) > 1 else 10 ** 12
    worst = (0.0, None)
    for d0 in primerange(3, M + 1):
        a0 = d0 - 1
        B = B_small if d0 <= 20 else (10 ** 9 if d0 <= 200 else 10 ** 6)
        cand = [b for b in partners(a0, a0, B) if isprime(b + 1)]
        T = tail(a0, B)
        S = sum(1.0 / b for b in cand)
        tb = (1 + 1 / a0) * math.exp(S + T) * (1 + 1e-12)
        if tb < 1.99:
            ub, how = tb, 'trivial'
        else:
            r, Sset, nc = best_clique(d0, B)
            ub, how = float(r) * math.exp(T) * (1 + 1e-12), f'clique {Sset}'
        if ub > worst[0]:
            worst = (ub, d0)
        if d0 < 40 or ub > 1.9:
            print(f'd0={d0:5d} B={B:.0e} candidates={len(cand):4d} tail={T:.3e} '
                  f'bound={ub:.12f} ({how})', flush=True)
    print(f'largest bound for least element <= {M}: {worst[0]:.12f} at d0 = {worst[1]}')
    print(f'least element > {M}: rho <= {analytic_bound(M):.6f} (analytic, decreasing in M)')


def V(a):
    """A decreasing majorant of sum_{b in L(a), b > a} 1/b valid for every integer a >= 16.
    For the k-th powers X = r t, let t0 be the least t with (r t)^k > a^2, that is b > a. Then
    sum_{t >= t0} a/(r t)^k <= a/(r t0)^k + a r^(-k) t0^(1-k)/(k-1) < 1/a + a^(2/k-1)/(k-1),
    because (r t0)^(k-1) > a^(2(k-1)/k) and r >= 1. In detail:
    k-th powers with 2^k <= a^2: each <= 1/a + a^(2/k-1)/(k-1); k = 3 gives a^(-1/3)/2 and
    5 <= k <= 2 log2 a give at most a^(-3/5) ln(2 log2 a) in total, plus (log2 a)/a for the
    1/a terms; k-th powers with 2^k > a^2: at most 8/(3a); 4Y^4: at most 1/a + 2^(3/2)/12 a^(-1/2).
    Each of the four terms of V decreases for a >= 4."""
    L = math.log2(a)
    return ((L + 8 / 3 + 1) / a + 2 ** 1.5 / 12 * a ** -0.5 + 0.5 * a ** (-1 / 3)
            + a ** -0.6 * math.log(2 * L))


def analytic_bound(M):
    """sup over a0 >= M of (1 + 1/a0) exp(V(a0)) = its value at a0 = M (V is decreasing)."""
    return (1 + 1 / M) * math.exp(V(M))


def mode_graph(args):
    X = int(float(args[0]))
    ps = list(primerange(3, X + 1))
    vs = {p: vec(p - 1) for p in ps}
    edges = 0
    adj = {p: [] for p in ps}
    for i, p in enumerate(ps):
        for q in ps[i + 1:]:
            if blocked_vec(add(vs[p], vs[q])):
                adj[p].append(q)
                adj[q].append(p)
                edges += 1
    print(f'{len(ps)} odd primes <= {X}, {edges} blocked pairs')
    deg = sorted(ps, key=lambda p: -len(adj[p]))[:10]
    for p in deg:
        print(f'  {p}: {len(adj[p])} partners, first {adj[p][:8]}')


def mode_pairs(args):
    d = int(args[0])
    a0 = d - 1
    cand = [b + 1 for b in partners(a0, 0, 10 ** 12) if isprime(b + 1)]
    print(f'{d}: {len(cand)} blocked partners e <= 10^12: {cand[:40]}')


if __name__ == '__main__':
    modes = {'bound': mode_bound, 'graph': mode_graph, 'pairs': mode_pairs}
    if len(sys.argv) < 2 or sys.argv[1] not in modes:
        print(__doc__)
        sys.exit(1)
    modes[sys.argv[1]](sys.argv[2:])
