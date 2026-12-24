#!/usr/bin/env python3
"""Erdos Problem 51: typical behaviour of R(a) = n_a / a over the totients a <= X.

n_a is the least n with phi(n) = a, so R(a) = n_a/phi(n_a) = rho(n_a) with rho(n) = n/phi(n).

This script is the Python side of the "typical behaviour" sprint.

  python3 test_erdos51_typical.py claims
      Exact checks of every number quoted in erdos51_typical.tex that does not need a sieve:
      preimage sets (by an independent inverse-totient enumeration), the forced divisor 514
      of 2^16*257, the constant 1.1431 in the bound rho(n) < 1.1431, and the bound exp(3/P).
  python3 test_erdos51_typical.py independent [X]
      Recomputes n_a and A(a) for all a <= X (default 10^6) with numpy, by a different
      program from the C sieve, and compares with the C dump; also checks every a <= 10^5
      against a third method (inverse-totient enumeration).  Needs the dump files
      written by test_erdos51_typical.c (see 'run').
  python3 test_erdos51_typical.py deep
      Numpy check that 2^16*257 = 16842752 is the least totient without an odd preimage
      (sieves phi up to the Rosser-Schoenfeld bound for X = 16842752; about 1.5 GB, 1 min).
  python3 test_erdos51_typical.py run
      Builds and runs the C programs (sieve to 1.25*10^8, windows at 10^9..10^14) and prints
      the tables of the note.  Takes about 15 minutes on 9 cores.
  python3 test_erdos51_typical.py tables DIR
      Prints the tables from existing outputs in DIR (sieve output and window files).
  python3 test_erdos51_typical.py structure DIR
      Proposition 6.1 of the note: every totient with R >= 2 in DIR (sieve list and windows) is
      2^(16+j)*257 or has least preimage 255k with a = 128 phi(k); classifies the window cases
      by the multiplier d; checks the window maxima and the values of L_0(x).

Every claim checked here is an assertion: the script stops at the first failure.
"""
import math
import os
import re
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------------------
# exact arithmetic helpers (independent of the C programs)
# ---------------------------------------------------------------------------------------
SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n):
    """Deterministic Miller-Rabin with the first 12 prime bases; correct for n < 3.18e23
    (Sorenson and Webster, Math. Comp. 86 (2017))."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_PRIMES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factorize(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)


def phi(n):
    r = n
    for p in factorize(n):
        r -= r // p
    return r


def rho(n):
    return Fraction(n, phi(n))


def inverse_phi(a):
    """All n with phi(n) = a, by recursion over the possible prime factors, largest first."""
    if a < 1:
        return []
    primes = [d + 1 for d in divisors(a) if is_prime(d + 1)]  # ascending, includes 2
    out = []

    def rec(m, j, cur):
        if m == 1:
            out.append(cur)
        for i in range(j - 1, -1, -1):
            p = primes[i]
            if m % (p - 1):
                continue
            m1, c = m // (p - 1), cur * p
            while True:
                rec(m1, i, c)
                if m1 % p:
                    break
                m1 //= p
                c *= p

    rec(a, len(primes), 1)
    return sorted(out)


def R(a):
    pre = inverse_phi(a)
    assert pre, f"{a} is not a totient"
    return Fraction(pre[0], a), pre


# ---------------------------------------------------------------------------------------
# claims quoted in the note
# ---------------------------------------------------------------------------------------
def check_claims():
    print("== exact claims ==")
    # small values used as multipliers d and their least preimages
    # (least preimage) for the peaks of Table 4 and the multipliers of Proposition 6.1
    table = {1: 1, 2: 3, 4: 5, 6: 7, 8: 15, 10: 11, 12: 13, 16: 17, 18: 19,
             128: 255, 5888: 11985, 10496: 21165, 17408: 34935, 32768: 65535}
    for d, n in table.items():
        rr, pre = R(d)
        assert pre[0] == n and rr == Fraction(n, d), (d, pre, rr)
        print(f"R({d}) = {rr} = {float(rr):.9f}, {len(pre)} preimages, least {n}")
    assert inverse_phi(1) == [1, 2] and inverse_phi(2) == [3, 4, 6]
    assert len(inverse_phi(5888)) == 9 and factorize(11985) == {3: 1, 5: 1, 17: 1, 47: 1}
    assert Fraction(34935, 17408) == Fraction(2055, 1024)

    # the first totient without an odd preimage, and its forced divisor 514 = 2*257
    d0 = 2 ** 16 * 257
    assert d0 == 16842752
    pre = inverse_phi(d0)
    assert all(phi(n) == d0 for n in pre)
    assert all(n % 2 == 0 for n in pre), "an odd preimage exists"
    assert all(n % 514 == 0 for n in pre), "514 does not divide every preimage"
    g = 0
    for n in pre:
        g = math.gcd(g, n)
    assert g == 514 * 256 or g % 514 == 0
    assert pre[0] == 2 ** 9 * 257 ** 2
    assert Fraction(pre[0], d0) == Fraction(257, 128) == rho(514)
    print(f"phi^-1(2^16*257) has {len(pre)} elements, gcd {g} = {factorize(g)}, all divisible by 514;"
          f" least {pre[0]} = 2^9*257^2, R = 257/128 = {257/128}")

    # 2^32 has no odd preimage (F_5 = 2^32+1 is divisible by 641); its least preimage is 2^33
    assert (2 ** 32 + 1) % 641 == 0
    pre = inverse_phi(2 ** 32)
    assert all(n % 2 == 0 for n in pre) and pre[0] == 2 ** 33
    print(f"phi^-1(2^32): {len(pre)} preimages, all even, least 2^33, R = 2")

    # the largest R(a) for a <= 1.25e8 (from the sieve) and the first R > 2
    for a, n in [(5888, 11985), (2037248, 4158795)]:
        rr, pre = R(a)
        assert pre[0] == n, (a, pre[:3])
        print(f"R({a}) = {n}/{a} = {float(rr):.9f}; least preimage {factorize(n)}; {len(pre)} preimages")
    assert factorize(2037248) == {2: 9, 23: 1, 173: 1}
    assert factorize(4158795) == {3: 1, 5: 1, 17: 1, 47: 1, 347: 1}

    # Lemma 4.2: every n in Ford's set B has rho(n) <= exp(2.44/P), and rho(n) < 1.1431 if P = 17
    check_ford_rho_constant()
    print("all exact claims hold")


def c_k(k):
    """c_k = a_1 + ... + a_k with a_n = (n+1)log(n+1) - n log n - 1, i.e. (k+1)log(k+1) - k."""
    return (k + 1) * math.log(k + 1) - k


def check_ford_rho_constant():
    """Lemma 4.2 of the note.  For n = p_0 ... p_L in Ford's set B (primes p_0 > ... > p_L, L >= 4):
         p_L >= P = max(d+2, 17),  p_(L-1) > p_L,
         log log p_j >= c_(L-j) log log p_L   (1 <= j <= L-2)   [Lemma 4.1, from (I_j) and xi_j < 1],
         p_0 > p_1 >= p_(L-3).
    The note proves sum 1/(p-1) <= 2.44/P analytically; here we check each numerical constant of that
    proof, then the sharper bound for P = 17, then the sum directly for many P."""
    # a_n > 0 and c_k telescopes
    for k in range(1, 50):
        s = sum((n + 1) * math.log(n + 1) - n * math.log(n) - 1 for n in range(1, k + 1))
        assert abs(s - c_k(k)) < 1e-9
    assert all((k + 1) * math.log(k + 1) >= 2 * k for k in (4, 5, 6)) and math.log(8) >= 2
    assert all(c_k(k) >= k for k in range(4, 10000))           # used for the terms with k >= 4
    assert c_k(2) - 1 > 0.2958 and c_k(3) - 1 > 1.545
    lam = math.log(17)
    assert lam > 2.833
    # the constants of the analytic proof (each with lambda >= 2.833, P >= 17)
    assert 2.833 ** 0.2958 >= 1.36 and 17 ** 0.36 >= 2.77 and 0.07 * 17 >= 1
    assert 2.833 ** 1.545 >= 4.9 and 2 * 17 ** -3.9 <= 4e-5
    assert all(2.833 ** (k - 1) >= 22 * (k - 3) for k in range(4, 200))
    assert 3 * 17.0 ** -21 <= 1e-25
    total = 17 / 16 + 1 + 1 / 2.7 + 4e-5 + 1e-25 + 4e-5
    assert total < 2.44, total
    # P = 17: lower bounds for p_(L-2), p_(L-3)
    ll17 = math.log(lam)
    b2 = math.exp(math.exp(c_k(2) * ll17))                      # 47.25...
    assert 47 < b2 < 53
    b3 = math.exp(math.exp(c_k(3) * ll17))
    assert b3 > 1.414e6
    # terms with 1 <= i <= L-4: by the general case they add up to at most 3 P^-22, and at P = 17
    # this is at most 1e-25/17 < 1e-26 (exact rational check)
    tail = 3 * Fraction(1, 17 ** 22)
    assert tail <= Fraction(1, 17 * 10 ** 25) < Fraction(1, 10 ** 26)
    main = Fraction(17, 16) * Fraction(19, 18) * Fraction(53, 52)
    assert main == Fraction(17119, 14976)
    rest = 2 / (1.414e6 - 1) + 1e-26                            # p_(L-3) and p_0, plus the tail
    assert rest <= 1.42e-6
    bound = float(main) * math.exp(1.42e-6)
    assert bound <= 1.1430973 < 1.1431, bound
    print(f"Ford's B: p_(L-2) >= {b2:.3f} so >= 53; p_(L-3) >= {b3:.4e};"
          f" rho(n) <= (17/16)(19/18)(53/52) exp(1.42e-6) = {bound:.7f} < 1.1431")
    # direct check of the sum for many P (independent of the rounded constants above)
    for P in list(range(17, 5000)) + [10 ** k for k in range(4, 40)]:
        lP = math.log(P)
        q2 = math.exp(lP ** c_k(2))
        q3_inv = math.exp(-min(700.0, lP ** c_k(3)))               # 1/q3, underflow-safe
        t = 1 / (P - 1) + 1 / P + 1 / (q2 - 1) + 4 * q3_inv + 3 * math.exp(-22 * lP)
        assert t <= 2.44 / P, (P, t, 2.44 / P)
    print("for every P = max(d+2,17) checked: sum 1/(p-1) <= 2.44/P, so rho(n) <= exp(2.44/P)")


# ---------------------------------------------------------------------------------------
# independent recomputation of the sieve
# ---------------------------------------------------------------------------------------
def rs_bound(X):
    """Least B with B/f(B) >= X for the Rosser-Schoenfeld f (same role as in the C sieve)."""
    g = 0.5772156649015329
    f = lambda n: math.exp(g) * math.log(math.log(n)) + 2.50637 / math.log(math.log(n))
    B = 6.0 * X
    for _ in range(100):
        B = X * f(B)
    B = int(B * 1.0001) + 100
    assert B / f(B) >= X
    return B


def numpy_least(X):
    import numpy as np
    B = rs_bound(X)
    ph = np.arange(B + 1, dtype=np.int64)
    sieve = np.ones(B + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(B ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    for p in np.nonzero(sieve)[0]:
        ph[p::p] -= ph[p::p] // p
    vals = ph[1:]
    ns = np.arange(1, B + 1, dtype=np.int64)
    keep = vals <= X
    vals, ns = vals[keep], ns[keep]
    count = np.bincount(vals, minlength=X + 1)
    least = np.zeros(X + 1, dtype=np.int64)
    # ns is increasing, so the first occurrence of each value is its least preimage
    uniq, first = np.unique(vals, return_index=True)
    least[uniq] = ns[first]
    odd = np.zeros(X + 1, dtype=bool)
    odd[vals[ns % 2 == 1]] = True
    return least, count, odd


def check_independent(X=10 ** 6, dump_prefix=None):
    import numpy as np
    dump_prefix = dump_prefix or os.path.join(HERE, "erdos51_typical_dump")
    least_c = np.fromfile(dump_prefix + "_least.u32", dtype=np.uint32).astype(np.int64)
    count_c = np.fromfile(dump_prefix + "_count.u16", dtype=np.uint16).astype(np.int64)
    X = min(X, len(least_c) - 1)
    least, count, odd = numpy_least(X)
    assert np.array_equal(least[1:X + 1], least_c[1:X + 1]), "least preimages differ"
    assert np.array_equal(np.minimum(count[1:X + 1], 65535), count_c[1:X + 1]), "multiplicities differ"
    tot = np.nonzero(least[1:X + 1])[0] + 1
    V = len(tot)
    Rv = least[tot] / tot
    print(f"numpy sieve agrees with the C sieve for all a <= {X}: V = {V}, #R>=2 = {int((Rv >= 2).sum())},"
          f" #no odd preimage = {int(V - odd[tot].sum())}")
    if X == 10 ** 6:
        assert V == 180184                      # Ford, Table 1
        kc = np.bincount(count[tot], minlength=9)
        ratios = [kc[k] / V for k in range(2, 8)]
        ford = [0.380727, 0.140673, 0.098988, 0.042545, 0.062730, 0.020790]
        for k, (r, f) in enumerate(zip(ratios, ford), start=2):
            flag = "" if abs(r - f) < 5e-7 else f"   <-- Ford's Table 1 has {f}"
            print(f"  V_{k}/V = {r:.6f}{flag}")
        assert abs(ratios[2] - 0.098999) < 5e-7 and kc[4] == 17838
    # third method on a <= 10^5: inverse-totient enumeration, preimage by preimage
    lim = min(X, 10 ** 5)
    bad = 0
    for a in range(1, lim + 1):
        pre = inverse_phi(a) if (a == 1 or a % 2 == 0) else []
        n = pre[0] if pre else 0
        if n != least[a] or len(pre) != count[a]:
            bad += 1
    assert bad == 0, bad
    print(f"inverse-totient enumeration agrees for all a <= {lim} (least preimage and multiplicity)")


def check_deep():
    """The least totient with no odd preimage is 2^16*257."""
    import numpy as np
    X = 2 ** 16 * 257
    B = rs_bound(X)
    ph = np.arange(B + 1, dtype=np.int64)
    sieve = np.ones(int(B ** 0.5) + 2, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(len(sieve) ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    rem = np.arange(B + 1, dtype=np.int64)
    for p in np.nonzero(sieve)[0]:
        ph[p::p] -= ph[p::p] // p
        sl = rem[p::p]
        while True:
            m = sl % p == 0
            if not m.any():
                break
            sl[m] //= p
        rem[p::p] = sl
    big = rem > 1
    ph[big] -= ph[big] // rem[big]
    vals = ph[1:]
    ns = np.arange(1, B + 1)
    tot = np.zeros(X + 1, dtype=bool)
    hasodd = np.zeros(X + 1, dtype=bool)
    k = vals <= X
    tot[vals[k]] = True
    ko = k & (ns % 2 == 1)
    hasodd[vals[ko]] = True
    missing = np.nonzero(tot & ~hasodd)[0]
    assert len(missing) >= 1 and missing[0] == X, missing[:5]
    assert phi(10 ** 6 + 1) == ph[10 ** 6 + 1]
    print(f"numpy: every totient below {X} has an odd preimage; {X} = 2^16*257 has none")


# ---------------------------------------------------------------------------------------
# running the C programs and printing the tables
# ---------------------------------------------------------------------------------------
def build(src, out):
    subprocess.run(["cc", "-O3", "-march=native", "-o", out, os.path.join(HERE, src), "-lm"], check=True)


def parse_sieve(path):
    blocks, cur = {}, None
    hist = {}
    for line in open(path):
        m = re.match(r"== X = (\d+) ==", line)
        if m:
            cur = int(m.group(1))
            blocks[cur] = {}
            continue
        if line.startswith("H "):
            _, b, c = line.split()
            hist[int(b)] = int(c)
            continue
        if cur is None:
            continue
        b = blocks[cur]
        for key, pat in [("V", r"V\(X\) = (\d+)"), ("noodd", r"without one: (\d+)"),
                         ("ge2", r"with R >= 2: (\d+)"), ("lt1.01", r"frac R < 1.01 = ([\d.]+)"),
                         ("lt1.1", r"frac R < 1.10 = ([\d.]+)"), ("lt1.5", r"frac R < 1.50 = ([\d.]+)"),
                         ("mean", r"mean R = ([\d.]+)"), ("max", r"max R = ([\d.]+) at a = (\d+)")]:
            m = re.search(pat, line)
            if m:
                b[key] = m.groups() if key == "max" else m.group(1)
        m = re.search(r"quantiles:(.*)", line)
        if m:
            b["q"] = dict(re.findall(r"q([\d.]+)=([\d.]+)", m.group(1)))
    return blocks, hist


def print_tables(d):
    sieve_out = os.path.join(d, "sieve_1.25e8.txt")
    blocks, hist = parse_sieve(sieve_out)
    print("\nTable 1: all totients a <= X (exact)")
    print(f"{'X':>11} {'V(X)':>10} {'#R>=2':>6} {'#no odd':>7} {'R<1.01':>7} {'R<1.1':>7} {'R<1.5':>7}"
          f" {'median':>9} {'q0.9':>8} {'q0.99':>8} {'max R':>12}")
    for X, b in blocks.items():
        q = b["q"]
        print(f"{X:>11} {b['V']:>10} {b['ge2']:>6} {b['noodd']:>7} {float(b['lt1.01']):7.4f} {float(b['lt1.1']):7.4f}"
              f" {float(b['lt1.5']):7.4f} {float(q['0.500']):9.6f} {float(q['0.900']):8.5f} {float(q['0.990']):8.5f}"
              f" {float(b['max'][0]):12.9f}")
    # atoms of the histogram (bins of 1/1000)
    V = sum(hist.values())
    print(f"\nLargest histogram bins of width 1/1000 (a <= 1.25e8, V = {V}):")
    for b, c in sorted(hist.items(), key=lambda t: -t[1])[:12]:
        print(f"  [{1 + b / 1000:.3f}, {1 + (b + 1) / 1000:.3f}): {c / V:.4f}")
    # windows
    files = sorted(f for f in os.listdir(os.path.join(d, "windows")) if f.startswith("w_"))
    if not files:
        return
    agg = {}
    for f in files:
        H = int(f.split("_")[1])
        txt = open(os.path.join(d, "windows", f)).read()
        m = re.search(r"COUNTS (.*)", txt)
        cnts = dict(kv.split("=") for kv in m.group(1).split())
        h = agg.setdefault(H, {"counts": {}, "hist": {}, "ge2": [], "W": 0})
        for k, v in cnts.items():
            h["counts"][k] = h["counts"].get(k, 0) + float(v)
        for b, c in re.findall(r"^H (\d+) (\d+)$", txt, re.M):
            h["hist"][int(b)] = h["hist"].get(int(b), 0) + int(c)
        h["ge2"] += re.findall(r"^R>=2: (.*)$", txt, re.M)
        h["W"] += 5000000
    print("\nTable 2: exact windows [H, H + W) (W = 4*10^7)")
    print(f"{'H':>8} {'totients':>9} {'#R>=2':>6} {'#R>2.01':>7} {'#no odd':>7} {'R<1.01':>7} {'R<1.1':>7}"
          f" {'R<1.5':>7} {'median':>9} {'mean':>8}")
    for H in sorted(agg):
        c, hh = agg[H]["counts"], agg[H]["hist"]
        V = c["V"]
        tot, med = 0, None
        for b in sorted(hh):
            tot += hh[b]
            if med is None and tot >= V / 2:
                med = 1 + (b + 0.5) / 10000
        print(f"{'10^%d' % round(math.log10(H)):>8} {int(V):>9} {int(V - c['lt2']):>6} {int(c['gt2.01']):>7}"
              f" {int(V - c['hasodd']):>7} {c['lt1.01'] / V:7.4f} {c['lt1.1'] / V:7.4f} {c['lt1.5'] / V:7.4f}"
              f" {med:9.5f} {c['sumR'] / V:8.5f}")


def check_structure(d):
    """Proposition 6.1: the totients with R(a) >= 2 found by the sieve (a <= 1.25e8) and in the windows."""
    sieve_cases = [tuple(map(int, l.split()[:2])) for l in open(os.path.join(d, "dump_Rge2.txt"))]
    win, wmax = [], {}
    wdir = os.path.join(d, "windows")
    for f in sorted(os.listdir(wdir)):
        if not f.startswith("w_"):
            continue
        H = int(f.split("_")[1])
        for line in open(os.path.join(wdir, f)):
            if line.startswith("R>=2:"):
                kv = dict(x.split("=") for x in line.split()[1:])
                a, n = int(kv["a"]), int(kv["n_a"])
                win.append((H, a, n))
                if Fraction(n, a) > wmax.get(H, (Fraction(0), 0, 0))[0]:
                    wmax[H] = (Fraction(n, a), a, n)

    def core(a, n):
        if n % 255:
            return None
        k = n // 255
        return k if math.gcd(k, 255) == 1 and 128 * phi(k) == a else None

    # (a) the sieve list
    assert len(sieve_cases) == 169
    even = [(a, n) for a, n in sieve_cases if n % 2 == 0]
    assert even == [(2 ** (16 + j) * 257, 2 ** (9 + j) * 257 ** 2) for j in range(3)], even
    odd = [(a, n) for a, n in sieve_cases if n % 2]
    ks = [core(a, n) for a, n in odd]
    assert len(odd) == 166 and all(ks)
    shapes = [tuple(sorted(factorize(k).values())) for k in ks]   # exponents, not just omega(k)
    assert shapes.count((1,)) == 3 and shapes.count((2,)) == 1 and shapes.count((1, 1)) == 162
    assert sorted(k for k, sh in zip(ks, shapes) if sh != (1, 1)) == [47, 83, 137, 47 ** 2]
    assert [a for (a, n), k in zip(odd, ks) if k == 47 ** 2] == [276736]
    print("sieve: 169 totients a <= 1.25e8 with R >= 2: 3 are 2^(16+j)*257, 166 have n_a = 255k,"
          " a = 128 phi(k) (k = 47, 83, 137: 3; k = 47^2: 1; k = pq with p != q: 162)")
    # (b) the windows
    assert len(win) == 233
    mult = {5888: 11985, 10496: 21165, 17408: 34935, 32768: 65535}
    cls = {}
    for H, a, n in win:
        assert n % 2 and core(a, n)
        hit = [dd for dd, nd in mult.items()
               if a % dd == 0 and n % nd == 0 and is_prime(n // nd) and math.gcd(n // nd, nd) == 1
               and a // dd == n // nd - 1]
        assert len(hit) == 1, (H, a, n, hit)
        cls[hit[0]] = cls.get(hit[0], 0) + 1
    assert cls == {5888: 120, 10496: 76, 17408: 34, 32768: 3}, cls
    print(f"windows: 233 totients with R >= 2, all n_a = 255k, a = 128 phi(k); a = d phi(p), n_a = n_d p: {cls}")
    # (c) the window maxima are R(5888) p/(p-1)
    for H in sorted(wmax):
        r, a, n = wmax[H]
        p = n // 11985
        assert n == 11985 * p and a == 5888 * (p - 1) and is_prime(p)
        print(f"  H = {H:.0e}: max R = {float(r):.9f} = R(5888) p/(p-1), p = {p}")
    # L_0(x) = floor(2C(log3 x - log4 x)) = 1 for 10^4 <= x <= 10^212, and 2 at 10^213
    C = 0.81781464640083632231

    def L0(e):
        l3 = math.log(math.log(e * math.log(10)))
        return math.floor(2 * C * (l3 - math.log(l3)))
    # g(t) = 2C(t - log t) is decreasing for t < 1 and increasing for t > 1, so endpoints suffice
    assert L0(4) == 1 and L0(212) == 1 and L0(213) == 2 and 2 * C > 1.6356
    print("L_0(x) = 1 for 10^4 <= x <= 10^212 (minimum 2*beta = 1.6356 at log_3 x = 1; Ford calls beta C); L_0(10^213) = 2")


def run_all(outdir):
    os.makedirs(outdir, exist_ok=True)
    sieve = os.path.join(outdir, "erdos51_typical")
    window = os.path.join(outdir, "erdos51_window")
    build("test_erdos51_typical.c", sieve)
    build("test_erdos51_typical_window.c", window)
    prefix = os.path.join(outdir, "dump")
    with open(os.path.join(outdir, "sieve_1.25e8.txt"), "w") as fo:
        subprocess.run([sieve, "125000000", "1000000", prefix], stdout=fo, check=True)
    check_independent(10 ** 6, prefix)
    wdir = os.path.join(outdir, "windows")
    os.makedirs(wdir, exist_ok=True)
    jobs = []
    for e in range(9, 15):
        for k in range(8):
            A = 10 ** e + k * 5000000
            jobs.append((10 ** e, k, A))
    procs = []
    for H, k, A in jobs:
        while len([p for p in procs if p.poll() is None]) >= 9:
            import time
            time.sleep(1)
        fo = open(os.path.join(wdir, f"w_{H}_{k}.txt"), "w")
        procs.append(subprocess.Popen([window, str(A), "5000000"], stdout=fo))
    for p in procs:
        assert p.wait() == 0
    print_tables(outdir)
    check_structure(outdir)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "claims"
    if cmd == "claims":
        check_claims()
    elif cmd == "independent":
        X = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 6
        pref = sys.argv[3] if len(sys.argv) > 3 else None
        check_independent(X, pref)
    elif cmd == "deep":
        check_deep()
    elif cmd == "run":
        run_all(sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "erdos51_typical_out"))
    elif cmd == "tables":
        print_tables(sys.argv[2])
    elif cmd == "structure":
        check_structure(sys.argv[2])
    else:
        print(__doc__)
