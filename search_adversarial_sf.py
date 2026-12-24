"""Erdős Problem 51: adversarial search for strongly merge-free sets.

A finite set D of odd primes is strongly merge-free if 1 + prod_{d in G} (d - 1) is composite for
every G in D with |G| >= 2.  Then prod D is merge-free, so H_sf(C) needs C >= rho(D), where
rho(D) = prod d / (d - 1).  The record before this search was rho(D*) = 2.0449755486; the search
found D_10 = D9 u {57998597}, with rho(D_10) = 2.0449808154 (erdos51_moves.pdf).

Modes
  exact X [all|mod15] [T]   exact branch and bound (C helper test_erdos51_sfsearch.c), then an
                            independent check of the best set
  verify d1,d2,...          certificates: a factor or a Fermat witness for every composite
                            candidate, a Lucas proof for every prime one
  leastpre d1,d2,...        least preimage of phi(prod D), to see whether prod D gives a lower
                            bound for sup R as well
  extend d1,...,dk LO HI    the primes p = 2 (mod 15) in [LO, HI] with D u {p} strongly
                            merge-free (D must contain 3 and 5 and the rest of D must be
                            2 mod 15; then only groups inside D \\ {3, 5} u {p} need testing).
                            Every verdict carries a proof (see `extension_certified`)
  decay [LO] [HI] [K]       survival of D_k u {p} for k <= K, against a random model with
                            local sieving (see `model_survival`)
  budget d1,...,dk [E1 E2 [N]]
                            expected extensions by primes in each decade 10^E1..10^E2, and
                            the expected gain in log rho, under the same model, averaged over
                            N random points per decade (default 400)
  beam CLASS X [B]          beam search in a residue class: mod15, 3mod4 or 595 (88 mod 595)

Rigour.  Composite verdicts carry a proof (a prime factor, or a Fermat witness base 2).  Prime
verdicts in `verify` and `extend` carry a proof: deterministic below 2^64, else a Lucas
certificate built from the factorisation of q - 1, which is the product of the numbers d - 1.
The modes decay, budget and beam use BPSW (sympy.isprime) for speed; every set they report should
be checked with `verify`.
"""
import itertools
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction

from sympy import factorint, isprime, primerange, divisors

HERE = os.path.dirname(os.path.abspath(__file__))
C_SOURCE = os.path.join(HERE, 'test_erdos51_sfsearch.c')
SMALL = list(primerange(3, 1000))
PRIMORIAL = math.prod(SMALL)
DSTAR = [3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867]
D9 = [3, 5, 17, 47, 347, 1187, 1367, 5387, 378977]
EULER_GAMMA = 0.5772156649015329


def rho(D):
    r = Fraction(1)
    for d in D:
        r *= Fraction(d, d - 1)
    return r


def composite_proof(q):
    """A proof that q is composite, or None."""
    g = math.gcd(q, PRIMORIAL)
    if 1 < g < q or (g == q and not isprime(q)):
        for l in SMALL:
            if q % l == 0 and l < q:
                return ('factor', l)
    if q > 2 and pow(2, q - 1, q) != 1:
        return ('fermat', 2)
    return None


def lucas_proof(q, factors):
    """Lucas (Selfridge) proof that q is prime; factors are the primes dividing q - 1."""
    for r in factors:
        assert (q - 1) % r == 0
        for b in range(2, 1000):
            if pow(b, q - 1, q) != 1:
                return None
            if pow(b, (q - 1) // r, q) != 1:
                break
        else:
            return None
    return True


def groups(D, min_size=2):
    for r in range(min_size, len(D) + 1):
        yield from itertools.combinations(D, r)


def verify(D):
    """Check strong merge-freeness with certificates.  Returns (ok, report)."""
    assert len(set(D)) == len(D)
    for d in D:
        assert d % 2 == 1 and isprime(d), d
    stats = {'factor': 0, 'fermat': 0}
    primes = []
    unknown = []
    for G in groups(D):
        q = math.prod(d - 1 for d in G) + 1
        pf = composite_proof(q)
        if pf:
            stats[pf[0]] += 1
            continue
        fac = set()
        for d in G:
            fac |= set(factorint(d - 1))
        if lucas_proof(q, sorted(fac)):
            primes.append((G, q))
        else:
            unknown.append((G, q))
    return not primes and not unknown, stats, primes, unknown


def least_preimage(a):
    """The least n with phi(n) = a, by dynamic programming over the divisors of a."""
    primes = [d + 1 for d in divisors(a) if isprime(d + 1)]
    best = {1: 1}
    for p in sorted(primes, reverse=True):
        opts = []
        ph, pk = p - 1, p
        while a % ph == 0:
            opts.append((ph, pk))
            ph *= p
            pk *= p
        new = dict(best)
        for d, n in best.items():
            for ph, pk in opts:
                e = d * ph
                if a % e:
                    break
                if e not in new or n * pk < new[e]:
                    new[e] = n * pk
        best = new
    return best.get(a)


def c_helper():
    exe = os.path.join(tempfile.gettempdir(), 'erdos51_sfsearch')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(C_SOURCE):
        subprocess.run(['cc', '-O2', '-o', exe, C_SOURCE, '-I/opt/homebrew/include',
                        '-L/opt/homebrew/lib', '-lgmp', '-lm'], check=True)
    return exe


def mode_exact(args):
    X = args[0]
    mode = args[1] if len(args) > 1 else 'mod15'
    cmd = [c_helper(), X, mode] + args[2:3]
    out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
    print(out, end='')
    last = [ln for ln in out.splitlines() if ln.startswith(('final', 'set'))]
    for ln in last[-1:]:
        D = [int(x) for x in ln[ln.index('[') + 1:ln.index(']')].split(',')]
        ok, stats, primes, unknown = verify(D)
        print(f'independent check of {D}: strongly merge-free = {ok}, {stats}')


def mode_verify(args):
    D = [int(x) for x in args[0].split(',')]
    ok, stats, primes, unknown = verify(D)
    n = 2 ** len(D) - len(D) - 1
    print(f'D = {D}')
    print(f'  {n} candidates: factor {stats["factor"]}, Fermat witness {stats["fermat"]}, '
          f'proved prime {len(primes)}, undecided {len(unknown)}')
    for G, q in primes[:10]:
        print(f'  prime candidate: G = {G}, q = {q}')
    print(f'  strongly merge-free: {ok}; rho = {float(rho(D)):.12f}')


def mode_leastpre(args):
    D = [int(x) for x in args[0].split(',')]
    a = math.prod(d - 1 for d in D)
    n = math.prod(D)
    m = least_preimage(a)
    print(f'D = {D}, a = phi(prod D) = {a} = {factorint(a)}')
    print(f'  least preimage {m} = {factorint(m)}')
    print(f'  prod D is the least preimage: {m == n}; R(a) = {float(Fraction(m, a)):.12f}, '
          f'rho(D) = {float(rho(D)):.12f}')


def extension_ok(prods, p):
    """Is 1 + (p - 1) * P composite for every P in prods?  (BPSW for speed.)"""
    for P in prods:
        q = (p - 1) * P + 1
        if q < 1000:
            if isprime(q):
                return False
            continue
        if math.gcd(q, PRIMORIAL) > 1:
            continue
        if pow(2, q - 1, q) != 1:
            continue
        if isprime(q):
            return False
    return True


def group_data(E):
    """(prod_{d in G} (d - 1), the primes dividing it) over the nonempty G in E."""
    fac = {d: frozenset(factorint(d - 1)) for d in E}
    out = []
    for r in range(1, len(E) + 1):
        for G in itertools.combinations(E, r):
            out.append((math.prod(d - 1 for d in G), frozenset().union(*(fac[d] for d in G))))
    return out


def extension_certified(data, p):
    """Like `extension_ok`, with a proof for each verdict.  Returns 'extends' when every
    1 + (p - 1) P is composite: each is proved composite by a prime factor below 1000, a Fermat
    witness 2, or a failed strong test inside sympy's isprime (a prime passes them all).
    Returns 'rejected' when some candidate is proved prime: deterministically below 2^64
    (sympy), else by a Lucas certificate from the factorisation of q - 1 = (p - 1) P.
    Returns 'undecided' if some candidate passes BPSW but no candidate gets a proof."""
    pfac = None
    unproved = False
    for P, Pfac in data:
        q = (p - 1) * P + 1
        if q < 1000:
            if isprime(q):
                return 'rejected'
            continue
        if math.gcd(q, PRIMORIAL) > 1:
            continue
        if pow(2, q - 1, q) != 1:
            continue
        if not isprime(q):
            continue
        if q < 1 << 64:
            return 'rejected'
        if pfac is None:
            pfac = frozenset(factorint(p - 1))
        if lucas_proof(q, sorted(pfac | Pfac)):
            return 'rejected'
        unproved = True
    return 'undecided' if unproved else 'extends'


def group_products(E):
    """prod_{d in G} (d - 1) over the nonempty G in E."""
    out = []
    for r in range(1, len(E) + 1):
        for G in itertools.combinations(E, r):
            out.append(math.prod(d - 1 for d in G))
    return out


def primes_mod(lo, hi, res=2, mod=15):
    """The primes p = res (mod mod) in [lo, hi], by a segmented sieve."""
    import numpy as np
    base = [int(q) for q in primerange(2, math.isqrt(hi) + 1)]
    out = []
    seg = 10 ** 7
    for a in range(lo, hi + 1, seg):
        b = min(hi + 1, a + seg)
        flags = np.ones(b - a, dtype=bool)
        for q in base:
            start = max(q * q, (a + q - 1) // q * q)
            flags[start - a::q] = False
        if a <= 1:
            flags[:2 - a] = False
        idx = np.nonzero(flags)[0] + a
        out.extend(int(p) for p in idx if p % mod == res)
    return out


def mode_extend(args):
    D = [int(x) for x in args[0].split(',')]
    lo, hi = int(float(args[1])), int(float(args[2]))
    assert 3 in D and 5 in D and all(d % 15 == 2 for d in D if d not in (3, 5))
    E = [d for d in D if d not in (3, 5)]
    data = group_data(E)
    cands = [p for p in primes_mod(lo, hi) if p not in D]
    verdicts = {'extends': [], 'rejected': [], 'undecided': []}
    for p in cands:
        verdicts[extension_certified(data, p)].append(p)
    good = verdicts['extends']
    print(f'base {D}, rho = {float(rho(D)):.12f}; window [{lo}, {hi}]: {len(cands)} primes '
          f'= 2 (mod 15) outside D, {len(good)} extend the base, {len(verdicts["rejected"])} '
          f'rejected by a proved prime, {len(verdicts["undecided"])} undecided')
    for p in good:
        print(f'  {p}: rho = {float(rho(D + [p])):.12f}')
    for p in verdicts['undecided']:
        print(f'  undecided: {p}')


def model_survival(prods, p, L0=1000):
    """Random model with local sieving: the probability that every 1 + (p - 1) P is composite.
    A candidate with a prime factor l < L0 (and larger than l) is composite.  Otherwise it is
    prime with probability e^gamma log L0 / log q (Mertens), independently."""
    s = 1.0
    for P in prods:
        q = (p - 1) * P + 1
        if math.gcd(q, PRIMORIAL) > 1:
            continue
        s *= max(0.0, 1.0 - math.exp(EULER_GAMMA) * math.log(L0) / math.log(q))
    return s


def mode_decay(args):
    lo = int(float(args[0])) if args else 10 ** 6
    hi = int(float(args[1])) if len(args) > 1 else lo + 2 * 10 ** 5
    K = int(args[2]) if len(args) > 2 else 7
    E_all = [d for d in D9 if d not in (3, 5)]
    cands = primes_mod(lo, hi)
    L = math.log(lo)
    print(f'window [{lo}, {hi}], {len(cands)} primes p = 2 (mod 15), log p ~ {L:.2f}')
    print(' k  groups  survivors  observed   model      c_fit')
    for k in range(0, K + 1):
        E = E_all[:k]
        if any(d >= lo for d in E):
            break
        prods = group_products(E)
        surv = sum(1 for p in cands if extension_ok(prods, p))
        obs = surv / len(cands)
        mod = sum(model_survival(prods, p) for p in cands) / len(cands)
        cfit = -math.log(obs) * L / len(prods) if 0 < obs < 1 and prods else float('nan')
        print(f'{k:2d} {len(prods):6d} {surv:9d}  {obs:.6f}  {mod:.3e}  {cfit:.3f}')


def mode_budget(args):
    """Expected number of extensions of a base set by primes p = 2 (mod 15) in each decade, and
    the expected gain in log rho, under the random model with local sieving (`model_survival`).
    The model averages over sample points p = 2 (mod 15) with no prime factor below 1000."""
    import random
    D = [int(x) for x in args[0].split(',')]
    e_lo = int(args[1]) if len(args) > 1 else 6
    e_hi = int(args[2]) if len(args) > 2 else 30
    samples = int(args[3]) if len(args) > 3 else 400
    E = [d for d in D if d not in (3, 5)]
    prods = group_products(E)
    rng = random.Random(51)
    tot_n = tot_gain = 0.0
    print(f'base {D}: {len(prods)} groups through p')
    print(' decade   E[#extensions]   E[gain in log rho]')
    for e in range(e_lo, e_hi):
        lo, hi = 10 ** e, 10 ** (e + 1)
        acc = 0.0
        got = 0
        while got < samples:
            t = rng.randrange(lo, hi)
            t += (2 - t) % 15
            if math.gcd(t, PRIMORIAL) > 1:
                continue
            got += 1
            acc += model_survival(prods, t)
        s_avg = acc / samples
        n_primes = (hi / math.log(hi) - lo / math.log(lo)) / 8
        n_ext = n_primes * s_avg
        gain = s_avg * (math.log(math.log(hi)) - math.log(math.log(lo))) / 8
        tot_n += n_ext
        tot_gain += gain
        print(f' 10^{e:<3d}  {n_ext:12.4e}     {gain:12.4e}')
    print(f' total     {tot_n:12.4e}     {tot_gain:12.4e}')


CLASSES = {
    'mod15': ([3, 5], lambda p: p % 15 == 2 and p > 5),
    '3mod4': ([3, 5, 17], lambda p: p % 4 == 3 and p > 17),
    '595': ([], lambda p: p % 595 == 88 and p > 595),
}


def mode_beam(args):
    name, X = args[0], int(float(args[1]))
    B = int(args[2]) if len(args) > 2 else 20
    base, ok = CLASSES[name]
    cands = [p for p in primerange(3, X + 1) if ok(p)]
    beam = [(tuple(base), group_products(base))]
    best = (float(rho(base)), tuple(base))
    for depth in range(1, 13):
        children = {}
        for S, prods in beam:
            start = max(S) if S else 0
            for p in cands:
                if p > start and (S + (p,)) not in children and extension_ok(prods, p):
                    children[S + (p,)] = prods + [p - 1] + [P * (p - 1) for P in prods]
        if not children:
            break
        order = sorted(children, key=lambda T: rho(T), reverse=True)[:B]
        beam = [(T, children[T]) for T in order]
        if float(rho(order[0])) > best[0]:
            best = (float(rho(order[0])), order[0])
        print(f'size {len(order[0])}: {len(children)} children, best {float(rho(order[0])):.12f} '
              f'{list(order[0])}')
    print(f'beam {name}, X = {X}, width {B}: best {best[0]:.12f} {list(best[1])}')
    ok_, stats, primes, unknown = verify(list(best[1]))
    print(f'  check: strongly merge-free = {ok_}, {stats}')


if __name__ == '__main__':
    modes = {'exact': mode_exact, 'verify': mode_verify, 'leastpre': mode_leastpre,
             'extend': mode_extend, 'decay': mode_decay, 'budget': mode_budget,
             'beam': mode_beam}
    if len(sys.argv) < 2 or sys.argv[1] not in modes:
        print(__doc__)
        sys.exit(1)
    modes[sys.argv[1]](sys.argv[2:])
