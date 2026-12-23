"""
Erdős Problem 51: the barrier criterion on exact divisor boxes.  Run: python3 test_erdos51_barrier.py
(needs sympy; about a minute)

S is a finite set of primes with p - 1 S-smooth for every p in S, a_K = phi(prod_{p in S} p^K), and
Q_S is the set of primes q outside S with q - 1 S-smooth.  If

    K - 1 > max_{p in S} sum_{q in Q_S(K)} v_p(q - 1),      Q_S(K) = {q in Q_S : q - 1 | a_K},

then every preimage of a_K is divisible by every prime of S, and the least preimage is prod p^K.

Checks:
  1. S = {2}: the criterion holds exactly for K >= 33 among K <= 100 (the five known Fermat primes)
  2. for six sets S with two to four primes it holds for no K with (prod S)^K <= 10^40
  3. the number of q in Q_S with q - 1 <= 10^40
  4. S = {2, 257}: it fails at K = 15, 16 (sum of v_2 is 45), although every preimage of
     phi(514^K) is divisible by 514 there (test_erdos51.py, check 8)

Every prime counted is proved prime by Lucas's test, since q - 1 is fully factored.
"""
import math

from sympy import isprime, primerange

SMALL = math.prod(primerange(2, 3000))


def probable(q):
    if q < 9_000_000:
        return isprime(q)
    if math.gcd(q, SMALL) != 1 or pow(2, q - 1, q) != 1:
        return False
    return isprime(q)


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


def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def shifted_primes(S, admit):
    """All (q, c) with q = prod S^c + 1 prime, q not in S, over the exponent vectors c accepted by admit."""
    out = []

    def rec(i, val, c):
        if i == len(S):
            q = val + 1
            if q not in S and probable(q):
                assert lucas_prime(q, [S[j] for j in range(len(S)) if c[j]]), q
                out.append((q, tuple(c)))
            return
        e = 0
        while admit(i, e, val):
            rec(i + 1, val, c + [e])
            val *= S[i]
            e += 1

    rec(0, 1, [])
    return out


def exps_aK(S, K):
    """Exponents of a_K = phi(prod p^K) at the primes of S."""
    return [K - 1 + sum(vp(s - 1, p) for s in S) for p in S]


def box(S, K):
    E = exps_aK(S, K)
    return shifted_primes(S, lambda i, e, val: e <= E[i])


def caps(S, primes):
    return [sum(c[i] for _, c in primes) for i in range(len(S))]


# 1. S = {2}.
allp = box([2], 100)
good = [K for K in range(1, 101)
        if K - 1 > max(caps([2], [t for t in allp if t[1][0] <= exps_aK([2], K)[0]]))]
assert [q for q, _ in allp] == [3, 5, 17, 257, 65537] and good == list(range(33, 101))
print("1. S = {2}: the criterion holds exactly for K >= 33, i.e. for a = 2^k with k >= 32")

# 2, 3. Six sets.  Expected: (primes with q - 1 <= 10^40, largest K with (prod S)^K <= 10^40, sum of v_2 at that K).
EXPECT = {
    (2, 17): (41, 26, 283),
    (2, 5): (125, 40, 1505),
    (2, 3): (312, 51, 4098),
    (2, 3, 7): (4646, 24, 14976),
    (2, 3, 5): (6108, 27, 24358),
    (2, 3, 5, 7): (79509, 17, 102048),
}
X = 10**40
print("2, 3. S, rho(S), primes of Q_S with q - 1 <= 10^40, K, sum of v_2(q - 1) over q - 1 | a_K")
for S, (count, Kmax, sum2) in EXPECT.items():
    S = list(S)
    assert Kmax == int(40 * math.log(10) / math.log(math.prod(S)))
    allp = box(S, Kmax)
    for K in range(1, Kmax + 1):
        E = exps_aK(S, K)
        c = caps(S, [t for t in allp if all(t[1][i] <= E[i] for i in range(len(S)))])
        assert not K - 1 > max(c), (S, K)
        if K == Kmax:
            assert c[0] == sum2 == max(c), (S, c)
    below = shifted_primes(S, lambda i, e, val: val <= X)
    assert len(below) == count, (S, len(below))
    rho = math.prod(p / (p - 1) for p in S)
    print(f"   {S}: {rho:.3f}, {count}, K = {Kmax}, {sum2}; the criterion holds for no K <= {Kmax}")

# 4. S = {2, 257}.
for K in (15, 16):
    c = caps([2, 257], box([2, 257], K))
    assert c == [45, 10] and not K - 1 > max(c)
print("4. S = {2, 257}: at K = 15, 16 the sums are v_2: 45, v_257: 10, so the criterion fails")
print("all checks passed")
