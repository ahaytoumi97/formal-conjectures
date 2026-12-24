"""
Erdős Problem 51: the dead zone of Proposition 3 (erdos51_consolidated.tex, Sections 6-7).
Run: python3 test_erdos51_deadzone.py   (needs numpy and scipy; about one minute)

Companion to erdos51_deadzone.tex. All exponents are base y, and delta -> 0 unless stated.

The union bound of Section 7. A new prime q in (y, 2y] has modulus about y^mu and cofactor n about
y^(1-mu). A prime sigma = y^a of the dead zone [lambda/2, lambda] (bottom lambda*theta under E3(theta)
for the carriers) divides n for a proportion of the q that is bounded by omega(a)/sigma, so
    U = int_{bottom}^{min(lambda, 1-mu)} omega(a) da / a,
and the method needs U < 1. omega(a) = 1 while a <= a_asym (an asymptotic on average is known), and
omega(a) = min(C(mu+a), 2/(1-mu-a), 4/a) beyond, where
    2/(1-mu-a)  Montgomery-Vaughan (E8 of the note), any reduced class, every modulus;
    4/a         the switching bound of Lemma 10;
    C(theta)    an averaged Brun-Titchmarsh constant: pi(x;q,1) <= C(theta) x/(phi(q) log x) for almost
                all q ~ x^theta. Fixed class a = 1 only; see Section 4 of the note for the parity issue.
a_asym is 1/2 - mu (Bombieri-Vinogradov), max with the range of Maynard's Theorem 1.1 [M1]
(q1 = modulus <= y^mu, q2 = sigma prime), max with theta - mu under the hypothesis H13(theta).

Sources of C(theta), all in the normalisation x/(phi(q) log x), as quoted in R. Li, arXiv:2508.18285v3
(Table 1 and Section 6). Only Li's paper was read; the original papers were not opened.
"""
import math

import numpy as np
from scipy.optimize import brentq

E = math.e
INF = math.inf
LAMBDA_STAR = (2 * E + 1 - math.sqrt(4 * E + 1)) / (2 * E)  # root of lambda = e (1 - lambda)^2


def piece(t, lo, hi, f):
    """f(t) on [lo, hi], +inf elsewhere (vectorised)."""
    t = np.asarray(t, dtype=float)
    out = np.full(t.shape, INF)
    m = (t >= lo) & (t <= hi)
    if np.any(m):
        out[m] = f(t[m])
    return out


def lg(t, c):
    """log(c (1 - t) / t), the logarithmic correction in Fouvry's and Baker-Harman's bounds."""
    return np.log(c * (1 - t) / t)


# ---- averaged Brun-Titchmarsh constants (each valid for almost all q ~ x^t, t in the stated range) ----
def c_mv(t):  # Montgomery-Vaughan / Motohashi: every q < x
    t = np.asarray(t, dtype=float)
    return np.where(t < 1, 2 / np.maximum(1 - t, 1e-300), INF)


def c_hooley72(t):  # [Hooley 1972, Thm 1] as quoted: x^(1/2) < q < x^(4/5)
    return piece(t, 0.5, 0.8, lambda s: 6 / (2 - s))


def c_hooley73(t):  # [Hooley 1973] as quoted: x^(1/2) < q < x^(3/4)
    return piece(t, 0.5, 0.75, lambda s: 4 + 0 * s)


def c_iwaniec82(t):  # [Iwaniec 1982, Thms 6, 10] as quoted
    return np.minimum(piece(t, 0.5, 8 / 15, lambda s: 8 / (6 - 7 * s)),
                      piece(t, 8 / 15, 2 / 3, lambda s: 12 / (5 - 3 * s)))


def c_di84(t):  # [Deshouillers-Iwaniec 1984] as quoted: x^(1/2) < q < x
    return piece(t, 0.5, 0.999999, lambda s: 4 / (3 * (1 - s)))


def c_fouvry84(t):  # [Fouvry 1984] as quoted
    a = piece(t, 0.5, 53 / 104, lambda s: 12 / (25 - 40 * s) - lg(s, 10 / 9))
    b = piece(t, 53 / 104, 10 / 19, lambda s: 48 / (47 - 56 * s) - lg(s, 10 / 9))
    c = piece(t, 10 / 19, 11 / 20, lambda s: 48 / (47 - 56 * s))
    return np.minimum(np.minimum(a, b), c)


def c_fouvry85(t):  # [Fouvry 1985, Thm 3] as quoted; the piece on (1/2, 17/32) has no closed form, omitted
    a = piece(t, 17 / 32, 8 / 15, lambda s: 22 / (15 - 13 * s) - lg(s, 4 / 3))
    b = piece(t, 8 / 15, 4 / 7, lambda s: 10 / (9 - 10 * s) - lg(s, 4 / 3))
    c = piece(t, 4 / 7, 3 / 5, lambda s: 10 / (9 - 10 * s))
    d = piece(t, 3 / 5, 5 / 7, lambda s: 8 / (3 - s))
    return np.minimum(np.minimum(a, b), np.minimum(c, d))


def c_bh96(t):  # [Baker-Harman 1996] as quoted in [Li, (54), (55)]
    a = piece(t, 17 / 32, 4 / 7, lambda s: 14 / (12 - 13 * s) - lg(s, 4 / 3))
    b = piece(t, 4 / 7, 0.6, lambda s: 14 / (12 - 13 * s))
    c = piece(t, 0.6, 0.679, lambda s: 8 / (3 - s))
    return np.minimum(np.minimum(a, b), c)


def c_harman07(t):  # [Harman, Prime-detecting sieves, pp. 186, 188] as quoted in [Li, (38), (39), (41)]
    a = piece(t, 11 / 21, 17 / 32, lambda s: 1.725 + 13.125 * (s - 0.523))
    b = piece(t, 11 / 21, 0.525, lambda s: 1.75 + 0 * s)
    c = piece(t, 0.5237, 11 / 21, lambda s: 1.725 + 13.125 * (11 / 21 - 0.523) + 0 * s)
    return np.minimum(np.minimum(a, b), c)


# [Li 2025] tables of Section 6 (upper bounds for C at grid points), plus the four interval end points.
LI_TABLE = [
    (0.501, 1.00001), (0.503, 1.00124), (0.505, 1.00633), (0.508, 1.01001), (0.51, 1.015),
    (25 / 49, 1.02079), (0.5103, 1.02214), (0.5104, 1.02236), (0.5105, 1.0227), (0.5107, 1.02297),
    (0.5109, 1.02349), (0.5111, 1.02365), (0.5112, 1.02385), (0.5113, 1.02414), (0.5114, 1.02441),
    (0.5115, 1.02623), (0.51155, 1.02639), (0.5116, 1.02656), (0.5119, 1.02757), (0.512, 1.03146),
    (0.5121, 1.0315), (21 / 41, 1.03169), (0.5124, 1.03763), (0.5126, 1.05089), (0.5127, 1.05778),
    (0.5128, 1.0652), (0.513, 1.07887), (0.5132, 1.09167), (0.5135, 1.11171), (0.514, 1.14303),
    (0.5145, 1.17429), (0.515, 1.21983), (0.5152, 1.23885), (0.5155, 1.2675), (0.516, 1.31988),
    (0.5161, 1.32981), (16 / 31, 1.3326), (0.5163, 1.55978), (0.5164, 1.56181), (0.5165, 1.56386),
    (0.5166, 1.56604), (0.5167, 1.56778), (0.5168, 1.56977), (0.5169, 1.5718), (0.517, 1.57396),
    (0.5172, 1.5775), (0.5175, 1.58362), (0.5178, 1.59006), (0.518, 1.59476), (0.5182, 1.59927),
    (0.5185, 1.60315), (14 / 27, 1.60358), (0.5186, 1.60737), (0.5188, 1.60886), (0.519, 1.61355),
    (0.5195, 1.62485), (0.52, 1.632), (0.5205, 1.64649), (0.5208, 1.65321), (0.5211, 1.66246),
    (0.5215, 1.67861), (0.522, 1.68723), (0.5225, 1.70046), (0.523, 1.71379), (0.5232, 1.71925),
    (0.5234, 1.72482), (0.5236, 1.7305), (0.5237, 1.7337), (0.5316, 1.8603), (0.5328, 1.86462),
    (0.533, 1.86571), (0.5333, 1.86834), (0.5335, 1.87103), (0.534, 1.87798), (0.5341, 1.87885),
    (0.5342, 1.87985), (0.5343, 1.89006), (0.5345, 1.89323), (0.5348, 1.8991), (0.5349, 1.90152),
    (0.5351, 1.90373), (0.5352, 1.90524), (0.5353, 1.90671), (0.5355, 1.91223), (0.5358, 1.91673),
    (0.536, 1.91998), (0.5363, 1.92343), (0.5365, 1.92673), (0.537, 1.92762), (0.5373, 1.93236),
    (0.5374, 1.93399), (0.5376, 1.93644), (0.5377, 1.93829), (0.5378, 1.94163), (0.5381, 1.94862),
    (0.5384, 1.94911), (0.5385, 1.95009), (0.5388, 1.95279), (0.539, 1.95677), (0.5392, 1.95916),
    (0.5395, 1.96639), (0.5398, 1.986), (0.54, 1.99921), (0.5402, 2.00356), (0.5405, 2.023),
    (0.5408, 2.03985), (0.541, 2.05815), (0.5412, 2.06933), (0.5415, 2.0785), (0.542, 2.07929),
    (0.5422, 2.08389), (0.5425, 2.10289), (0.5428, 2.10903), (0.543, 2.12223), (0.5432, 2.12238),
    (0.5435, 2.13851), (0.5438, 2.15308), (0.544, 2.16035), (0.5442, 2.16134), (0.5445, 2.18608),
    (0.5448, 2.20478), (0.545, 2.2179), (0.5452, 2.22554), (0.5454, 2.22589), (0.546, 2.33807),
    (0.547, 2.35981), (0.549, 2.3809), (0.55, 2.39955), (0.551, 2.43178), (0.553, 2.44031),
    (0.555, 2.45396), (0.556, 2.50757), (0.558, 2.51193), (0.56, 2.53449), (0.561, 2.68948),
    (0.562, 2.71434), (0.563, 2.80532), (0.564, 2.87871), (0.565, 2.95471),
]
_LT = np.array([p[0] for p in LI_TABLE])
_LC = np.array([p[1] for p in LI_TABLE])
assert np.all(np.diff(_LT) > 0) and np.all(np.diff(_LC) > 0)


def c_li25(t):
    """Step function: C is increasing [BH96, Thm 1(i)], so C(t) <= table value at the next grid point."""
    t = np.asarray(t, dtype=float)
    idx = np.searchsorted(_LT, t, side="left")
    out = np.full(t.shape, INF)
    m = (t >= 0.5) & (idx < len(_LT))
    out[m] = _LC[idx[m]]
    return out


REFEREED = [c_mv, c_hooley72, c_hooley73, c_iwaniec82, c_di84, c_fouvry84, c_fouvry85, c_bh96, c_harman07]


def envelope(funcs):
    def env(t):
        out = np.full(np.shape(np.asarray(t, dtype=float)), INF)
        for f in funcs:
            out = np.minimum(out, f(t))
        return out
    return env


ENV = {
    "MV": c_mv,                                           # the note
    "A": envelope(REFEREED),                              # refereed sources, as quoted by Li
    "A-": envelope([f for f in REFEREED if f is not c_fouvry85]),  # sensitivity: drop Fouvry 1985
    "B": envelope(REFEREED + [c_li25]),                   # plus Li 2025 (arXiv, unrefereed)
}


# ---- the asymptotic range for sigma = y^a, modulus y^mu ----
def a_bv(mu):
    return 0.5 - mu


def a_maynard(mu):
    """[M1, Thm 1.1] with q1 <= y^mu, q2 = sigma: (1.3) mu + 2a < 1, (1.4) 12 mu + 7a < 4, (1.5) 20 mu + 19a < 10."""
    return min((1 - mu) / 2, (4 - 12 * mu) / 7, (10 - 20 * mu) / 19)


def a_asym(mu, level=0.5, maynard=True):
    a = a_bv(mu)
    if maynard:
        a = max(a, a_maynard(mu))
    return max(a, level - mu)


# ---- the union bound ----
NGRID = 4001


def U(lam, mu, level=0.5, env="MV", maynard=True, switching=True, bottom=None, n=NGRID):
    """Union bound over the dead zone. bottom = lam/2 (Lemma 9 at level 1/2) unless given as a number."""
    lo = lam / 2 if bottom is None else bottom
    hi = min(lam, 1 - mu)
    if hi <= lo:
        return 0.0
    aa = a_asym(mu, level, maynard)
    # midpoint rule on a fine grid; the integrand is piecewise smooth with finitely many jumps
    edges = np.linspace(lo, hi, n)
    a = (edges[:-1] + edges[1:]) / 2
    w = np.ones_like(a)
    m = a > aa
    if np.any(m):
        th = mu + a[m]
        om = np.minimum(ENV[env](th), c_mv(th))
        if switching:
            om = np.minimum(om, 4 / a[m])
        w[m] = om
    return float(np.sum(w / a) * (edges[1] - edges[0]))


def U_min(lam, level=0.5, env="MV", maynard=True, switching=True, bottom_level=None, mus=None):
    """min over mu of U; bottom_level = theta puts the zone bottom at lam * theta (E3(theta) for Lemma 9)."""
    if mus is None:
        mus = np.linspace(0, 0.5, 201)
    bottom = None if bottom_level is None else lam * bottom_level
    vals = [U(lam, mu, level, env, maynard, switching, bottom) for mu in mus]
    i = int(np.argmin(vals))
    return vals[i], float(mus[i])


def covered_intervals(level=0.5, env="MV", maynard=True, bottom_level=None, opt_mu=True,
                      lo=LAMBDA_STAR, hi=8 / 9, step=0.002):
    """Sub-intervals of [lo, hi] where the union bound is < 1 (mu = 0, or min over mu), end points refined."""
    def ok(lam):
        if opt_mu:
            return U_min(lam, level, env, maynard, True, bottom_level)[0] < 1
        b = None if bottom_level is None else lam * bottom_level
        return U(lam, 0.0, level, env, maynard, True, b) < 1

    lams = np.arange(lo, hi + 1e-12, step)
    flags = [ok(x) for x in lams]

    def refine(x0, x1, f0):  # f(x0) = f0 != f(x1)
        for _ in range(14):
            xm = (x0 + x1) / 2
            if ok(xm) == f0:
                x0 = xm
            else:
                x1 = xm
        return (x0 + x1) / 2

    out, start = [], None
    for i, f in enumerate(flags):
        if f and start is None:
            start = lams[i] if i == 0 else refine(lams[i], lams[i - 1], True)
        if not f and start is not None:
            out.append((start, refine(lams[i - 1], lams[i], True)))
            start = None
    if start is not None:
        out.append((start, lams[-1]))
    return out


# ---- the constant C(lambda) = 1/delta_0 of Theorem 3, delta > 0 ----
def beta(lam, delta, env="MV", maynard=False, n=8001):
    """beta of (eq. beta) with the zone above the asymptotic range bounded by min(C(a+delta), 2/(1-delta-a))."""
    lo = lam / 2 - 2 * delta
    top = (1 - delta) / 2 if (maynard and delta < 1 / 21) else 0.5 - delta
    t1 = math.log(min(lam, top) / lo)
    if lam <= top:
        return t1
    edges = np.linspace(top, lam, n)
    a = (edges[:-1] + edges[1:]) / 2
    th = a + delta
    om = np.minimum(ENV[env](th), 2 / (1 - delta - a))
    return t1 + float(np.sum(om / a) * (edges[1] - edges[0]))


def beta_closed(lam, delta):
    """The note's closed form (eq. beta)."""
    t1 = math.log(min(lam, 0.5 - delta) / (lam / 2 - 2 * delta))
    r = lam / ((1 - delta - lam) * (1 - 2 * delta))
    return t1 + 2 / (1 - delta) * max(0.0, math.log(r))


def beta_maynard_closed(lam, delta):
    """beta with Lemma 13(i) extended to sigma <= y^((1-delta)/2) by [M1, Thm 1.1] (needs delta < 1/21)."""
    t1 = math.log(min(lam, (1 - delta) / 2) / (lam / 2 - 2 * delta))
    return t1 + 2 / (1 - delta) * max(0.0, math.log(lam / (1 - delta - lam)))


def lambda2_closed(level):
    """Root of lambda/(1-lambda)^2 = e*level/(2(1-level)^2): U(lambda, 0) = 1 under H13(level), MV only."""
    k = E * level / (2 * (1 - level) ** 2)
    return brentq(lambda x: x / (1 - x) ** 2 - k, 0.3, 0.99)


def C_of_lambda(lam, env="MV", maynard=False):
    hi = min(lam / 4, 1 - lam) - 1e-12
    if beta(lam, 1e-9, env, maynard) >= 1:
        return INF
    d0, d1 = 1e-9, hi
    if beta(lam, d1, env, maynard) < 1:
        return 1 / d1
    for _ in range(50):
        dm = (d0 + d1) / 2
        if beta(lam, dm, env, maynard) < 1:
            d0 = dm
        else:
            d1 = dm
    return 1 / d0


# ---- consistency checks of the quoted constants: int_{1/2}^{Theta} C = 1/2 gives the quoted Theta ----
def Theta_of(env_func, top=0.9):
    def F(T):
        edges = np.linspace(0.5, T, 20001)
        t = (edges[:-1] + edges[1:]) / 2
        return float(np.sum(env_func(t)) * (edges[1] - edges[0])) - 0.5
    return brentq(F, 0.5001, top)


def main():
    print("Erdős 51: dead zone of Proposition 3\n")

    # 1. Regression against the consolidated note.
    print("1. Regression against erdos51_consolidated.tex")
    print(f"   lambda* = {LAMBDA_STAR:.6f}")
    lam_mv = brentq(lambda x: U(x, 0.0, maynard=False, switching=False) - 1, 0.51, 0.66)
    print(f"   root of U(lambda, 0) = 1 (MV only, no Maynard) = {lam_mv:.6f}")
    assert abs(lam_mv - LAMBDA_STAR) < 2e-4
    for lam, c_note in [(0.469, 32.3), (0.50, 49.0), (0.54, 226)]:
        c = C_of_lambda(lam)
        print(f"   C({lam}) = {c:.1f}  (note: {c_note})")
        assert abs(c - c_note) / c_note < 0.01
    for lam, d in [(0.5, 0.02), (0.54, 0.004)]:
        assert abs(beta(lam, d) - beta_closed(lam, d)) < 1e-4
        assert abs(beta(lam, d, maynard=True) - beta_maynard_closed(lam, d)) < 1e-4
    for lam, u_note in [(0.56, 1.06), (0.6, 1.32), (0.7, 2.03), (0.8, 2.00), (0.88, 1.09)]:
        u, mu = U_min(lam, maynard=False)
        print(f"   min_mu U({lam}) = {u:.3f} at mu = {mu:.3f}  (note: {u_note})")
        assert abs(u - u_note) < 0.01
    print(f"   8(1/lambda - 1) = 1 at lambda = 8/9: U(8/9, 1/2) = {U(8 / 9, 0.5, maynard=False):.4f}")

    # 2. Consistency of the quoted averaged Brun-Titchmarsh constants.
    print("\n2. Quoted averaged Brun-Titchmarsh constants reproduce the quoted exponents Theta")
    checks = [("Motohashi 2/(1-t)", c_mv, 1 - 0.5 * math.exp(-0.25)),
              ("Hooley 1972 6/(2-t)", c_hooley72, 2 - 1.5 * math.exp(-1 / 12)),
              ("Hooley 1973 4", c_hooley73, 5 / 8),
              ("Iwaniec 1982", c_iwaniec82, 0.6381),
              ("Deshouillers-Iwaniec 4/(3(1-t))", c_di84, 1 - 0.5 * math.exp(-3 / 8)),
              ("Fouvry 1984, then D-I beyond 11/20", envelope([c_fouvry84, c_di84]), 0.6578)]
    for name, f, th in checks:
        T = Theta_of(f)
        print(f"   {name:38s} Theta = {T:.4f}  (quoted {th:.4f})")
        assert abs(T - th) < 6e-4
    edges = np.linspace(0.5, 0.679, 40001)
    t = (edges[:-1] + edges[1:]) / 2
    li_int = float(np.sum(envelope([c_li25, c_harman07, c_bh96])(t)) * (edges[1] - edges[0]))
    print(f"   Li tables, Harman (38)-(41), Baker-Harman (54)-(55): int_0.5^0.679 C = {li_int:.4f}"
          "  (Li (56): < 0.4993)")
    assert li_int < 0.4993 + 2e-4
    # Lemma 2 of the note: a sieve majorant of the primes, summed with weight 1 over all integers (BFI Thm 9
    # with r = M_b d <= y^(1/10), or switched to the cofactor with Bombieri-Vinogradov), loses
    # 2a / max(1/10, a - 1/2), which is never below min(2/(1-a), 4/a) on the dead zone above y^(1/2).
    aa = np.linspace(0.5, 0.999, 5000)
    maj = 2 * aa / np.maximum(0.1, aa - 0.5)
    assert np.all(maj >= np.minimum(2 / (1 - aa), 4 / aa) - 1e-12)
    print(f"   sieve majorant over all integers: min over a of loss/min(MV, 4/a) = "
          f"{float(np.min(maj / np.minimum(2 / (1 - aa), 4 / aa))):.4f} (>= 1)")
    for x in [0.52, 0.55, 0.6, 0.65, 0.7, 0.75, 0.8, 0.85, 0.9]:
        print(f"   C({x:.2f}):  MV {float(c_mv(x)):.3f}   A {float(ENV['A'](x)):.3f}   "
              f"B {float(ENV['B'](x)):.3f}   switching 4/a {4 / x:.3f}")

    # 3. Unconditional thresholds.
    print("\n3. Unconditional: lambda reached by U(lambda, mu) < 1")
    for env in ["MV", "A-", "A", "B"]:
        for mz in [False, True]:
            root = brentq(lambda x: U(x, 0.0, env=env, maynard=mz) - 1, 0.52, 0.75)
            print(f"   envelope {env:2s} Maynard {str(mz):5s}  mu = 0: lambda < {root:.4f}")
    for env in ["MV", "B"]:
        iv = covered_intervals(env=env)
        print(f"   envelope {env:2s}, min over mu: covered parts of [lambda*, 8/9]: "
              + ", ".join(f"[{a:.4f}, {b:.4f}]" for a, b in iv))
    for lam in [0.56, 0.58, 0.60, 0.62, 0.65, 0.7, 0.8, 0.88]:
        r = [U_min(lam, env=e) for e in ["MV", "A", "B"]]
        print(f"   lambda = {lam:.2f}: min_mu U  MV {r[0][0]:.3f} (mu {r[0][1]:.3f})   "
              f"A {r[1][0]:.3f} (mu {r[1][1]:.3f})   B {r[2][0]:.3f} (mu {r[2][1]:.3f})")

    # 4. The constant C(lambda), delta > 0.
    print("\n4. The constant C(lambda) = 1/delta_0 of Theorem 3")
    print("   lambda   note(MV)   +Maynard   +Maynard+A   +Maynard+B")
    for lam in [0.469, 0.48, 0.50, 0.52, 0.54, 0.55, 0.56, 0.58, 0.60, 0.61]:
        row = [C_of_lambda(lam), C_of_lambda(lam, maynard=True),
               C_of_lambda(lam, env="A", maynard=True), C_of_lambda(lam, env="B", maynard=True)]
        print(f"   {lam:.3f}  " + "  ".join(f"{c:9.1f}" if c < INF else "     open" for c in row))
    lm = 1 / (2 + (E - 2) / (4 * E))
    print(f"   with Maynard, C = 4e/((e-2) lambda) holds for lambda <= {lm:.4f} (note: 0.4690)")

    # 5. Conditional thresholds lambda**(theta).
    print("\n5. Conditional: H13(theta) = Lemma 13(i) at level theta; E3(theta) = also Lemma 9")
    print("   theta    (a) mu=0, MV    (b) min_mu, MV    (c) min_mu, B    (d) E3(theta), min_mu, B")
    for lv, name in [(0.52, "0.52"), (0.55, "0.55"), (4 / 7, "4/7"), (0.60, "0.60")]:
        ra = brentq(lambda x: U(x, 0.0, level=lv, maynard=False) - 1, lv, 0.95)
        assert ra > 2 / 3 or abs(ra - lambda2_closed(lv)) < 2e-4
        cols = [f"{ra:.4f}"]
        for kw in [dict(env="MV", maynard=False), dict(env="B"), dict(env="B", bottom_level=lv)]:
            iv = covered_intervals(level=lv, **kw)
            cols.append(" u ".join(f"[{a:.4f},{b:.4f}]" for a, b in iv) if iv else "none")
        print(f"   {name:5s}  " + "   ".join(cols))

    print("   T2 side under E3(theta): mu = 1/2 gives U = 4/(lambda theta) - 8 < 1 iff lambda > 4/(9 theta):",
          ", ".join(f"{4 / (9 * lv):.4f}" for lv in [0.52, 0.55, 4 / 7, 0.60]))

    # 5b. Intermediate mu: the profile of U in mu.
    print("\n5b. U(lambda, mu) as a function of mu (the minimum is at mu = 0 or mu = 1/2)")
    mus = [0, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5]
    print("   scenario              lambda  " + " ".join(f"{m:5.2f}" for m in mus))
    for label, lv, env, bl in [("unconditional, B", 0.5, "B", None), ("H13(0.60), MV", 0.6, "MV", None),
                               ("H13(0.60), B", 0.6, "B", None), ("E3(0.60), B", 0.6, "B", 0.6)]:
        for lam in [0.62, 0.70, 0.75, 0.80]:
            b = None if bl is None else lam * bl
            vals = [U(lam, m, lv, env, True, True, b) for m in mus]
            print(f"   {label:20s}  {lam:.2f}  " + " ".join(f"{v:5.2f}" for v in vals))
            fine = [U(lam, m, lv, env, True, True, b) for m in np.linspace(0, 0.5, 501)]
            assert min(fine) >= min(fine[0], fine[-1]) - 1e-9

    # 6. Which level would close the whole gap.
    # With mu = 0 the zone is [lambda b, lambda] with omega = 1 at the bottom, so U(lambda, 0) increases in
    # lambda; with mu = 1/2 the switching side covers lambda > 8/9 (H13) or lambda > 4/(9 theta) (E3).
    # Since the minimum over mu is at an end point (5b), the gap closes iff the mu = 0 side reaches that point.
    print("\n6. Smallest theta for which min_mu U < 1 on all of [lambda*, 8/9]")
    # For theta > 2/3, U(8/9, 0) = log(9 theta/4) + 4/theta - 9/2 exactly (omega = 4/a above theta).
    th_closed = brentq(lambda lv: np.log(9 * lv / 4) + 4 / lv - 5.5, 0.7, 0.95)
    for env in ["MV", "B"]:
        th = brentq(lambda lv: U(8 / 9 - 1e-9, 0.0, lv, env, n=40001) - 1, 0.5, 0.95)
        print(f"   H13(theta), {env:2s}: U(8/9, 0) = 1 at theta = {th:.4f}  (closed form {th_closed:.4f})")
        assert abs(th - th_closed) < 2e-5
    th = brentq(lambda lv: U(4 / (9 * lv), 0.0, lv, "B", bottom=4 / 9, n=40001) - 1, 0.55, 0.7)
    print(f"   E3(theta), B  : the mu = 0 side reaches 4/(9 theta) at theta = {th:.4f}")
    lams = np.arange(LAMBDA_STAR, 8 / 9, 0.002)
    assert all(U_min(x, th + 1e-3, "B", True, True, th + 1e-3)[0] < 1 for x in lams)
    assert not all(U_min(x, th - 1e-3, "B", True, True, th - 1e-3)[0] < 1 for x in lams)
    print("\nAll assertions passed.")


if __name__ == "__main__":
    main()
