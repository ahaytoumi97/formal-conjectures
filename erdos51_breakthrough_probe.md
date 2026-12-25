# Erdős Problem 51: sprint around the smoothness barrier

Date: 2026-12-24. Claude (Anthropic) did all the computations and Lean proofs at Adam Haytoumi's
request. No human expert has read this note.

Notation follows `erdos51_preprint.tex`. For a finite set $D$ of odd primes,
$N_G=\prod_{d\in G}(d-1)$ and $\rho(D)=\prod_{d\in D}d/(d-1)$. $D$ is *strongly merge-free* (SMF) if
$1+N_G$ is composite for every $G\subseteq D$ with $`\vert G\vert \ge2`$. $D$ is *LP* if $\prod D$ is the least
preimage of $\varphi(\prod D)$. Then $R(\varphi(\prod D))=\rho(D)$, so $\sup R\ge\rho(D)$.
$`E_8=\{3,5,17,47,347,1187,1367,5387\}`$, $`E_8^+=E_8\cup\{12658967\}`$ and $`D^*=E_8^+\cup\{687830867\}`$
(Leshner).

## Summary

1. **Track 3: a new record.** $`D_{11}=D^*\cup\{1470399611987\}`$ is SMF and LP. So
   $\sup R\ge\rho(D_{11})=2.0449755486093207\ldots$, above $`\rho(D^*)=2.0449755486079299\ldots`$
   The gain is $1.39\cdot10^{-12}$. A search of the safe primes $p\equiv47\pmod{60}$ up to $10^{13}$
   finds 28 such records (table below); 1470399611987 is the smallest. Lean checks that $D_{11}$ is
   SMF, that it is LP and that $`\rho(D_{11})>\rho(D^*)`$, so Lean proves $\sup R>2.044975548609$
   (`exists_lt_R`). Three independent exhaustive programs also check that it is LP.
2. **Track 1: the barrier reaches $\mathsf H_{\mathrm{sf}}$.** If $\mathsf H_{\mathrm{sf}}(C)$
   holds for some $C$, then for some fixed $y$ there are infinitely many primes $q$ with $q-1$
   $y$-smooth. For $C<35/16$, $y=7$ works. This is proved in Lean. It contradicts the preprint,
   which says that the barrier "does not reach $\mathsf H_{\mathrm{sf}}(C)$" and that for
   $\mathsf H_{\mathrm{sf}}$ "we know no barrier".
3. **Track 2: algebraic identities alone give bounded $\rho$.** If every $1+N_G$ is composite by
   the identities $X^k+1$ ($k$ odd) or $4Y^4+1$ alone, then $\rho(D)<2.0000000065$ (a rigorous
   computation). The Fermat set $`\{3,5,17,257,65537\}`$ gives $2-2^{-31}$. If congruences modulo
   primes up to $z$ may also be used, then $\rho(D)\le\Phi(z)$ (a proof sketch).

## 1. Track 3: the record search

### Method

`search_world_record.py` with the C scanner `test_erdos51_recordscan.c`.

1. **Scan.** For a base $B$ (with $3,5\in B$, the other elements $\equiv2\pmod{15}$), test the safe
   primes $p\equiv47\pmod{60}$: every element of $`D^*`$ above $17$ has this form. For each nonempty
   $`G\subseteq B\setminus\{3,5\}`$, the number $1+(p-1)N_G$ must be composite. Groups that meet
   $`\{3,5\}`$ are composite by Lemma 4.1 of the preprint. A segmented sieve does the work, plus a
   residue test against the 167 odd primes below 1000 and GMP's `mpz_probab_prime_p`. A
   compositeness verdict is always correct. A "prime" verdict is not proved, so a scan is a search,
   not a census.
2. **LP test.** An exhaustive dynamic program over the divisors of $a=\varphi(\prod D)$, with three
   independent implementations. `lp_dp` works bottom up, takes primes in decreasing order and
   tests candidates with sympy's BPSW. `lp_memo` works top down with memoisation, takes primes in
   increasing order and uses its own Miller–Rabin. `test_erdos51_lp_independent.py` was written
   separately by a referee agent. It decides primality exactly (deterministic Miller–Rabin below
   $3.3\cdot10^{24}$, a Brillhart–Lehmer–Selfridge proof above) and searches both bottom up and top
   down. A probable-prime test never rejects a prime, so a wrong verdict can only add candidates.
   A positive LP verdict is therefore a proof once the elements of $D$ are proved prime. The
   independent program ran on every SMF survivor. `lp_dp` ran on the survivors below $10^{12}$ and
   on every survivor with no prime $X_S$ (see below).
3. **Certificate** (`certify`, run on every record). Every element of $D$ is proved prime by
   deterministic Miller–Rabin with the first 13 primes as bases, which is correct below
   $3.3\cdot10^{24}$ (Sorenson–Webster). Every $1+N_G$ gets a factor below $10^6$ or the Fermat
   witness 2. Both LP programs must agree.

The controls reproduce the known results: 378977 over $E_8$ in $[10^5,10^6]$; 8190647, 11188337
and 46017527 over $E_8^+$ in $[10^6,10^8]$; and $`D^*`$ is LP.

### Results

**Extensions of $`D^*`$.** Any LP extension $`D^*\cup\{p\}`$ beats $`\rho(D^*)`$, so the window is
unbounded.

| range of $p$ | safe primes tested | SMF extensions | LP (records) |
|---|---|---|---|
| $[5388,10^{12}]$ | 320,139,022 | 27 | 0 |
| $(10^{12},10^{13}]$ | 2,384,040,552 | 513 | 28 |

The records, each fully certified (2036 compositeness certificates and all three LP programs):

| $p$ | $`\rho(D^*\cup\{p\})`$ | gain over $`\rho(D^*)`$ |
|---|---|---|
| 1470399611987 | 2.044975548609320736 | $1.39\cdot10^{-12}$ |
| 2041231595267 | 2.044975548608931809 | $1.00\cdot10^{-12}$ |
| 2190367259027 | 2.044975548608863597 | $9.34\cdot10^{-13}$ |
| 2537943506327 | 2.044975548608735735 | $8.06\cdot10^{-13}$ |
| 3418370795507 | 2.044975548608528206 | $5.98\cdot10^{-13}$ |
| 3620968679687 | 2.044975548608494734 | $5.65\cdot10^{-13}$ |
| 4072393423907 | 2.044975548608432130 | $5.02\cdot10^{-13}$ |
| 4677267280307 | 2.044975548608367190 | $4.37\cdot10^{-13}$ |
| 4782128078327 | 2.044975548608357603 | $4.28\cdot10^{-13}$ |
| 4911973344287 | 2.044975548608346299 | $4.16\cdot10^{-13}$ |
| 5385462840167 | 2.044975548608309696 | $3.80\cdot10^{-13}$ |
| 5430651493187 | 2.044975548608306536 | $3.77\cdot10^{-13}$ |
| 5528057441987 | 2.044975548608299901 | $3.70\cdot10^{-13}$ |
| 6009121382387 | 2.044975548608270286 | $3.40\cdot10^{-13}$ |
| 6347867022587 | 2.044975548608252126 | $3.22\cdot10^{-13}$ |
| 6452463950147 | 2.044975548608246904 | $3.17\cdot10^{-13}$ |
| 6987402438167 | 2.044975548608222641 | $2.93\cdot10^{-13}$ |
| 7836080075387 | 2.044975548608190944 | $2.61\cdot10^{-13}$ |
| 7871258181287 | 2.044975548608189777 | $2.60\cdot10^{-13}$ |
| 8123836382807 | 2.044975548608181700 | $2.52\cdot10^{-13}$ |
| 8190360113567 | 2.044975548608179655 | $2.50\cdot10^{-13}$ |
| 8215039041347 | 2.044975548608178905 | $2.49\cdot10^{-13}$ |
| 8329999163027 | 2.044975548608175470 | $2.45\cdot10^{-13}$ |
| 9159176611847 | 2.044975548608153245 | $2.23\cdot10^{-13}$ |
| 9289921906667 | 2.044975548608150103 | $2.20\cdot10^{-13}$ |
| 9366502843847 | 2.044975548608148303 | $2.18\cdot10^{-13}$ |
| 9479508637967 | 2.044975548608145700 | $2.16\cdot10^{-13}$ |
| 9965311138787 | 2.044975548608135184 | $2.05\cdot10^{-13}$ |

For $p=1470399611987$: $p-1=2q$ with $q=735199805993$ prime, $q-1=2^3\cdot29\cdot3168964681$, and
$3168964681-1=2^3\cdot3\cdot5\cdot7\cdot3772577$. Of the 2036 numbers $1+N_G$, 1997 have a factor
below $10^6$ (153 distinct factors) and 39 have the Fermat witness 2.

**Near-records.** $`E_8^+\cup\{p\}`$ is SMF and LP for $p=829191527$, $849108587$, $955190267$,
$1027304087$ and $1757574227$, with $R=2.0449755481$, $2.0449755480$, $2.0449755478$, $2.0449755476$
and $2.0449755468$. These are just below $`\rho(D^*)`$. All five are fully certified.

**Bounded windows, all empty.** A set $B\cup T$ beats $`\rho(D^*)`$ only if
$`\prod_{t\in T}(1+1/(t-1))>\rho(D^*)/\rho(B)`$. This bounds the smallest element of $T$. We searched
safe primes $p\equiv47\pmod{60}$:

- over $E_8$ (deficit $8.045\cdot10^{-8}$): every LP single below $3.73\cdot10^7$ (10 of them, plus
  12658967), then every second element in its pair and triple window. Apart from the $E_8^+$
  branch, no SMF pair exists in any window;
- over $E_8^+$ (deficit $1.454\cdot10^{-9}$): LP singles up to $2.1\cdot10^9$ (687830867 and the
  five above), then second elements in the pair and triple windows of each. Apart from $`D^*`$, none
  exists.

So every record among sets $E_8\cup T$ with $`\vert T\vert \le3`$ in these windows is an extension of $`D^*`$.

**Prime powers.** The ratio $n/\varphi(n)$ depends only on the radical of $n$, so prime powers
cannot raise $R$ above $\rho$ of the radical; they only change which numbers are least preimages.
For $D_{10}$ ($\rho=2.0449808$, not LP), squaring 3, 5 or 17 does not help: each totient still has a
preimage with $R<1+10^{-14}$.

### Why most SMF extensions fail LP: half merges

All 27 SMF extensions of $`D^*`$ below $10^{12}$ fail LP. The smaller preimages have the shapes
$3\cdot5\cdot X\cdot Y$ or $3\cdot5\cdot d\cdot X\cdot Y$ with $R\approx1.875$. The mechanism is
this. Write $d=2q_d+1$ for the safe primes of $D$, and let $Q$ be the set of the $q_d$. Every
$q\in Q$ is $\equiv23\pmod{30}$. A number $1+2^j\prod_{S}q$ ($S\subseteq Q$) is divisible by 3 or 5
unless $`j\equiv\vert S\vert \pmod4`$. Replacing $17$ by $257=2^8+1$ frees four factors of 2. So for every
$S\subseteq Q$ with $`\vert S\vert \ge5`$,
```math
X_S=1+2^{|S|-4}\prod_{q\in S}q\ \text{prime}\ \Longrightarrow\ \text{the set }(D\setminus(\{17\}\cup S'))\cup\{257,X_S\}\text{ is a smaller preimage,}
```
where $S'$ is the set of primes $d$ with $q_d\in S$. For $`D^*\cup\{p\}`$ there are 64 such $S$
containing $q_p$; for $`E_8^+\cup\{p\}`$ there are 22.

A prime $X_S$ always gives a smaller preimage, since $257/272<1$. The converse held in every case:
among the 553 SMF extensions tested (13 over $E_8^+$, 540 over $`D^*`$), every one with no
prime $X_S$ (33 sets) passed the LP test.

The random model, with $P(X\text{ prime})\approx3.75/\ln X$ for $X$ coprime to 30, predicts LP rates
of 21% over $E_8^+$ (observed 5 of 13) and 3.0–3.8% over $`D^*`$ for $p\in[10^{12},10^{14}]$ (observed
28 of 513, 5.5%, in $(10^{12},10^{13}]$). The model gets the mean right: the mean number of prime
$X_S$ is 3.7 for the 27 extensions of $`D^*`$ below $10^{12}$ (model 3.5) and 3.38 for the 513 in
$(10^{12},10^{13}]$ (model 3.38 at $10^{13}$). But the variance there is 3.87, so the counts are
more spread out than a Poisson law. This fits the excess of LP cases: 5.5% against
$`e^{-3.38}\approx3.4\%`$.

The SMF counts also match the model: it predicted about 33 SMF extensions of $`D^*`$ below $10^{12}$,
and 27 were found.

## 2. Track 1: the barrier for squarefree numbers

### Theorem S (Lean: `erdos51_bridge.lean`)

Let $Q_y$ be the set of primes $q$ such that every prime factor of $q-1$ is at most $y$.

- `mergeFree_prod_smoothShifted`: if $Q_y$ is finite, the product of its odd elements is merge-free.
- `infinite_smoothShifted_of_squarefree`: if $\mathsf H_{\mathrm{sf}}(C)$ holds and
  $\prod_{3\le p\le y}p/(p-1)>C$, then $Q_y$ is infinite.
- `exists_infinite_smoothShifted_of_squarefree`: if $\mathsf H_{\mathrm{sf}}(C)$ holds for some
  $C$, then $Q_y$ is infinite for some $y$.
- `infinite_smoothShifted_seven_of_squarefree`: if $\mathsf H_{\mathrm{sf}}(C)$ holds with
  $C<35/16$, then $Q_7$ is infinite.

*Proof.* Let $`D=Q_y\setminus\{2\}`$ and $n=\prod D$. It is odd and squarefree, so every merge of $n$
is pure: it replaces a block $g\mid n$ by $q=\varphi(g)+1$. Now $\varphi(g)=\prod_{p\mid g}(p-1)$ is
$y$-smooth and even. So if $q$ is prime, then $q\in Q_y$ and $q$ is odd, so $q\in D$ and $q\mid n$.
By Theorem 1.3(c) of the preprint, $n$ is merge-free (the Lean proof uses part (b),
`mergeFree_iff`). Every odd prime $p\le y$ lies in $D$, so $\rho(n)\ge\prod_{3\le p\le y}p/(p-1)$.
This product tends to infinity with $y$, because $\sum1/p$ diverges. $\square$

As far as we know, for every fixed $y$ it is open whether $Q_y$ is infinite: for $y=3$ this is the
question of infinitely many Pierpont primes. So a proof of $\mathsf H_{\mathrm{sf}}(C)$ for any $C$
would settle an open problem. The barrier of the preprint (Theorem 2.4) needs unbounded exponents.
Theorem S does not, because the set of all smooth shifted primes is closed under merges.

**Corrections to `erdos51_preprint.tex`.** These sentences are now false and should change:

- line 61 (abstract): "The argument needs unbounded exponents and does not reach $\Hsf(C)$";
- line 102: "The barrier needs unbounded exponents, so it does not reach the squarefree hypothesis";
- lines 423–424: "For $\Hsf$ … the proof does not apply, and we know no barrier";
- line 766: "for $\Hsf(C)$ we know no such barrier".

**What Theorem S does not reach.** The set $`D=Q_y\setminus\{2\}`$ is merge-free only because each
merge lands back in $D$. It is not SMF. So the weaker statement "$`\rho`$ is bounded on SMF sets",
which $\mathsf H_{\mathrm{sf}}$ implies, has no known barrier.

### Probe: subset products and prime hits

`search_world_record.py probe`. The numbers $1+N_G$ with $`\vert G\vert \ge2`$; "killed" means a prime factor
below 1000. The expected count of primes among the others uses $e^\gamma\ln1000/\ln(1+N_G)$.

| set | $k$ | groups | distinct $N_G$ | killed below 1000 | expected primes | actual |
|---|---|---|---|---|---|---|
| Fermat | 5 | 26 | 26 | 26 (100%) | 0.00 | 0 |
| $E_8$ | 8 | 247 | 247 | 239 (96.8%) | 4.24 | 0 |
| $E_8^+$ | 9 | 502 | 502 | 482 (96.0%) | 8.50 | 0 |
| $`D^*`$ | 10 | 1013 | 1013 | 961 (94.9%) | 17.25 | 0 |
| $D_{10}$ | 10 | 1013 | 1013 | 954 (94.2%) | 21.18 | 0 |

The products $N_G$ are all distinct (the number of distinct subset products is as large as
possible), so coincidences among subset products play no role. About 76% of the groups meet
$`\{3,5\}`$ and are killed by 3 or 5. The remaining groups are killed at about the random rate (79%
for $`D^*`$, against 84% for a random odd number). So the extremal sets are not special in their
killing pattern; they are lucky. The model gives $`D^*`$ a chance of about $3\cdot10^{-8}$ of being
SMF, so such sets appear only in large searches.

Track 1's other goals (subset-product density bounds for SMF sets; the classes "$`d-1`$ smooth",
"bounded energy", "fixed progression") gave nothing provable. A theorem "SMF $\Rightarrow\rho\le C$"
would need a prime among exponentially many numbers $1+N_G$ that form a very sparse multiplicative
set. We know of no method that does this.

## 3. Track 2: algebraic identities

$G$ is *binomially blocked* if $N_G=X^k$ ($k\ge3$ odd, $X\ge2$) or $N_G=4Y^4$ ($Y\ge2$). Then
$1+N_G$ is composite: $X+1\mid X^k+1$, and $4Y^4+1=(2Y^2+2Y+1)(2Y^2-2Y+1)$. By Capelli's theorem
these are the only cases in which $cT^n+1$ is reducible over $\mathbb Q$. The forms
$27Y^6+1=(3Y^2)^3+1$ and similar are among them. $D$ is *algebraically merge-free* (AMF) if every
$G$ with $`\vert G\vert \ge2`$ is binomially blocked.

### Theorem A (rigorous computation: `test_erdos51_algebraic.py bound 60`)

Every AMF set has $\rho(D)<2.0000000065$ (the program's bound is $2.000000006493$). The maximum
below $10^{12}$ is the Fermat set, with $2-2^{-31}$.

*Proof.* Let $d_0=\min D$ and $a_0=d_0-1$. Every pair $`\{d_0,e\}`$ is blocked, so
$`e-1\in L(a_0)=\{N/a_0:N=X^k\text{ or }4Y^4,\ a_0\mid N\}`$.

- For $d_0\le60$, the program lists $L(a_0)$ up to $B$ ($10^{12}$ for $d_0\le20$, $10^9$ up to 200,
  $10^6$ beyond), finds the best AMF subset exactly by branch and bound with rational arithmetic,
  and multiplies by $\exp(T)$, where $T$ is a rigorous bound for $\sum1/b$ over $b\in L(a_0)$,
  $b>B$.
- For $d_0>60$, the bound is $\rho\le(1+1/a_0)\exp(V(a_0))\le1.726$. Here $V$ is an explicit
  decreasing majorant of $\sum_{b\in L(a),b>a}1/b$, valid for $a\ge16$.

Primality enters only to discard candidates $b$ with $b+1$ composite. A wrong verdict can only add
candidates, which raises the bound. The worst case is $d_0=3$: the Fermat set, plus a tail of
$3.5\cdot10^{-9}$. The next cases are $d_0=5$ (1.3475) and $d_0=7$ (1.2006). $\square$

So identities alone give neither a record nor an SMF family with unbounded $\rho$: $\sum1/d$ stays
bounded. (A merge-free family could also let merges land inside $D$, as in Theorem S; Theorem A
does not cover that.)

### Theorem B (proof sketch, not checked by a referee or by Lean)

Fix $z\ge3$. Suppose that for every $G\subseteq D$ with $`\vert G\vert \ge2`$, either $1+N_G$ has a prime factor
$\ell\le z$ with $\ell<1+N_G$, or $G$ is binomially blocked. Then $\rho(D)\le\Phi(z)$, where $\Phi$
depends only on $z$.

*Sketch.* Let $`\Lambda=\operatorname{lcm}\{\ell-1:3\le\ell\le z\}`$. Split $D$ into classes by the
residues of $d$ modulo every prime $\ell\le z$; there are at most $\prod_{\ell\le z}\ell$ classes.
Take $G$ inside one class with $`\vert G\vert =\Lambda`$. For each $\ell$, $N_G\equiv c^{\Lambda}\equiv0$ or
$1\pmod\ell$, where $c\equiv d-1$ is the common residue of the class, so $\ell\nmid1+N_G$. Hence $G$
is binomially blocked. If the class has fewer than $\Lambda$ elements, its $\rho$ is at most that of
the first $\Lambda-1$ odd primes. Otherwise let $G_0$ be the $\Lambda-1$ smallest elements of the
class, $A=N_{G_0}$ and $m=\max G_0-1$, so $A\le m^{\Lambda-1}$. Every further element $e$ has
$e-1\in L(A)$ with $e-1>m$. The bounds behind $V$ give $`\sum_{b\in L(A),\,b>m}1/b\le c(\Lambda)`$,
uniformly in $m$. So each class has $\rho\le F(\Lambda)$, and $\rho(D)\le F(\Lambda)^{\prod\ell}$.
$\square$

So a family that refutes "$`\rho`$ bounded on SMF sets" must be certified by unboundedly large prime
factors or by non-algebraic compositeness. Theorem A is the case $z<3$, with an explicit and nearly
sharp constant.

## 4. Verification status

| claim | status |
|---|---|
| Theorem S (four statements) | Lean, standard axioms only |
| $D_{11}$ is SMF; $`\rho(D^*)<2.044975548608<\rho(D_{11})`$ | Lean, standard axioms only; 2036 certificates by `decide +kernel`; primality of 1470399611987 by a chain of three Lucas certificates (`prime_of_lucas`) |
| $D_{11}$ is LP; $R(\varphi(\prod D_{11}))>2.044975548609$ | Lean, standard axioms only (`isLeast_prod_recordSet11`, `lt_R_recordSet11`, `exists_lt_R`); 4052 certificates and a search of 124 nodes by `decide +kernel` |
| $D_{11}$ (also in Lean) and the other records are LP | three independent exhaustive programs; a positive verdict is a proof given the primality certificates. The independent program, which decides primality exactly, also confirms every non-LP verdict among the SMF survivors |
| the near-records over $E_8^+$ | certified by `search_world_record.py certify` |
| the 28 records are all the records $`D^*\cup\{p\}`$ with $p\le10^{13}$; empty bounded windows | search only: a "prime" verdict of the scanner is not proved, and the search covers only safe primes $\equiv47\pmod{60}$ |
| half-merge mechanism | each instance is checked; the model is heuristic |
| Theorem A | rigorous computation in Python (not Lean); a referee agent checked the code and found no error (exhaustive enumeration of AMF sets for $d_0\le59$, a stress test of the tail bound, a derivation of $V$) |
| Theorem B | proof sketch |

## 5. Files

- `erdos51_bridge.lean`: Theorem S, `prime_of_lucas`, the record set `recordSet11`, its
  least-preimage proof and `exists_lt_R`. No `sorry`.
- `test_erdos51_lp_lean.py`: generates the data of the Lean least-preimage proof and runs its two
  kernel checks in Python.
- `search_world_record.py`: scan driver, both LP programs, certificates, windows, probe.
- `test_erdos51_recordscan.c`: the extension scanner.
- `test_erdos51_lp_independent.py`: the independent least-preimage program (exact primality tests).
- `test_erdos51_algebraic.py`: Track 2 (Theorem A).

Reproduce:

```bash
python3 search_world_record.py certify 3,5,17,47,347,1187,1367,5387,12658967,687830867,1470399611987
```

```bash
python3 search_world_record.py scan 3,5,17,47,347,1187,1367,5387,12658967,687830867 1e12 1.5e12 8
```

```bash
python3 test_erdos51_lp_independent.py 3,5,17,47,347,1187,1367,5387,12658967,687830867,1470399611987
```

```bash
python3 test_erdos51_algebraic.py bound 60
```

## 6. Next steps

1. **Larger records.** One more prime gains about $\rho/p$. A larger gain needs a base other than
   $`D^*`$: an LP set that is closer to the target before its last prime. The half-merge conditions
   say what such a set must avoid. Adding the $X_S$ tests to the scanner would make it report LP
   candidates directly.
2. **Extend the $`D^*`$ scan** past $10^{13}$. The model predicts more records, but each gains less.
3. **Update the preprint.** Done on 2026-12-24: Theorem S is Theorem 2.5 of `erdos51_preprint.pdf`,
   the record is Theorem 4.7 and Proposition 4.8, Theorem A is Proposition 4.2 and Theorem B is
   Proposition 4.3.
4. **Formalise LP.** Done on 2026-12-24 (`isLeast_prod_recordSet11`). The totient $a$ has $4096$
   divisors and $44$ prime candidates $d+1$; the other $4052$ get compositeness certificates. Admitting
   every $d+1$ without a certificate fails: $d=a$ would allow $n=a+1<\prod D_{11}$. The search branches
   on the odd primes of $a$ first and has $124$ nodes.
5. **Theorem B.** Write out the constants and check it, or prove it in Lean.
6. **SMF boundedness.** The only one of these hypotheses with no barrier. It may be worth isolating
   as its own conjecture.
