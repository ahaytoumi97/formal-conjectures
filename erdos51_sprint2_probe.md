# Erdős Problem 51, sprint II: sliding windows and smooth shifted primes

Date: 2026-12-24. Claude (Anthropic) did all the computations and Lean proofs at Adam Haytoumi's
request. No human expert has read this note.

Notation follows `erdos51_preprint.tex`. For a finite set $D$ of odd primes,
$N_G=\prod_{d\in G}(d-1)$ and $\rho(D)=\prod_{d\in D}d/(d-1)$. $D$ is *strongly merge-free* (SMF) if
$1+N_G$ is composite for every $G\subseteq D$ with $`\vert G\vert \ge2`$. Correction (2026-12-24, see
`erdos51_theory.tex`): an earlier version said that LP sets are SMF. That is false. LP sets are only
merge-free: $42653=13\cdot17\cdot193$ is the least preimage of $36864$, and $1+12\cdot16=193$ lies in
the set. So the computed maxima below for SMF sets (windows, $`M(y)`$) do not transfer to LP sets.
Proposition W holds for every set of primes. $P_y$ is the set of odd primes $p$ with $p-1$ $y$-smooth.
$`E_8=\{3,5,17,47,347,1187,1367,5387\}`$ has $\rho(E_8)=2.0449753841$. The record of the previous
sprint is $D_{11}$, with $\rho(D_{11})=2.0449755486$.

Labels:

- **Lean**: checked by Lean, standard axioms only.
- **Proved**: proved in this note, not formalised.
- **Computed**: an exhaustive computation in which every primality and compositeness verdict has a
  certificate.
- **Heuristic**: a model or an estimate, not a proof.

## Summary

1. **Track 1: sliding windows cannot reach 2.05.**
   - *Proved.* Let $X\ge286$. A set of primes in $[X,X^{1+\varepsilon}]$ has
     $\log\rho\le\log(1+\varepsilon)+1/\log^2X+1/(X-1)$. So for $X\ge1000$, $\rho>2.05$ needs
     $\varepsilon>1.005$, even without the SMF condition. A window $[X,2X]$ gives
     $\rho=1+O(1/\log X)$.
   - *Computed.* The best SMF set of primes in $[X_0,X]$ has $\rho=1.5245$ for $X_0=5$
     ($X=10^5$), $1.2848$ for $X_0=7$ and $1.0409$ for $X_0=101$. Among the primes up to
     $2\cdot10^4$:
     - every SMF set with $\rho>1.7684$ contains 3 and 5;
     - every SMF set with $\rho>1.9729$ also contains 17;
     - every SMF set with $\rho>2.0330$ also contains 47.
   - *Heuristic.* A survival model predicts $\rho_{\max}(X_0)-1\asymp\log\log X_0/X_0$. At the
     computed sizes its lower-order terms are as large as its main term, so it does not fix the
     constant. The data give $(\rho_{\max}-1)X_0/\log\log X_0$ between 2.1 and 3.2 for
     $7\le X_0\le101$. In a random sieved model, the true maxima lie between the 30th and 88th
     percentiles of the samples.
2. **Track 2: smooth shifted primes.**
   - *Proved.* Case A ($d-1$ is $y$-smooth) and Case B (the numbers $d-1$ have few prime factors
     in total) are trivial as posed. Without any SMF condition,
     $\log\rho(P_y)\le\frac12\prod_{\ell\le y}\ell/(\ell-1)$. Every finite set of odd primes lies in
     some $P_y$, so a bound uniform in $y$ is the whole problem. Davenport's constant forces
     composite merges, and composite merges cannot bound $\rho$.
   - *Computed.* Let $M(y)$ be the supremum of $\rho$ over SMF subsets of $P_y$. For every
     $y\le73$ we computed the exact maximum below a bound $B$ and a rigorous bound for the primes
     above $B$.
     - $M(3)<2$. The best set below $10^{18}$ is $`\{3,5,17,257,65537,2^{31}3^{10}+1\}`$, and larger
       elements can add at most a factor $1+3.2\cdot10^{-18}$.
     - $M(5)=2.0000000016$.
     - $M(73)<2.04471<\rho(E_8)$. So every SMF set with $\rho\ge\rho(E_8)$ contains a prime $p$
       such that $p-1$ has a prime factor above 73.
   - *Lean.* `erdos51_sprint2.lean` proves three results.
     - Theorem C. Call $D$ a *chain* if every element is $\equiv2$ modulo every smaller element. A
       chain is SMF and has $\rho<(q+1)/(q-1)\le2$, where $q$ is its least element. Chains are
       exactly the sets in which every merge is divisible by one of its own elements.
     - Lemma H. One prime $\ell\ge3$ divides $1+N_G$ for at most half of the subsets $G$.
     - Theorem L. If every merge has a prime factor at most $z$, then $`\vert D\vert `$ and $\rho(D)$ are
       bounded explicitly in terms of $z$. This is the congruence half of Proposition 4.3 of the
       preprint, which was a sketch.
   - *Computed.* Kill profiles of $E_8$ and $D_{11}$:
     - an element of the set divides 78–80% of the merges;
     - a small prime outside the set divides 17%;
     - no merge needs one of the identities $X^k+1$ or $4Y^4+1$;
     - 3–6% of the merges have no prime factor below 1000.

     The element 3 attains the bound of Lemma H, and 5 attains it on $`D\setminus\{3\}`$.
3. **Corrections to the sprint plan.**
   - $`\log(15/8)/\log\rho(E_8)=87.9\%`$. The plan said 86%.
   - The odd Pierpont primes have $\sum1/p=0.951363$. The plan said about 1.13.
   - No search found an SMF set with $\rho>2.05$. This sprint does not change the record.

## 1. Track 1: sliding windows

### 1.1 Windows are too thin (Proved)

**Proposition W.** Let $X\ge286$, $\varepsilon>0$, and let $D$ be a set of primes in
$[X,X^{1+\varepsilon}]$. Then $\log\rho(D)\le\log(1+\varepsilon)+1/\log^2X+1/(X-1)$.

*Proof.* Let $Y=X^{1+\varepsilon}$. Then
$$\log\rho(D)\le\sum_{p\in D}\frac1{p-1}\le\sum_{X\le p\le Y}\frac1p+\sum_{n\ge X}\frac1{n(n-1)}.$$
The second sum is $1/(X-1)$. Rosser and Schoenfeld (1962, Theorem 5) give
$\sum_{p\le x}1/p>\log\log x+B-1/(2\log^2x)$ for $x>1$, and
$\sum_{p\le x}1/p<\log\log x+B+1/(2\log^2x)$ for $x\ge286$. Apply the first bound with
$x\to X^-$. Its right side is continuous in $x$, so $\sum_{p<X}1/p\ge\log\log X+B-1/(2\log^2X)$.
Apply the second bound at $x=Y$. The difference gives
$\sum_{X\le p\le Y}1/p\le\log(\log Y/\log X)+1/\log^2X=\log(1+\varepsilon)+1/\log^2X$. $\square$

For $X\ge1000$ the two error terms add up to at most $0.022$. So $\rho(D)>2.05$ forces
$1+\varepsilon>2.0053$, and as $X\to\infty$ it forces $\varepsilon\ge1.05-o(1)$. So the window must
reach beyond $X^2$, even without the SMF condition. A dyadic window $[X,2X]$ gives
$\log\rho(D)\le\log(1+\log2/\log X)+1/\log^2X+1/(X-1)$. Section 1.2 shows that the SMF
condition cuts the maximum down much further, and Section 1.5 gives a heuristic reason.

### 1.2 Exact maxima in windows (Computed)

`test_erdos51_window_smf.c` is an exact branch and bound over a list of candidate primes. It follows
`test_erdos51_sfsearch.c` of the preprint, with three changes:

- the candidate list is arbitrary;
- some elements can be forced (anchors);
- every merge is decided with a certificate.

A composite gets a prime factor at most 997, the Fermat witness 2, or a Miller–Rabin witness
below 200. A prime gets a Lucas certificate, built from the factorisation of $N_G$. The
certificate trusts that the listed prime factors of each $d-1$ are prime. The driver takes them
from a sieve (windows) or from the primes up to $y$ (Section 2.2).

Every run below reports 0 uncertified numbers, and the depth limit (16 elements) never stopped a
node. The program reproduces the preprint:

- $`\{3,5,17,47,347,1187,1277\}`$, $\rho=2.044701265796$, over the primes up to 2000;
- $E_8$ over the primes up to $2\cdot10^4$.

Mode `reference` of the driver is an independent branch and bound, with sympy primality and no
certificates. It found the same maxima on the windows $[3,1500]$, $[13,1200]$, $[23,1500]$ and
$[53,1000]$.

| $X_0$ | $X$ | $\max\rho$ | best set | $(\rho-1)X_0/\log\log X_0$ |
|---|---|---|---|---|
| 5 | $10^5$ | 1.524493225950 | 5, 7, 37, 107, 137, 4657, 26107 | 5.51 |
| 7 | $10^4$ | 1.284798845573 | 7, 23, 37, 43, 1153, 4937 | 2.99 |
| 11 | $10^4$ | 1.253506653919 | 11, 13, 23, 197, 1193, 4703 | 3.19 |
| 13 | $10^4$ | 1.179022230779 | 13, 19, 59, 107, 257, 5189 | 2.47 |
| 17 | 3000 | 1.150250575333 | 17, 19, 83, 103, 563, 613 | 2.45 |
| 23 | 3000 | 1.106503915513 | 23, 37, 43, 317, 557, 1153 | 2.14 |
| 29 | 3000 | 1.100757117925 | 29, 41, 59, 67, 269, 2797 | 2.41 |
| 31 | 3000 | 1.086307564303 | 37, 41, 43, 173, 733 | 2.17 |
| 53 | 2000 | 1.063347588257 | 53, 59, 71, 107, 587 | 2.43 |
| 101 | 2000 | 1.040875762288 | 101, 103, 113, 193, 223, 563 | 2.70 |

For $X_0=5$, the maximum up to $10^4$ is already 1.524434831909, for the same set without 26107. The
run for $X_0=7$ up to $10^5$ had not finished when this note was written (see Section 5).

### 1.3 The small primes that a large $\rho$ needs (Computed)

The table gives the maximum over SMF sets of primes up to $2\cdot10^4$ that avoid one prime.

| excluded | $\max\rho$ | best set |
|---|---|---|
| 3 | 1.524434831909 | 5, 7, 37, 107, 137, 4657 |
| 5 | 1.768365509950 | 3, 11, 17, 179, 569, 773 |
| 17 | 1.972876197203 | 3, 5, 41, 47, 251, 1601, 14669 |
| 47 | 2.032903415929 | 3, 5, 17, 83, 137, 1373, 17939 |

This gives the thresholds of the summary. The pair $`\{3,5\}`$ carries
$`\log(15/8)/\log\rho(E_8)=87.9\%`$ of $\log\rho(E_8)$.

We also forced 3 and 5 and took the other elements from $[x_1,2\cdot10^4]$:

| $x_1$ | $\max\rho$ | best set |
|---|---|---|
| 19 | 1.972876197203 | the set of the row "17 excluded" |
| 53 | 1.946600492439 | 3, 5, 53, 83, 227, 557, 10601 |
| 101 | 1.922877311641 | 3, 5, 107, 137, 197, 317, 4007 |

Compared with $E_8$, the loss is 0.072 without 17, and 0.098 or 0.122 when every element besides 3
and 5 is at least 53 or 101.

### 1.4 Chains at the bottom (Computed)

In the records, every $`d\in D\setminus\{3,5\}`$ is $\equiv2\pmod{15}$ (Lemma 4.1 of the preprint). So
3 divides every merge that contains 3, and 5 divides every merge that contains 5 but not 3. The next
table forces a prime $q$ and requires every other element to be $\equiv2\pmod q$ (primes up to
$10^4$). The last column drops that requirement.

| $q$ | $\max\rho$, others $\equiv2\pmod q$ | best set | $\max\rho$ over $[q,X]$, no condition |
|---|---|---|---|
| 5 | 1.524434831909 | 5, 7, 37, 107, 137, 4657 | 1.524434831909 |
| 7 | 1.271511369452 | 7, 23, 37, 79, 751, 7499 | 1.284798845573 |
| 11 | 1.201312565450 | 11, 13, 233, 563, 673, 3049, 5953 | 1.253506653919 |
| 13 | 1.129924803922 | 13, 41, 67, 769, 1237, 3733 | 1.179022230779 |
| 17 | 1.131724196655 | 17, 19, 223, 359, 1039, 1787, 4099 | 1.150250575333 ($X=3000$) |

So, among the primes up to $10^4$, the structure "$`q`$ divides every merge that contains $`q`$" is
optimal for $q=5$. Among the primes up to $2\cdot10^4$ it is also optimal for $q=3$, since $E_8$
has it. For $q=7$, 11 and 13 it costs 1.0%, 4.3% and 4.3% of $\rho$, that is, 4.1%, 18.8% and
25.8% of $\log\rho$. The row $q=17$ compares $X=10^4$ with $X=3000$, so it does not measure a cost.

### 1.5 Scaling law (Heuristic)

In the standard model, $1+N_G$ is prime with probability about $B(N_G)/\log N_G$, where
$B(N)=\prod_{\ell\mid N}\ell/(\ell-1)\ge2$ (Section 2.3).

Take $k$ primes in $[X_0,2X_0]$, and use $B\approx2$ and $`\log N_G\approx\vert G\vert \log X_0`$.
- The expected number of prime merges is about
  $\sum_{j\ge2}\binom kj\frac2{j\log X_0}\approx\frac{2^{k+2}}{k\log X_0}$.
- There are about $(X_0/\log X_0)^k/k!$ such sets.
- So the expected number of SMF $k$-sets is about
  $\exp\bigl(k\log(X_0/\log X_0)-\log k!-2^{k+2}/(k\log X_0)\bigr)$. It is large while
  $`2^{k+2}\lesssim k\log X_0\,\bigl(k\log(X_0/\log X_0)-\log k!\bigr)`$.

Asymptotically this allows $`k^*(X_0)\sim2\log_2\log X_0`$ elements near $X_0$. Each adds between
$1/(2X_0)$ and $1/X_0$ to $\log\rho$, and elements far above $X_0$ add much less. So the model
predicts $\rho_{\max}(X_0)-1\asymp\log\log X_0/X_0$. At the computed sizes the lower-order terms
($2\log_2k$, $\log k!$, and $\log\log X_0$ against $\log X_0$) are as large as the main term, so the
model does not fix the constant. The last column of the table in Section 1.2 lies between 2.1 and
3.2 for $7\le X_0\le101$.

The plan asks for the trade-off between the $2^k$ merges and $\sum1/d$. Every element is at least
$X_0$, so $\log\rho\le k/(X_0-1)$. Hence $\rho\ge2.05$ needs $k\ge0.718(X_0-1)$ elements, that is,
at least $2^{0.718(X_0-1)}$ merges. Asymptotically only about $2\log_2\log X_0$ elements survive
near $X_0$. The two counts are compatible only for tiny $X_0$. Let $C_0$ be the threshold of the
plan: the point beyond which no SMF set of primes $\ge X_0$ reaches 2.05. In the computed range
$C_0\le5$, since without 3 the maximum is 1.5245 up to $10^5$. By Section 1.3, among the primes up
to $2\cdot10^4$ a set with $\rho>1.7684$ also needs 5. With 3 and 5, no SMF set that reaches 2.05 is
known either: the record is 2.04498.

### 1.6 The random model (Heuristic, sampled)

This is Heuristic 4.12 of the preprint.

- A number with a prime factor at most 997 is composite.
- A number below $997^2$ without such a factor is prime.
- Any other $n$ is "prime" with probability $e^\gamma\log(1000)/\log n$.

We ran the exact search in this model, with the seeds 1 to 30 or 1 to 40: option `-r` of the C
program, or mode `model` of the Python driver.

| window | samples | model min / median / max | true max | samples below the true max |
|---|---|---|---|---|
| $[3,2\cdot10^4]$ | 40 | 2.044595771 / 2.044595771 / 2.045928577 | 2.044975384 | 88% |
| $[7,10^4]$ | 30 | 1.284480866 / 1.284962159 / 1.287472579 | 1.284798846 | 30% (2 equal) |
| $[17,3000]$ | 30 | 1.150013680 / 1.150194949 / 1.153079884 | 1.150250575 | 60% |

The true maxima lie between the 30th and 88th percentiles of the samples, so the model is a fair
guide to how fast the maxima decay. In 21 of the 40 samples on $[3,2\cdot10^4]$, the maximum of the
model is $`E_8\setminus\{5387\}`$.

### 1.7 Modular cores (Heuristic; not searched)

By Theorem 3.1(a) of the preprint, each prime $\ell\mid Q$ blocks at most one of the sizes
$2,4,8,\dots$ and $3,5,7,11,\dots$ (the odd primes). So a class $c\bmod Q$ never blocks every size,
although it can block infinitely many: $88\bmod595$ blocks every odd multiple of 2, 3 and 4, but
not 5. The primes of a class are also thin. By Mertens' theorem in progressions,
$`\sum_{p\le X,\,p\equiv c\ (Q)}1/p=\log\log X/\varphi(Q)+O_Q(1)`$. The sum diverges (Theorem
3.1(d)), but slowly. For the class $88\bmod595$ we have $\varphi(595)=384$, so reaching $\log2.05$
needs $\log\log X$ of order $384\log2.05\approx276$. The preprint's run over the primes of this
class below $8\cdot10^5$ has $\rho=1.004$. So a modular core cannot carry a large $\rho$ in any
range that can be searched, and this sprint did not search one.

## 2. Track 2: smooth shifted primes

### 2.1 Cases A and B as posed (Proved)

**Proposition A.** For $y\ge2$, $\log\rho(P_y)\le\frac12\prod_{\ell\le y}\ell/(\ell-1)$. Suppose
the numbers $d-1$ ($d\in D$) have at most $R$ distinct prime factors in total. Then
$\log\rho(D)\le\frac12\prod_{i\le R}p_i/(p_i-1)$, where $p_i$ is the $i$-th prime.

*Proof.* $\log\rho\le\sum1/(d-1)$. Let $S$ be the set of primes $\le y$, or the set of primes
dividing $\prod(d-1)$. Each $d-1$ equals $2m$ with $m$ $S$-smooth, and distinct $d$ give distinct
$m$. So $\sum1/(d-1)\le\sum_{m\ S\text{-smooth}}1/(2m)=\frac12\prod_{\ell\in S}\ell/(\ell-1)$. For
$`\vert S\vert \le R`$ the product is largest when $S$ holds the first $R$ primes. $\square$

Neither case uses the SMF condition. The condition matters only uniformly in $y$. Every finite set
$D$ of odd primes lies in $P_y$ for $y=\max D$. So $\sup_yM(y)$ is the supremum of $\rho$ over all
SMF sets.

**Davenport's constant points the wrong way.** Let $r=\pi(y)$, and map $d\in P_y$ to the exponent
vector of $d-1$ modulo 3 in $(\mathbb Z/3)^r$. Olson's theorem gives $D((\mathbb Z/3)^r)=2r+1$.
So any $2r+1$ elements contain a nonempty group $G$ whose vectors sum to zero. Then $N_G=X^3$, and
$1+N_G=(X+1)(X^2-X+1)$ is composite. $G$ has at least two elements: if $d-1=X^3$ with $X\ge2$, then
$d$ is composite. This argument finds composite merges, but bounding $\rho$ on SMF sets needs prime
merges. Theorem A of the previous sprint covers the extreme case in which every merge is composite
by an identity of this kind; it gives $\rho<2.0000000065$.

### 2.2 The maxima $M(y)$ (Computed)

*Method.*

1. **Candidates.** The candidates are all of $P_y\cap[3,B]$: we take every $y$-smooth $m<B$ and
   test $m+1$ with sympy's `isprime`, which is deterministic below $2^{64}$.
2. **Search.** The C program finds the exact maximum $M_B(y)$ over SMF sets of candidates.
3. **Tail.** A rigorous bound $T$ for $`\prod_{p\in P_y,\,p>B}p/(p-1)`$. We enumerate the primes of
   $P_y$ up to a second bound $B'$. Rankin's bound
   $\sum_{m\ge x,\ m\ y\text{-smooth}}1/m\le x^{-\sigma}\prod_{\ell\le y}(1-\ell^{\sigma-1})^{-1}$
   covers the primes beyond $B'$.

A subset of an SMF set is SMF, so $`M_B(y)\le M(y)\le M_B(y)\,T`$.

| $y$ | $B$ | $B'$ | $M_B(y)$ | best set | $T-1\le$ |
|---|---|---|---|---|---|
| 3 | $10^{18}$ | $10^{30}$ | 1.999999999534 | 3, 5, 17, 257, 65537, 126806761930753 | $3.123\cdot10^{-18}$ |
| 5 | $10^{18}$ | $10^{24}$ | 2.000000001558 | 3, 5, 17, 257, 65537, 1049760001, 16875000001 | $5.535\cdot10^{-17}$ |
| 7 | $10^{15}$ | $10^{18}$ | 2.001428530935 | 3, 5, 17, 257, 1373, 1492993, 469762049 | $7.436\cdot10^{-13}$ |
| 11 | $10^{13}$ | $10^{16}$ | 2.001443783706 | 3, 5, 17, 257, 1373, 121001, 35200001 | $2.202\cdot10^{-10}$ |
| 13 | $10^{12}$ | $10^{16}$ | 2.001443783706 | same | $3.441\cdot10^{-9}$ |
| 17 | $10^{11}$ | $10^{14}$ | 2.008585324638 | 3, 5, 17, 137, 1373, 7151, 346529, 1337491457 | $9.609\cdot10^{-8}$ |
| 19 | $10^{11}$ | $10^{14}$ | 2.008585325347 | 3, 5, 17, 137, 1373, 7151, 346529, 908564801 | $2.079\cdot10^{-7}$ |
| 23 | $10^{10}$ | $10^{13}$ | 2.040144022684 | 3, 5, 17, 47, 461, 9521, 231041 | $2.459\cdot10^{-6}$ |
| 29 | $10^{10}$ | $10^{12}$ | 2.040144022684 | same | $1.359\cdot10^{-5}$ |
| 31 | $10^{10}$ | $10^{12}$ | 2.040144023111 | 3, 5, 17, 47, 461, 9521, 231041, 4779533501 | $2.207\cdot10^{-5}$ |
| 37 | $10^9$ | $10^{11}$ | 2.041302730015 | 3, 5, 17, 47, 461, 1481, 584897 | $1.678\cdot10^{-4}$ |
| 41 | $10^9$ | $10^{11}$ | 2.041302779514 | 3, 5, 17, 47, 461, 1481, 584897, 41239277 | $2.380\cdot10^{-4}$ |
| 43 | $10^9$ | $10^{11}$ | 2.041302779514 | same | $3.288\cdot10^{-4}$ |
| 47 | $10^9$ | $10^{11}$ | 2.041302779514 | same | $4.412\cdot10^{-4}$ |
| 53 | $10^9$ | $10^{11}$ | 2.041302811800 | 3, 5, 17, 47, 461, 1481, 584897, 24959609 | $5.755\cdot10^{-4}$ |
| 59 | $10^9$ | $10^{11}$ | 2.041326518614 | 3, 5, 17, 47, 461, 1481, 75521, 8207873 | $7.326\cdot10^{-4}$ |
| 61 | $10^9$ | $10^{11}$ | 2.041326518614 | same | $9.193\cdot10^{-4}$ |
| 67 | $10^9$ | $10^{11}$ | 2.041326518614 | same | $1.133\cdot10^{-3}$ |
| 71 | $10^9$ | $10^{11}$ | 2.041326518614 | same | $1.376\cdot10^{-3}$ |
| 73 | $10^9$ | $10^{11}$ | 2.041326518614 | same | $1.655\cdot10^{-3}$ |

Every run is exhaustive, with 0 uncertified numbers and no node stopped by the depth limit. The
last column is rounded up, as mode `smooth` prints it.

- **$M(3)<2$.** The Fermat primes give $2-2^{-31}$. One more Pierpont prime,
  $2^{31}3^{10}+1=126806761930753$, adds $1.6\cdot10^{-14}$. The gap
  $2-M_B(3)=4.7\cdot10^{-10}$ is far larger than the tail.
- **$M(5)$** exceeds 2 by $1.558\cdot10^{-9}$.
- **The jumps come with new primes.** At $y=7$, $1373=2^2\cdot7^3+1$ enters, and $M$ jumps from
  2.0000000016 to 2.0014. At $y=23$, $47=2\cdot23+1$ enters, and $M$ jumps from 2.0086 to 2.0401.
  From $y=47$ to $y=73$, $M_B(y)$ grows only by $2.4\cdot10^{-5}$, at $y=53$ and $y=59$.
- **Monotonicity.** $M$ is nondecreasing in $y$. So for every $y\le73$,
  $M(y)\le M(73)\le2.041326518614\cdot1.001655<2.04471<\rho(E_8)$. The same holds for $y<79$,
  since $P_y=P_{73}$ there. At $y=73$ the tail uses 93% of the room left below $\rho(E_8)$.
- **Where $M(y)$ overtakes $E_8$.** The largest prime factor of $d-1$ over $d\in E_8$ is
  $2693=(5387-1)/2$, so $E_8\subseteq P_{2693}$. Hence the least $y$ with $M(y)\ge\rho(E_8)$ lies in
  $[79,2693]$.

Mode `certify` checked every best set again. Mode `reference` found the same maxima for $y=5$
($B=10^{24}$), $7$ ($10^{12}$), $11$ ($10^{10}$) and $13$ ($10^9$).

The plan quoted about 1.13 for the sum over the odd Pierpont primes. The odd Pierpont primes up to
$10^{30}$ give $\sum1/p=0.951363173308$. Rankin's bound puts the rest below $1.2\cdot10^{-26}$. The
sum $\sum1/(p-1)$ is
1.206080, and $\log\rho(P_3)$ is 1.064899. None of these is 1.13; $P_5$ gives $\sum1/p=1.166032$.
For the whole sets, $\rho(P_3)=2.900546$, $\rho(P_5)=3.614884$ and $\rho(P_7)=4.129269$.

### 2.3 Why smooth shifted primes are poor (Computed numbers, heuristic reading)

In the standard model, $1+N$ is prime with probability about $B(N)/\log N$, with
$B(N)=\prod_{\ell\mid N}\ell/(\ell-1)$. The reason is that a prime $\ell\mid N$ never divides $1+N$.
Every $N_G$ is even, so $B\ge2$. A product of $y$-smooth numbers is often divisible by many small
primes, and $B$ can reach $\prod_{\ell\le y}\ell/(\ell-1)$, which is 5.21 for $y=13$. The table
gives $B$ over the merges of each set.

| set | primes dividing some $d-1$ | $B$: min / mean / max |
|---|---|---|
| $E_8$ | 2, 23, 173, 593, 683, 2693 | 2.000 / 2.057 / 2.110 |
| best for $y=5$ | 2, 3, 5 | 2.000 / 3.371 / 3.750 |
| best for $y=13$ | 2, 5, 7, 11 | 2.000 / 2.813 / 3.208 |
| best for $y=17$ | 2, 5, 7, 11, 13, 17 | 2.000 / 3.090 / 3.693 |
| best for $y=47$ | 2, 5, 13, 19, 23, 29, 37, 41 | 2.000 / 2.867 / 3.261 |

So, at equal size, a merge of a smooth optimum is on average 1.4 to 1.6 times more likely to be
prime than a merge of $E_8$, in this model. The sizes $\log N_G$ also differ, and this comparison
ignores them. This is the heuristic reason why the records use primes $p=2q+1$. Except for $y=5$,
every set in the table keeps 3 out of every $d-1$. Then $d\equiv2\pmod3$ for all
$`d\in D\setminus\{3\}`$, so 3 divides every merge that contains 3.

### 2.4 Theorem C: chains (Lean)

$D$ is a *chain* if $b\equiv2\pmod a$ for all $a<b$ in $D$. The Fermat primes form a chain
(`isChain_fermat`).

**Theorem C.** Let $D$ be a finite set of integers $\ge3$.

- (a) Let $D$ be a chain. For every $G\subseteq D$ with $`\vert G\vert \ge2`$, $\min G$ divides $1+N_G$ and is
  smaller than it. So $D$ is SMF (`min_dvd_of_isChain`, `not_prime_of_isChain`).
- (b) $D$ is a chain if and only if every $G\subseteq D$ with $`\vert G\vert \ge2`$ has an element dividing
  $1+N_G$ (`selfBlocked_iff_isChain`). The key case is a pair $a<b$:
  $a\mid(a-1)(b-1)+1$ if and only if $b\equiv2\pmod a$, and $b$ never divides it (`dvd_pair_iff`,
  `not_dvd_pair`).
- (c) Let $D$ be a chain of primes with least element $q$. Then
  $(q-1)(\prod D+1)\le(q+1)\prod(p-1)$ (`chain_ceiling_nat`). So $\rho(D)<(q+1)/(q-1)\le2$
  (`ratio_lt_of_isChain`, `ratio_lt_two_of_isChain`).

*Proof of (c).* Induction on the largest element $a$. The smaller elements divide $a-2$, so
$a\ge P+2$, where $P$ is their product. This gives $aP+1\le(P+1)(a-1)$. $\square$

So the sets that certify their own merges are exactly the chains, and a chain never reaches 2.
Every known record starts with the chain $`\{3,5,17\}`$, and 47 breaks it ($47\equiv13\pmod{17}$).

### 2.5 Lemma H: one prime divides at most half of the subsets (Lean)

**Lemma H** (`card_killed_le_half`). Let $\ell\ge3$ be prime and $D$ a finite set of positive
integers. Then at most $`2^{\vert D\vert -1}`$ subsets $G\subseteq D$ have $\ell\mid1+N_G$.

*Proof.*
- If every $d\equiv2\pmod\ell$, then $N_G\equiv1$ and $1+N_G\equiv2\pmod\ell$, so no subset
  qualifies.
- Otherwise pick $a\in D$ with $a\not\equiv2$. The toggle $`G\mapsto G\mathbin\triangle\{a\}`$ maps
  the qualifying subsets injectively to the others, because $a-1\not\equiv1$. $\square$

The bound is sharp. In a chain, the least element $q$ divides $1+N_G$ exactly when $q\in G$; this
remark is not formalised.

- In $D_{11}$, 3 divides $1+N_G$ for every $G$ that contains 3, so it attains the bound.
- 5 divides $1+N_G$ exactly when $G$ contains 5 but not 3. That is $`2^{\vert D\vert -2}`$ subsets, so 5 attains
  the bound on $`D\setminus\{3\}`$.
- Among the merges ($`\vert G\vert \ge2`$), 3 divides $1023=2^{10}-1$ and 5 divides $511=2^9-1$ (Section 2.7).
  Together they take care of three quarters of the 2036 merges.

For merges, Lemma H allows one prime at most $`2^{\vert D\vert -1}`$ of the $`2^{\vert D\vert }-\vert D\vert -1`$ merges, slightly
more than half.

### 2.6 Theorem L: local blocking (Lean)

Let $\Lambda(z)=\prod_{3\le\ell\le z}(\ell-1)$, and let $\pi_{\mathrm{odd}}(z)$ be the number of odd
primes at most $z$.

**Theorem L.** Let $z\ge3$ and let $D$ be a finite set of odd primes. Suppose that for every
$G\subseteq D$ with $`\vert G\vert \ge2`$, $1+N_G$ has a prime factor $\ell\le z$. Then:

- $`\vert D\vert \le K(z)=\pi_{\mathrm{odd}}(z)+(\Lambda(z)-1)\Lambda(z)`$ (`card_le_of_locallyBlocked`);
- $\rho(D)\le\prod_{i<K(z)}(2i+3)/(2i+2)$ (`ratio_le_of_locallyBlocked`, via `ratio_le_of_odd`).

*Proof.* The elements above $z$ are units modulo $M(z)=\prod_{3\le\ell\le z}\ell$, which has
$\Lambda(z)$ unit classes. If $`\vert D\vert >K(z)`$, some class contains $\Lambda(z)$ elements above $z$. Let
$G$ be such a group, in the class $r$. For each odd $\ell\le z$, $\ell-1$ divides $\Lambda(z)$. So
$N_G\equiv(r-1)^{\Lambda(z)}\equiv0$ or $1\pmod\ell$ by Fermat's little theorem, and
$\ell\nmid1+N_G$. Also $1+N_G$ is odd. This contradicts the hypothesis. $\square$

This is the congruence half of Proposition 4.3 of the preprint (Theorem B of the previous sprint),
with explicit constants. It leaves out the algebraic alternative (binomial blocking). The bound is
crude: $K(3)=3$ gives $\rho\le2.1875$, and $K(5)=58$ gives $\rho\le8.65$. Its point is qualitative.
If bounded primes certify every merge, then $\rho$ is bounded. So an unbounded SMF family must use
unboundedly large prime factors.

### 2.7 Kill profiles (Computed)

For each merge ($`\vert G\vert \ge2`$), mode `profile` records the first reason that applies:

1. an element of $D$ divides $1+N_G$;
2. a prime at most 1000 outside $D$ divides it;
3. $N_G=X^k$ ($k\ge3$ odd) or $N_G=4Y^4$;
4. none of these (a large prime factor only).

| set | merges | element of $D$ | small prime outside $D$ | algebraic only | large factor only |
|---|---|---|---|---|---|
| Fermat primes | 26 | 100% | 0 | 0 | 0 |
| $E_8$ | 247 | 80.2% | 16.6% | 0 | 3.2% |
| $D_{11}$ | 2036 | 77.6% | 16.7% | 0 | 5.6% |
| best for $y=13$ | 120 | 60.8% | 31.7% | 0 | 7.5% |
| best for $[7,10^4]$ | 57 | 26.3% | 71.9% | 0 | 1.8% |
| best for $[5,10^5]$ | 120 | 60.8% | 34.2% | 0 | 5.0% |

Merges counted by their least dividing element of $D$:

- $E_8$: 3: 127, 5: 63, 17: 5, 47: 3.
- $D_{11}$: 3: 1023, 5: 511, 17: 31, 47: 13, 1187: 2.

### 2.8 Case C

The plan proposed the large sieve and character sums, to show that the numbers $1+N_G$ are
equidistributed. Lemma H and Theorem L are the rigorous content found here:

- one prime divides $1+N_G$ for at most $`2^{\vert D\vert -1}`$ subsets $G$, about half of the merges;
- merges certified by primes $\le z$ alone bound $`\vert D\vert `$.

The kill profiles show where a bound for SMF sets must work. In the records, 3–6% of the merges
have no prime factor below 1000, and neither identity $X^k+1$ nor $4Y^4+1$ applies to them. A proof
that $\rho$ is bounded on SMF sets must show that some of these merges are prime. That needs primes
in sparse multiplicative sets, like the hypothesis behind Theorem S. We found no route.

## 3. Verification status

| claim | status |
|---|---|
| Proposition W (thin windows) | Proved, from Rosser–Schoenfeld; not formalised |
| Proposition A (Cases A and B); the Davenport remark | Proved, elementary |
| Theorem C, Lemma H, Theorem L | Lean, standard axioms only (`erdos51_sprint2.lean`, no `sorry`) |
| window, exclusion, anchored and chain maxima | Computed: exhaustive, 0 uncertified numbers, depth limit never reached; every best set checked again by `certify`; four windows confirmed by mode `reference` |
| $M(y)$ for $y\le73$ | Computed as above: the maximum below $B$ is exact, and a rigorous tail (Rankin) bounds the rest; exact candidate lists below $2^{64}$; four cases confirmed by mode `reference` |
| $B(N_G)$ table, kill profiles | Computed |
| scaling law, agreement with the random model, modular cores | Heuristic |

A first re-run exposed a race in the Python driver. Two concurrent runs over the same window, with
different options, shared one candidate file. The driver now writes a fresh file for each run and
builds the C helper atomically. The runs in this note either used separate files or were repeated
after the fix, with identical results.

## 4. Files and reproduction

- `test_erdos51_window_smf.c`: the exact branch and bound with certificates (and the random model,
  option `-r`).
- `test_erdos51_window_smf.py`: the driver. Modes `cands-primes`, `cands-smooth`, `window`,
  `smooth`, `tail`, `certify`, `chain`, `model`, `profile` and `reference`.
- `erdos51_sprint2.lean`: Theorems C and L and Lemma H. No `sorry`.

Reproduce (set `TMPDIR` to a scratch directory; the driver builds the C helper there):

```bash
python3 test_erdos51_window_smf.py window 7 1e4
```

```bash
python3 test_erdos51_window_smf.py window 3 2e4 -x 17
```

```bash
python3 test_erdos51_window_smf.py window 53 2e4 -a 3,5
```

```bash
python3 test_erdos51_window_smf.py window 7 1e4 -c 2 7 -a 7
```

```bash
python3 test_erdos51_window_smf.py smooth 47 1e9 1e11
```

```bash
python3 test_erdos51_window_smf.py model 17 3000 30
```

```bash
python3 test_erdos51_window_smf.py profile 3,5,17,47,347,1187,1367,5387
```

```bash
python3 test_erdos51_window_smf.py certify 3,5,17,257,65537,126806761930753
```

```bash
python3 test_erdos51_window_smf.py reference smooth 7 1e12
```

```bash
lake env lean erdos51_sprint2.lean
```

## 5. Next steps

1. **The first $y$ with $M(y)\ge\rho(E_8)$.** It lies in $[79,2693]$. The tail bound grows with
   $y$ and already uses 93% of the room at $y=73$. So $y\ge79$ needs larger $B$, or a tail bound
   that uses the SMF condition.
2. **Theorem B in full.** Add the binomial alternative to Theorem L in Lean, using the bound of
   Theorem A.
3. **The window $[7,10^5]$.** The run had used 70 minutes of CPU time when this note was written,
   and it had not finished.
4. **Boundedness on SMF sets** remains open. This sprint found no route to it.
