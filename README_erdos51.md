# Erdős Problem 51: primorial-type totients

[Erdős Problem 51](https://www.erdosproblems.com/51) asks whether $R(a)=\ell(a)/a$ is unbounded.
Here $a$ is a totient and $\ell(a)=\min\{n:\varphi(n)=a\}$.

This directory holds our results on the seeds $N=\prod_{p\le y}p^{e_p}$, whose totients $a=\varphi(N)$
are natural candidates for large $R$. The note `erdos51_bridge.pdf` treats all totients, through merges.
**Nothing here decides Problem 51.**

**Status.** The work is AI-assisted. No part has been read by a human expert. Agents with fresh
context refereed the proofs and the two C programs; see "Status, checks and gaps" in the consolidated note. The
analytic theorems depend on published sieve and prime-number-theorem inputs (E1–E8 in the note). We
checked their statements, not their proofs. Two agent passes refereed `erdos51_bridge.pdf`; its Section 8 says
how each claim was checked.

Main reference: [`erdos51_consolidated.pdf`](erdos51_consolidated.pdf) (source: `erdos51_consolidated.tex`).
Later notes: [`erdos51_deadzone.pdf`](erdos51_deadzone.pdf), [`erdos51_bridge.pdf`](erdos51_bridge.pdf) and
[`erdos51_moves.pdf`](erdos51_moves.pdf).

## Results

| Result | Statement | Where |
|---|---|---|
| Bound 5 | $\limsup R(\varphi(N))\le 5$ when $2\le e_p\le o(\log y)$. This is Leshner's bound with a repaired proof. The value is $\inf 1/\delta$ from Bombieri–Vinogradov and the linear sieve. | Thm 1(A)–(C) |
| Bound 36 | $\limsup R(\varphi(N_y))\le 36$ for the squarefree primorial $N_y=\prod_{p\le y}p$. More generally $36/(9\lambda-8)$ if exponent 1 holds only on a window at height $y^\lambda$, $\lambda>8/9$. The proof uses carrier primes. | Thm 2 |
| Two-stage hybrid | If $e_p=1$ for $p\le y^\lambda$ and $e_p\ge2$ above, then $\limsup R(\varphi(N))\le C(\lambda)<\infty$ for every $\lambda<\lambda^*=0.5501\ldots$. Here $\lambda^*$ is the root of $\lambda=e(1-\lambda)^2$. Examples: $C(0.4)=37.8$, $C(0.469)=32.3$. | Thm 3 |
| Dead zone | For $\lambda^*\le\lambda\le 8/9$ the method fails, and we isolate why. The proof reduces to one density statement for primes $q\equiv1 \pmod{M_b}$. The dead zone $(y^{\lambda/2-\rho},y^\lambda]$ has logarithmic length close to $\log 2$. The sieve input for it is missing. This is an obstruction to the method, not a counterexample. | Prop. 3, Sect. 6 |
| Dead zone: published inputs | No published level-of-distribution theorem gives the needed asymptotic for the moduli $M_b\sigma$ with a prime $\sigma>y^{1/2}$. Averaged Brun–Titchmarsh bounds would extend Thm 3 to $\lambda<0.5969$, or $\lambda<0.6195$ with a 2025 preprint; this part is a sketch. To close the gap, the union bound needs level $0.8180$ in Lemma 13(i), or $0.6039$ in Lemmas 9 and 13 together. No such level is known. | `erdos51_deadzone.pdf` |
| Merges | A merge replaces a unitary divisor $g$ of an odd $n$ by the prime $\varphi(g)s+1$, where $s$ is taken out of the rest of $n$ ($s\ge2$ if $g$ is prime). It keeps $\varphi$ and makes $n$ smaller. If every odd merge-free $n$ has $n/\varphi(n)\le C$, then $R(a)\le 2C$ for every totient $a$. This hypothesis is stronger than a negative answer, so it is not a reduction. Being merge-free is a finite list of compositeness conditions. The squarefree form of the hypothesis needs $C>2.0449808$, by a strongly merge-free set of ten primes checked in Lean. No odd merge-free $n\le10^8$ has ratio above $2.0413789$. | `erdos51_bridge.pdf`, `erdos51_moves.pdf` (Lean) |
| Enlarged moves | For every family of moves that keep $\varphi$ and make odd numbers smaller, the analogue of the merge-free hypothesis still implies infinitely many primes $q$ with $q-1$ smooth. A residue class that blocks all merges of at most $k$ of its primes needs $\lfloor\log_2k\rfloor+\pi(k)-1$ primes in its modulus, and one with exactly that many exists; so the squarefree hypothesis fails for merges of bounded size. | `erdos51_moves.pdf` (Lean) |
| Barrier theorem | Let $S$ be a finite prime set with every $p-1$ $S$-smooth, $a_K=\varphi(\prod_{p\in S}p^K)$, and $Q_S$ the primes $q\notin S$ with $q-1$ $S$-smooth. If $Q_S$ is finite, every preimage of $a_K$ is divisible by all of $S$ for large $K$, and $R(a_K)=\rho(S)$. If $Q_S$ is infinite, $R(a_K)\le\rho(S)(1-1/\max S)(1+2^{1-K})$ for infinitely many $K$. | Thm 4 (Lean) |
| Forced 21 | Exact criterion for "21 divides every preimage of $4\cdot3^Y7^Z$". There are 144 such pairs with $Y,Z\le200$. | Thm 5 (Lean) |
| OEIS A393265 | The next term is $575\,651\,577\,856=2^{17}\cdot23\cdot257\cdot743$. | Thm 6(a) |
| Forced odd triple | The least totient all of whose preimages are divisible by three fixed odd primes is $103\,240=2^3\cdot5\cdot29\cdot89$. Its preimages are $n$ and $2n$ with $n=11\cdot59\cdot179=116\,171$. | Thm 6(b) |

Not proved: Problem 51 itself, the range $\lambda^*\le\lambda\le 8/9$,
"$\limsup\le 36$ for all $1\le e_p\le o(\log y)$", and the merge-free hypothesis for any $C$. See the
"Not proved" list in the consolidated note and Section 8 of `erdos51_bridge.pdf`.

### A393265

$R(a_6)=3080145/1507328=2.04344707\ldots$ for $a_6=387\,383\,296=2^{16}\cdot23\cdot257$, the last listed term.
For $B=575\,651\,577\,856$: $\ell(B)=1\,177\,105\,133\,055=3\cdot5\cdot17\cdot47\cdot257^2\cdot1487$ and
$R(B)=4580175615/2239889408=2.04482221\ldots$. Every totient $a\le B$ other than $a_6$ and $B$ has $R(a)<R(a_6)$. So $B$ is the next record.

### Forced odd triple

The totient $103\,240$ has fibre $\{116\,171,\ 232\,342\}$. A census of all $29\,395\,153$ totients
$\le2\cdot10^8$ finds $42\,999$ that force three odd primes. The first with four is
$49\,348\,720$, which forces $11\cdot59\cdot179\cdot479$. The census is in `erdos51_squarefree.pdf`.

## Lean 4 formalisations

All three files compile with no error, warning or `sorry` on Lean `v4.36.0` with Mathlib. They are standalone
(`import Mathlib`).

| File | Content |
|---|---|
| [`test_erdos51_barrier.lean`](test_erdos51_barrier.lean) | Barrier theorem and its converse (Thm 4). |
| [`erdos51_valuations.lean`](erdos51_valuations.lean) | Valuation balance (Prop. 2) and the forced-21 criterion (Thm 5). |
| [`erdos51_bridge.lean`](erdos51_bridge.lean) | Merges, the merge-free criterion, the bound $R(a)\le2C$, Theorem 4(a) in full, the barrier for every family of moves, and 2153 compositeness certificates (`erdos51_bridge.pdf`, Section 7; `erdos51_moves.pdf`, Section 6). |

```bash
lake env lean test_erdos51_barrier.lean
lake env lean erdos51_valuations.lean
lake env lean erdos51_bridge.lean
```

Run these in a Lake project that depends on Mathlib, for example this repository. Each takes under a minute.

## Reproduction

All programs run from the repository root. The Python scripts need `sympy`. `test_erdos51_merge.py` also needs
`numpy`, and `test_erdos51_deadzone.py` needs `numpy` and `scipy`.

### Exhaustive computation for A393265 (Thm 6(a))

**Program 1: search over preimages.** Usage: `./test_erdos51_lowv2 XMAX [B T]`, with
`0 <= XMAX <= 62`. The optional `B` and `T` replace the defaults `B = 575651577856` and
`T = R(387383296)`. Give either `XMAX` alone or all three.

```bash
cc -O2 -o test_erdos51_lowv2 test_erdos51_lowv2.c -lm
```

```bash
./test_erdos51_lowv2 9
```

Expected: `nodes 682958, ..., largest q 5039, unresolved 0, exceptions 0`. About 80 seconds.
We reran this on 2026-12-23 and the counts agree.

```bash
./test_erdos51_lowv2 39
```

Expected: `unresolved 0`, and exactly two printed totients, 387383296 and 575651577856, with 20437838 nodes.
About 40 minutes on one core. Since $B<2^{40}$, `XMAX = 39` covers every totient $a\le B$.
The claim holds only if the last line says `unresolved 0` and the program does not stop with `FATAL`.

**Control for Program 1** (exact fractions, and a direct enumeration up to $2\cdot10^6$):

```bash
python3 test_erdos51_lowv2_control.py ./test_erdos51_lowv2
```

**Program 2: scan over totients divisible by 512.** Usage: `./test_erdos51_scan START END`. It reports
only the first `a` in the range with $R(a)>2.0434470798$, and prints `0` if there is none. If the
reported `a` is not `END`, run again from `a + 512`.

```bash
cc -O3 -DSHIFT=9 -o test_erdos51_scan test_erdos51_scan.c -lm
```

```bash
./test_erdos51_scan 512 387383296
```

Expected: `first a with R > 2.04344708: 387383296`. About 4 seconds. We reran this on 2026-12-23.

The rest of the range, in 256 contiguous chunks (about 6.6 CPU hours; add `-fopenmp` to the build to parallelise):

```bash
A6=387383296; B=575651577856; LO=$((A6+512)); LEN=$((B-LO+1))
for i in $(seq 0 255); do
  ./test_erdos51_scan $((LO + i*LEN/256)) $((LO + (i+1)*LEN/256 - 1))
done | grep -v 'R > [0-9.]*: 0 '
```

Expected: one line, with `a = 575651577856`, the last element of the last chunk.

### Forced odd triples (Thm 6(b))

Needs about 6 GB of memory and 2–3 minutes.

```bash
cc -O2 -o triples51 test_erdos51_triples.c && ./triples51 1300000000 6.5 3
```

### Other checks

| Command | Checks |
|---|---|
| `python3 test_erdos51.py` | Exact fibres: powers of 2, totients with a forced divisor, the record chain to 2.0449755486, $a=4\cdot21^{15}$ forcing 21, the seeds $\varphi(210^K)$. |
| `python3 test_erdos51_barrier.py` | Barrier criterion on exact divisor boxes (about 1 min). |
| `python3 test_erdos51_squarefree.py` | Certified bounds on $R(\varphi(N_y))$ for primes $y\le400$, and the carrier construction (about 3 min). |
| `python3 test_erdos51_sparse.py` | Mixed exponents and sparse supports (under 1 min). |
| `python3 test_erdos51_hybrid.py` | Hybrid construction, Thm 3 (about 10 s). |
| `python3 test_erdos51_hybrid_exact.py` | Exact bookkeeping of the proof of Thm 3, written by an independent referee. |
| `python3 test_erdos51_forced_box.py` | Forcing criterion on boxes of smooth totients (about 1 min). |
| `python3 test_erdos51_cover.py` | No covering congruence certifies the forced-21 criterion (about 1 min). |
| `cc -O2 -o sieve51 test_erdos51_sieve.c && ./sieve51 1300000000 6.5` | Brute-force least preimages up to $2\cdot10^8$ (6.5 GB, 25 s). |
| `cc -O2 -o rigid51 test_erdos51_rigid.c -lm` | Exhaustive search over $a=2^Xm$, $m$ odd. Run `./rigid51 lo hi step res U thr maxD`; see the header for an example. |
| `python3 test_erdos51_deadzone.py` | Union-bound thresholds of `erdos51_deadzone.pdf` (about 1 min). |
| `python3 test_erdos51_merge.py merges` | Greedy pure merges, Table 1 of `erdos51_bridge.pdf`; every new prime is proved by Lucas's test (a few minutes). `big` runs all odd primes below $10^5$. |
| `python3 test_erdos51_merge.py absorb` | $\prod_{3\le p\le19}p^{300}$ has no pure merge (also proved in Lean), but a merge with absorption (about 20 s). |
| `python3 test_erdos51_merge.py mergefree` | The record set $D^*$ is strongly merge-free (also proved in Lean); greedy merge-free searches (about 1 min). |
| `python3 test_erdos51_merge.py mfmax` | All $2^{22}$ sets of odd primes $\le83$: 399 merge-free, largest ratio at $\{3,5,17,47\}$ (about 2.5 min). |
| `python3 test_erdos51_merge.py scan` | Merge-free odd $n\le10^8$, with and without prime blocks, and a direct check of the definition for $n<10^5$ (about 20 s). |
| `python3 test_erdos51_moves.py small 100000` | Census of the moves from merge-free $n$ to least odd preimages, Prop. 6(a) of `erdos51_moves.pdf` (under 1 s). `classify 100000000` gives Prop. 6(b). |
| `python3 search_adversarial_sf.py exact 1000000 mod15` | Exact branch and bound for strongly merge-free sets $\{3,5\}\cup E$, $E\subset 2+15\mathbb Z$ (compiles `test_erdos51_sfsearch.c`, needs GMP; about 6 min). `exact 100000 all` searches all odd primes (about 8 min). |
| `python3 search_adversarial_sf.py verify 3,5,17,47,347,1187,1367,5387,378977,57998597` | Certificates for the set $D_{10}$: a factor or a Fermat witness for each of the 1013 candidates. |
| `python3 search_adversarial_sf.py extend 3,5,17,47,347,1187,1367,5387,378977 1e7 1e8` | The primes $p\equiv2\pmod{15}$ that extend $D_9$; every verdict has a proof (about 15 s; $[10^8,10^9]$ takes about 3 min). |
| `python3 search_adversarial_sf.py decay 1e6` | Survival against the random model with local sieving (Sect. 5 of `erdos51_moves.pdf`). `budget 3,5,17,47,347,1187,1367,5387,378977 6 9 20000` gives expected extension counts. |

Notes: all of these are tests of the mathematics, not of Mathlib. The files in `erdos51_leshner_audit.*`,
`erdos51_squarefree.*` and `erdos51_sparse_note.*` are supporting notes, folded into the consolidated note.
`erdos51_deadzone.*`, `erdos51_bridge.*` and `erdos51_moves.*` are later notes, not folded in.

## Files

| File | Content |
|---|---|
| `erdos51_consolidated.{tex,pdf}` | Single reference note (21 pages). |
| `erdos51_leshner_audit.{tex,pdf}` | Audit of Leshner's $\limsup\le5$ bound. |
| `erdos51_squarefree.{tex,pdf}` | Squarefree primorials, forced 21, triple census. |
| `erdos51_sparse_note.{tex,pdf}` | Mixed exponents and thinned supports. |
| `erdos51_deadzone.{tex,pdf}` | What published results give for the dead zone of Prop. 3 (7 pages). |
| `erdos51_bridge.{tex,pdf}` | Merges and merge-free numbers (9 pages). |
| `erdos51_moves.{tex,pdf}` | Enlarged moves, bounded blocks and a larger constant (6 pages). |
| `erdos51_valuations.lean`, `test_erdos51_barrier.lean`, `erdos51_bridge.lean` | Lean 4 files. |
| `test_erdos51*.py`, `test_erdos51*.c`, `search_adversarial_sf.py` | Checks and exhaustive searches. |

Build a note with `tectonic -X compile erdos51_consolidated.tex`.
