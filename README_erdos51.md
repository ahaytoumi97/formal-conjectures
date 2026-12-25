# Erdős Problem 51: primorial-type totients

[Erdős Problem 51](https://www.erdosproblems.com/51) asks whether $R(a)=\ell(a)/a$ is unbounded.
Here $a$ is a totient and $`\ell(a)=\min\{n:\varphi(n)=a\}`$.

This directory holds our results on the seeds $N=\prod_{p\le y}p^{e_p}$, whose totients $a=\varphi(N)$
are natural candidates for large $R$. The preprint `erdos51_preprint.pdf` treats all totients, through merges.
The theory note `erdos51_theory.pdf` asks what a totient with large $R$ must look like, and how a
bounded $R$ relates to primes $q$ with $q-1$ smooth.
**Nothing here decides Problem 51.**

**Status.** The work is AI-assisted. No part has been read by a human expert. Agents with fresh
context refereed the proofs and the two C programs; see "Status, checks and gaps" in the consolidated note. The
analytic theorems depend on published sieve and prime-number-theorem inputs (E1–E8 in the note). We
checked their statements, not their proofs. Two agent passes refereed earlier versions of the merge results;
Section 5.2 of `erdos51_preprint.pdf` says how each claim was checked. For `erdos51_theory.pdf`, AI
referees checked 120 claims of seven research reports and then reviewed the note itself over several
rounds; Appendix B of the note gives the counts. Its citation of Theorem 3.11 of Halberstam and Richert
has not been checked against the book.

Main references:

- [`erdos51_consolidated.pdf`](erdos51_consolidated.pdf) (source: `erdos51_consolidated.tex`): primorial-type
  totients, Theorems 1–6 below.
- [`erdos51_preprint.pdf`](erdos51_preprint.pdf) (source: `erdos51_preprint.tex`): merges, families of moves,
  bounded blocks, strongly merge-free sets, the squarefree barrier and the record $D_{11}$. It merges and
  supersedes the notes `erdos51_bridge.pdf` and `erdos51_moves.pdf`.
- [`erdos51_theory.pdf`](erdos51_theory.pdf) (source: `erdos51_theory.tex`, Lean: `erdos51_theory.lean`): the
  theory note (93 pages). Part I gives unconditional results on witnesses, smooth and rough totients and
  blocking; Part II the conditional equivalences; Part III the open obstructions, the random model and the
  open problems. Every claim carries a status label (Lean, proved, computed, conditional, heuristic, open
  or refuted).

Later note: [`erdos51_deadzone.pdf`](erdos51_deadzone.pdf).

## Results

| Result | Statement | Where |
|---|---|---|
| Bound 5 | $\limsup R(\varphi(N))\le 5$ when $2\le e_p\le o(\log y)$. This is Leshner's bound with a repaired proof. The value is $\inf 1/\delta$ from Bombieri–Vinogradov and the linear sieve. | Thm 1(A)–(C) |
| Bound 36 | $\limsup R(\varphi(N_y))\le 36$ for the squarefree primorial $N_y=\prod_{p\le y}p$. More generally $36/(9\lambda-8)$ if exponent 1 holds only on a window at height $y^\lambda$, $\lambda>8/9$. The proof uses carrier primes. | Thm 2 |
| Two-stage hybrid | If $e_p=1$ for $p\le y^\lambda$ and $e_p\ge2$ above, then $\limsup R(\varphi(N))\le C(\lambda)<\infty$ for every $`\lambda<\lambda^*=0.5501\ldots`$. Here $`\lambda^*`$ is the root of $\lambda=e(1-\lambda)^2$. Examples: $C(0.4)=37.8$, $C(0.469)=32.3$. | Thm 3 |
| Dead zone | For $`\lambda^*\le\lambda\le 8/9`$ the method fails, and we isolate why. The proof reduces to one density statement for primes $q\equiv1 \pmod{M_b}$. The dead zone $(y^{\lambda/2-\rho},y^\lambda]$ has logarithmic length close to $\log 2$. The sieve input for it is missing. This is an obstruction to the method, not a counterexample. | Prop. 3, Sect. 6 |
| Dead zone: published inputs | No published level-of-distribution theorem gives the needed asymptotic for the moduli $M_b\sigma$ with a prime $\sigma>y^{1/2}$. Averaged Brun–Titchmarsh bounds would extend Thm 3 to $\lambda<0.5969$, or $\lambda<0.6195$ with a 2025 preprint; this part is a sketch. To close the gap, the union bound needs level $0.8180$ in Lemma 13(i), or $0.6039$ in Lemmas 9 and 13 together. No such level is known. | `erdos51_deadzone.pdf` |
| Merges | A merge replaces a unitary divisor $g$ of an odd $n$ by the prime $\varphi(g)s+1$, where $s$ is taken out of the rest of $n$ ($s\ge2$ if $g$ is prime). It keeps $\varphi$ and makes $n$ smaller. If every odd merge-free $n$ has $n/\varphi(n)\le C$, then $R(a)\le 2C$ for every totient $a$. This hypothesis is stronger than a negative answer, so it is not a reduction. Being merge-free is a finite list of compositeness conditions. The squarefree form of the hypothesis needs $C>2.0449808$, by a strongly merge-free set of ten primes checked in Lean. No odd merge-free $n\le10^8$ has ratio above $2.0413789$. | `erdos51_preprint.pdf`, Sect. 1 and 4 (Lean) |
| Enlarged moves | For every family of moves that keep $\varphi$ and make odd numbers smaller, the analogue of the merge-free hypothesis still implies infinitely many primes $q$ with $q-1$ smooth. A residue class that blocks all merges of at most $k$ of its primes needs $\lfloor\log_2k\rfloor+\pi(k)-1$ primes in its modulus, and one with exactly that many exists; so the squarefree hypothesis fails for merges of bounded size. | `erdos51_preprint.pdf`, Sect. 2 and 3 (Lean) |
| Squarefree barrier | The squarefree hypothesis $\mathsf H_{\rm sf}(C)$ also implies, for some fixed $y$, infinitely many primes $q$ with $q-1$ $y$-smooth ($y=7$ if $C<35/16$). If only finitely many such primes existed, the product of the odd ones would be squarefree and merge-free. | `erdos51_preprint.pdf`, Thm 2.5 (Lean) |
| Record above $`D^*`$ | $`D_{11}=D^*\cup\{1470399611987\}`$ is strongly merge-free and $\prod D_{11}$ is the least preimage of its totient. So $\sup R\ge\rho(D_{11})=2.0449755486093\ldots$, above Leshner's $`\rho(D^*)=2.0449755486079\ldots`$; the gain is $1.39\cdot10^{-12}$. Lean proves $\sup R>2.044975548609$, the least-preimage property included. A search of $`D^*\cup\{p\}`$ for safe primes $p\equiv47\pmod{60}$ up to $10^{13}$ finds 28 such records. | `erdos51_preprint.pdf`, Thm 4.7 (Lean) and Prop. 4.8 |
| Algebraic identities | If every $1+\prod_{d\in G}(d-1)$ is composite by the identities $X^k+1$ ($k$ odd) or $4Y^4+1$ alone, then $\rho(D)<2.0000000065$; the Fermat primes give $2-2^{-31}$. With congruences modulo the primes up to $z$ as well, a sketch bounds $\rho(D)$ in terms of $z$; the case of congruences alone is proved in Lean, with explicit constants. | `erdos51_preprint.pdf`, Prop. 4.2 (computed) and Prop. 4.3 (sketch); `erdos51_sprint2.lean` (Lean) |
| Chains and smooth shifted primes | A set of primes in which every element is $\equiv2$ modulo every smaller element is strongly merge-free and has $\rho<2$; these are exactly the sets in which an element of each group divides its merge. For every $y\le73$, every strongly merge-free set of primes $p$ with $p-1$ $y$-smooth has $\rho<2.04471<\rho(E_8)$; for $y=3$ (Pierpont primes), $\rho<2$. For $X\ge1000$, a set of primes in $[X,X^{1+\varepsilon}]$ needs $\varepsilon>1$ to reach $\rho=2.05$; the best strongly merge-free set of primes $\ge5$ up to $10^5$ has $\rho=1.5245$. | `erdos51_sprint2_probe.md` (Lean, computed, heuristic) |
| Structure of witnesses | A totient with $R(a)>C$ has $v_2(a)\ge k(C)$, where $k(C)$ is the least $k$ whose primorial ratio exceeds $C$; every preimage has at least $k(C)$ prime factors, and $\tau(a)$ and $a$ have explicit lower bounds. As $C\to\infty$, $\omega(a)\ge\exp((e^{-\gamma}-o(1))C\log\log C/\log C)$. No lower bound on $v_2(a)$, $\omega(a)$ or $\tau(a)$ implies $R(a)>C$, and prime-existence input alone cannot prove $R(a)>C$. | `erdos51_theory.pdf`, Theorem A (Lean and proved) |
| Smooth shifted primes | If $\sup R<\infty$, then the set of primes $q$ with $q-1$ $S$-smooth is infinite for every closed $S$ with $\rho(S)>\sup R$; so $\sup R<3$ forces infinitely many Pierpont primes. The hypothesis that every odd least preimage has ratio at most $C$ gives $\sup R\le2C$. For fixed $y$, at most $(1+\lfloor\log_2(x-1)\rfloor)^{\pi(y)}$ primes $q\le x$ have $q-1$ $y$-smooth. No relativising argument from a true property of these sets that ignores finite changes at each level proves $\sup R<\infty$. | `erdos51_theory.pdf`, Theorem B (Lean and proved) |
| Least preimages need not be strongly merge-free | $42653=13\cdot17\cdot193$ is the least preimage of $36864$, and $1+12\cdot16=193$. So the maxima computed for strongly merge-free sets do not transfer to least preimages. | `erdos51_theory.pdf`, Prop. 4.9 (Lean example $D_{83}$) |
| Barrier theorem | Let $S$ be a finite prime set with every $p-1$ $S$-smooth, $a_K=\varphi(\prod_{p\in S}p^K)$, and $Q_S$ the primes $q\notin S$ with $q-1$ $S$-smooth. If $Q_S$ is finite, every preimage of $a_K$ is divisible by all of $S$ for large $K$, and $R(a_K)=\rho(S)$. If $Q_S$ is infinite, $R(a_K)\le\rho(S)(1-1/\max S)(1+2^{1-K})$ for infinitely many $K$. | Thm 4 (Lean) |
| Forced 21 | Exact criterion for "21 divides every preimage of $4\cdot3^Y7^Z$". There are 144 such pairs with $Y,Z\le200$. | Thm 5 (Lean) |
| OEIS A393265 | The next term is $`575\,651\,577\,856=2^{17}\cdot23\cdot257\cdot743`$. | Thm 6(a) |
| Forced odd triple | The least totient all of whose preimages are divisible by three fixed odd primes is $`103\,240=2^3\cdot5\cdot29\cdot89`$. Its preimages are $n$ and $2n$ with $`n=11\cdot59\cdot179=116\,171`$. | Thm 6(b) |

Not proved: Problem 51 itself, the range $`\lambda^*\le\lambda\le 8/9`$,
"$`\limsup\le 36`$ for all $1\le e_p\le o(\log y)$", the merge-free hypothesis for any $C$, and the boundedness of
$\rho$ on strongly merge-free sets. See the
"Not proved" list in the consolidated note, Section 5.2 of `erdos51_preprint.pdf`, and Section 6.5 of
`erdos51_theory.pdf`, which lists the open problems with their status labels.

### A393265

$R(a_6)=3080145/1507328=2.04344707\ldots$ for $`a_6=387\,383\,296=2^{16}\cdot23\cdot257`$, the last listed term.
For $`B=575\,651\,577\,856`$: $`\ell(B)=1\,177\,105\,133\,055=3\cdot5\cdot17\cdot47\cdot257^2\cdot1487`$ and
$R(B)=4580175615/2239889408=2.04482221\ldots$. Every totient $a\le B$ other than $a_6$ and $B$ has $R(a)<R(a_6)$. So $B$ is the next record.

### Forced odd triple

The totient $`103\,240`$ has fibre $`\{116\,171,\ 232\,342\}`$. A census of all $`29\,395\,153`$ totients
$\le2\cdot10^8$ finds $`42\,999`$ that force three odd primes. The first with four is
$`49\,348\,720`$, which forces $11\cdot59\cdot179\cdot479$. The census is in `erdos51_squarefree.pdf`.

## Lean 4 formalisations

All the files below compile with no error, warning or `sorry` on Lean `v4.36.0` with Mathlib. They are standalone
(`import Mathlib`).

| File | Content |
|---|---|
| [`test_erdos51_barrier.lean`](test_erdos51_barrier.lean) | Barrier theorem and its converse (Thm 4). |
| [`erdos51_valuations.lean`](erdos51_valuations.lean) | Valuation balance (Prop. 2) and the forced-21 criterion (Thm 5). |
| [`erdos51_bridge.lean`](erdos51_bridge.lean) | Merges, the merge-free criterion, the bound $R(a)\le2C$, the barriers for every family of moves and for $\mathsf H_{\rm sf}$, the bounded-block theorem, Lucas's test, and the record $D_{11}$ with its least-preimage proof, so $\sup R>2.044975548609$ (`exists_lt_R`). The kernel checks 8241 compositeness certificates and a search of 124 nodes (`erdos51_preprint.pdf`, Section 5.1). |
| [`erdos51_theory.lean`](erdos51_theory.lean) | The Lean part of `erdos51_theory.pdf`: 161 theorems, among them the two-adic cap, the bridge between least preimages and $\sup R$, the count of smooth shifted primes, and the example $D_{83}$. Only the statements that the note labels Lean are checked; Appendix A of the note indexes the declarations. |
| [`erdos51_sprint2.lean`](erdos51_sprint2.lean) | Chains are strongly merge-free and have $\rho<(q+1)/(q-1)\le2$; they are exactly the self-blocked sets. One prime divides $1+\prod_{d\in G}(d-1)$ for at most half of the subsets $G$. Blocking by the primes up to $z$ bounds $`\lvert D\rvert`$ and $\rho(D)$ (`erdos51_sprint2_probe.md`, Section 2). |

```bash
lake env lean test_erdos51_barrier.lean
lake env lean erdos51_valuations.lean
lake env lean erdos51_bridge.lean
lake env lean erdos51_sprint2.lean
lake env lean erdos51_theory.lean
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
| `python3 test_erdos51_merge.py merges` | Greedy pure merges, Prop. 4.9 and Table 3 of `erdos51_preprint.pdf`; every new prime is proved by Lucas's test (a few minutes). `big` runs all odd primes below $10^5$. |
| `python3 test_erdos51_merge.py absorb` | $\prod_{3\le p\le19}p^{300}$ has no pure merge (also proved in Lean), but a merge with absorption (about 20 s). |
| `python3 test_erdos51_merge.py mergefree` | The record set $`D^*`$ is strongly merge-free (also proved in Lean); greedy merge-free searches (about 1 min). |
| `python3 test_erdos51_merge.py mfmax` | All $2^{22}$ sets of odd primes $\le83$: 399 merge-free, largest ratio at $`\{3,5,17,47\}`$ (about 2.5 min). |
| `python3 test_erdos51_merge.py scan` | Merge-free odd $n\le10^8$, with and without prime blocks, and a direct check of the definition for $n<10^5$ (about 20 s). |
| `python3 test_erdos51_moves.py small 100000` | Census of the moves from merge-free $n$ to least odd preimages, Prop. 2.3(a) of `erdos51_preprint.pdf` (under 1 s). `classify 100000000` gives Prop. 2.3(b). |
| `python3 search_adversarial_sf.py exact 1000000 mod15` | Exact branch and bound for strongly merge-free sets $`\{3,5\}\cup E`$, $E\subset 2+15\mathbb Z$ (compiles `test_erdos51_sfsearch.c`, needs GMP; about 6 min). `exact 100000 all` searches all odd primes (about 8 min). |
| `python3 search_adversarial_sf.py verify 3,5,17,47,347,1187,1367,5387,378977,57998597` | Certificates for the set $D_{10}$: a factor or a Fermat witness for each of the 1013 candidates. |
| `python3 search_adversarial_sf.py extend 3,5,17,47,347,1187,1367,5387,378977 1e7 1e8` | The primes $p\equiv2\pmod{15}$ that extend $D_9$; every verdict has a proof (about 15 s; $[10^8,10^9]$ takes about 3 min). |
| `python3 search_adversarial_sf.py decay 1e6` | Survival against the random model with local sieving (Sect. 4.6 of `erdos51_preprint.pdf`). `budget 3,5,17,47,347,1187,1367,5387,378977 6 9 20000` gives expected extension counts. |
| `python3 search_world_record.py certify 3,5,17,47,347,1187,1367,5387,12658967,687830867,1470399611987` | Full certificate for the record $D_{11}$: primality, 2036 compositeness certificates, and the least-preimage check by two independent programs (about 1 s). |
| `python3 test_erdos51_lp_independent.py 3,5,17,47,347,1187,1367,5387,12658967,687830867,1470399611987` | The least-preimage check by a third program, written independently, with exact primality tests (under 1 s). |
| `python3 search_world_record.py scan 3,5,17,47,347,1187,1367,5387,12658967,687830867 1e12 1.5e12 8` | Extensions of $`D^*`$ by safe primes $p\equiv47\pmod{60}$ (compiles `test_erdos51_recordscan.c`, needs GMP), then the least-preimage test. |
| `python3 test_erdos51_algebraic.py bound 60` | Sets blocked by algebraic identities alone have $\rho<2.0000000065$ (Prop. 4.2 of `erdos51_preprint.pdf`; under 1 s). |
| `python3 test_erdos51_window_smf.py smooth 47 1e9 1e11` | Exact maximum of $\rho$ over strongly merge-free sets of primes $p\le10^9$ with $p-1$ 47-smooth, with certificates and a rigorous tail (compiles `test_erdos51_window_smf.c`, needs GMP; about 30 s). `window`, `model`, `profile` and `certify` give the other tables of `erdos51_sprint2_probe.md`. |
| `python3 test_erdos51_lp_lean.py` | Generates the data of the least-preimage proof in `erdos51_bridge.lean` and runs its two kernel checks in Python: 4052 compositeness certificates and a search of 124 nodes (under 1 s). |
| `python3 search_world_record.py probe` | Subset products and prime hits for $E_8$, $`D^*`$, $D_{10}$ and the Fermat set, Table 6 of `erdos51_preprint.pdf` (under 1 s). |

Notes: all of these are tests of the mathematics, not of Mathlib. The files in `erdos51_leshner_audit.*`,
`erdos51_squarefree.*` and `erdos51_sparse_note.*` are supporting notes, folded into the consolidated note.
`erdos51_deadzone.*` is a later note, not folded in. `erdos51_bridge.*` and `erdos51_moves.*` are merged into
`erdos51_preprint.*`, which supersedes them.

## Files

| File | Content |
|---|---|
| `erdos51_consolidated.{tex,pdf}` | Single reference note (21 pages). |
| `erdos51_leshner_audit.{tex,pdf}` | Audit of Leshner's $\limsup\le5$ bound. |
| `erdos51_squarefree.{tex,pdf}` | Squarefree primorials, forced 21, triple census. |
| `erdos51_sparse_note.{tex,pdf}` | Mixed exponents and thinned supports. |
| `erdos51_deadzone.{tex,pdf}` | What published results give for the dead zone of Prop. 3 (7 pages). |
| `erdos51_preprint.{tex,pdf}` | Merges, move families, bounded blocks, strongly merge-free sets, the squarefree barrier and the record $D_{11}$ (22 pages). Merges and supersedes the next two notes. |
| `erdos51_bridge.{tex,pdf}` | Merges and merge-free numbers (9 pages; superseded by the preprint). |
| `erdos51_moves.{tex,pdf}` | Enlarged moves, bounded blocks and a larger constant (6 pages; superseded by the preprint). |
| `erdos51_typical.{tex,pdf}` | $R(a)$ for almost all totients: every set $`\{R>C\}`$ is empty or has positive lower density, so "$`R(a)\le2+o(1)`$ for almost all totients" is false; exact data up to $1.25\cdot10^8$ and in windows up to $10^{14}$ (13 pages). |
| `erdos51_valuations.lean`, `test_erdos51_barrier.lean`, `erdos51_bridge.lean`, `erdos51_typical.lean`, `erdos51_sprint2.lean`, `erdos51_theory.lean` | Lean 4 files. |
| `erdos51_theory.{tex,pdf}` | The theory note: unconditional results, conditional equivalences and open obstructions (93 pages). |
| `erdos51_breakthrough_probe.md` | Working note of the sprint of 2026-12-24 (the record $D_{11}$, the squarefree barrier, algebraic identities); its results are now in the preprint. |
| `erdos51_sprint2_probe.md` | Working note of the second sprint of 2026-12-24 (sliding windows, smooth shifted primes, chains and local blocking); not yet in the preprint. |
| `test_erdos51*.py`, `test_erdos51*.c`, `search_adversarial_sf.py`, `search_world_record.py` | Checks and searches. |

Build a note with `tectonic -X compile erdos51_consolidated.tex` (likewise for `erdos51_preprint.tex` and `erdos51_theory.tex`).
