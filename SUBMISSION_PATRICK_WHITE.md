**To:** Patrick White, *Erdős Problem a Day* / Erdős Problems forum, problem #51

**Subject:** Erdős 51: formalised barrier theorem, bounds 5 and 36 for primorial seeds, next term of A393265

Hello Patrick,

I read your post "A no answer needs smooth shifted primes" (21 October 2026) and worked on Erdős Problem 51 from there. I used Claude for much of the work. **No human expert has read any of it**; agents with fresh context refereed the proofs and programs. Nothing here decides the problem. Here is what we have.

- **Barrier theorem in Lean 4.** The criterion for a finite prime set `S`, with a converse that has a gap: if `Q_S` is infinite then `R(a_K) <= rho(S)(1 - 1/max S)(1 + 2^(1-K))` for infinitely many `K`. No `sorry`; compiles on Lean 4.34.1 with Mathlib. [test_erdos51_barrier.lean](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/test_erdos51_barrier.lean)
- **Valuation balance and forced 21.** An exact criterion for "21 divides every preimage of 4*3^Y*7^Z", also in Lean. [erdos51_valuations.lean](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/erdos51_valuations.lean)
- **Bounds for primorial-type totients** `a = phi(N)`, `N = prod p^e_p`: limsup R <= 5 for 2 <= e_p <= o(log y) (Leshner's bound, with a repaired sieve step); limsup R <= 36 for the squarefree primorial; and a two-stage hybrid (exponent 1 up to y^lambda, at least 2 above) for every lambda < 0.5501. For 0.5501 <= lambda <= 8/9 the method fails. We show exactly which sieve input is missing. The proofs rely on published sieve and prime-number-theorem inputs; we checked their statements, not their proofs. [erdos51_consolidated.pdf](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/erdos51_consolidated.pdf)
- **Next term of OEIS A393265:** 575651577856 = 2^17*23*257*743, found by two exhaustive computations, with R = 2.04482221... above the current last term. I am submitting it to the OEIS. [test_erdos51_lowv2.c](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/test_erdos51_lowv2.c), [test_erdos51_scan.c](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/test_erdos51_scan.c)
- **First totient forcing three odd primes:** 103240 forces 11*59*179 (fibre {116171, 232342}). A census of all totients up to 2*10^8 is in [erdos51_squarefree.pdf](https://github.com/ahaytoumi97/formal-conjectures/blob/1557f7fd0468c155854544bc40268dc664890398/erdos51_squarefree.pdf).

The README with exact reproduction commands is [README_erdos51.md](https://github.com/ahaytoumi97/formal-conjectures/blob/erdos-51/README_erdos51.md).

Could you tell me whether the barrier-theorem formalisation or the A393265 term is useful for the forum? I would be glad to hear of any error in the notes.

Thanks,
Adam Haytoumi
