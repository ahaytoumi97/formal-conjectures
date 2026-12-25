import Mathlib

/-!
# Erdős Problem 51: unconditional lemmas for the theory note

For a totient `a` let `n_a` be the least `n` with `φ n = a` (`leastPre a`) and put
`R a = n_a / a`.  [Erdős Problem 51](https://www.erdosproblems.com/51) asks whether `R` is
unbounded.  This file accompanies the note `erdos51_theory.tex`.

Write `ratio n = n / φ n`, so `R a = ratio n_a` for a totient `a`, and write `primorialRatio k`
(the note's `P(k)`) for the product of `p / (p - 1)` over the first `k` primes.  Here `v₂` is the
`2`-adic valuation, `ω(n)` the number of distinct prime factors, `τ(n)` the number of divisors and
`π(X)` the number of primes up to `X`.  An integer is `y`-smooth if all its prime factors are at
most `y`.  For a finite set `G` of primes, `N_G = ∏_{d ∈ G} (d - 1)` (in Lean `prodSubOne G`), and
`1 + N_G` is the merge number of `G`.  The set `D_83` of the note is `d83`.

## Basic definitions and lemmas

* `IsTotient`, `leastPre`, `R` and `ratio` are copied verbatim from `erdos51_typical.lean` and keep
  its names.  `primorialRatio k` is the product of `p / (p - 1)` over the first `k` primes.
* `R_le_ratio`: every preimage `m` of `a` gives `R a ≤ ratio m`.
* `ratio_eq_prod`: `ratio m = ∏_{p ∣ m} p / (p - 1)` for `m ≠ 0`.
* `sub_one_dvd_totient`: a prime factor `q` of `m` has `q - 1 ∣ φ m`.
* `totient_prod_primes`: `φ (∏_{d ∈ D} d) = ∏_{d ∈ D} (d - 1)` for a finite set `D` of primes.
* `prod_le_primorialRatio`: a finite set `S` of primes has
  `∏_{p ∈ S} p / (p - 1) ≤ primorialRatio |S|`.

## Even least preimages

* `four_dvd_least_of_even`: an even least preimage of a nonzero totient is divisible by `4`.
* `not_coprime_of_even_least`: if `n_a = 2 ^ e m` with `e ≥ 1` and `m` odd, then no `F < 2 ^ e`
  with `φ F = 2 ^ (e - 1)` is coprime to `m`.

## Divisor-primes, `Π(a)`, subset products, `τ(φ n)` and the size of `a`

* `R_le_divisorPrimeProd`: `R a ≤ Π(a) = ∏_{d ∣ a, d + 1 prime} (d + 1) / d` for a nonzero
  totient `a`.
* `R_le_primorialRatio_card`: `R a ≤ primorialRatio (#{d ∣ a : d + 1 prime})` for a nonzero
  totient `a`.
* `two_pow_card_le_card_divisors`: `2 ^ |S| ≤ τ(m)` for a set `S` of primes dividing `m ≠ 0`.
* `card_image_prod_powerset`: `k` integers, each at least `2`, have at least `1 + k (k + 1) / 2`
  distinct subset products.
* `card_divisors_totient`: if `n ≠ 0` has `k` odd prime factors, then `τ(φ n) ≥ 1 + k (k + 1) / 2`.
* `prod_sub_one_dvd_totient`: `∏_{p ∈ G} (p - 1) ∣ φ n` for every set `G` of prime factors of `n`.
* `prod_primesBelow_sub_one_le`: a set `S` of primes with at least as many elements as there are
  primes below `N` has `∏_{p ∈ S} (p - 1) ≥ ∏_{p < N} (p - 1)`.

## The two-adic cap (Theorem 2.4 of the note)

* `card_primeFactors_le_factorization_two_totient` (Theorem 2.4(a)): `ω(n) ≤ v₂(φ n) + 1` for
  `n ≠ 0`.
* `card_primeFactors_leastPre_le`: `ω(n_a) ≤ v₂(a)` for a nonzero totient `a`.
* `R_le_primorialRatio_factorization_two` (Theorem 2.4(b)): `R a ≤ primorialRatio (v₂(a))` for a
  nonzero totient `a`.
* `factorization_two_totient_of_odd`: `v₂(φ n) = ∑_{p ∣ n} v₂(p - 1)` for odd `n`.
* `prod_le_prod_primesLE`: a set `S` of primes with `|S| ≤ π(X)` has
  `∏_{p ∈ S} p / (p - 1) ≤ ∏_{p ≤ X} p / (p - 1)`.
* `ratio_le_prod_primesLE`: `ω(n) ≤ π(X)` gives `ratio n ≤ ∏_{p ≤ X} p / (p - 1)`.
* `R_le_prod_primesLE` (Theorem 2.4(b), prime-counting form): `π(X) ≥ v₂(a) + 1` gives
  `R a ≤ ∏_{p ≤ X} p / (p - 1)`.
* `primeCounting_lt_of_lt_R` (a weak form of Theorem 2.4(b)): `C < R a` and
  `∏_{p ≤ X} p / (p - 1) ≤ C` give `π(X) < v₂(a) + 1`.
* `two_adic_cap_of_lt_R` (Theorem 2.4(c), combined form): if `a ≠ 0` is a totient, `C < R a`
  and `∏_{p ≤ X} p / (p - 1) ≤ C`, then (i) `π(X) < v₂(a) + 1`,
  (ii) `τ(a) ≥ 1 + π(X) (π(X) + 1) / 2`, (iii) `∏_{p ≤ X} (p - 1) ≤ a`.
* `isTotient_of_lt_R`: `0 ≤ C < R a` forces `a` to be a nonzero totient.

## Odd least preimages

* `leastPre_odd_part`: if `n_a = 2 ^ k u` with `k ≥ 1` and `u` odd, then `u` is the least
  preimage of `φ u`.
* `R_odd_part`: in that case `R a = 2 R (φ u)`.
* `R_le_two_mul_of_oddLeast`: if `R b ≤ C` for every nonzero totient `b` with an odd least
  preimage, then `R a ≤ 2 C` for every nonzero totient `a`.
* `bounded_iff_oddLeast_bounded`: `R` is bounded if and only if it is bounded on the totients with
  an odd least preimage.
* `R_le_two_mul_of_ratio_oddLeast` (Theorem 5.1(b)): if every odd least preimage `n` has
  `ratio n ≤ C`, then `R a ≤ 2 C` for every nonzero totient `a`.
* `R_oddLeast_le_of_R_le`, `ratio_le_of_R_le` (Theorem 5.1(c)): conversely, if `R a ≤ C` for every
  nonzero totient `a`, then `R b ≤ C` whenever `n_b` is odd, and `ratio n ≤ C` for every least
  preimage `n ≠ 0`.
* `bounded_iff_ratio_oddLeast_bounded` (Theorem 5.1(d), first sentence): `R` is bounded if and
  only if `ratio` is bounded on the odd least preimages.

## Smooth fibres and the smooth counting bound

* `smooth_core`: if `a` is `y`-smooth, `φ n = a` and `q` is a prime factor of `n`, then `q - 1` is
  `y`-smooth, and `q ^ 2 ∤ n` when `q > y`.
* `totient_two_three`: `φ (2 ^ A 3 ^ (B + 1)) = 2 ^ A 3 ^ B` for `A ≥ 1`, the preimage behind
  `R (2 ^ A 3 ^ B) ≤ 3`.
* `card_smooth_le`: at most `(⌊log₂ x⌋ + 1) ^ π(y)` integers in `[1, x]` are `y`-smooth.
* `card_prime_smooth_le`: at most `(⌊log₂ (x - 1)⌋ + 1) ^ π(y)` primes `q ≤ x` have `q - 1`
  `y`-smooth.

## Invisibility and the `r`-trick

* `pow_two_of_smooth`: if `q ≥ 2`, `q - 1 ∣ a`, every odd prime factor of `a` exceeds `y` and
  `q - 1` is `y`-smooth, then `q - 1` is a power of `2`.
* `sub_one_eq_two_pow`: if no odd prime `l ≤ y` divides `p - 1` for `p ∈ D`, then every prime
  factor `q` of a preimage of `φ (∏ D)` with `q - 1` `y`-smooth has `q - 1` a power of `2`.
* `exists_invisible`, `exists_invisible_fibre`: for every `y` and `C` there is such a set `D` of
  odd primes, all above `y + 1`, with `∏_{p ∈ D} p / (p - 1) > C`.
* `dvd_of_rtrick`: if an odd prime `r` with `r - 1` not a power of `2` divides `p - 1` for every
  `p ∈ D`, `φ m = ∏_{p ∈ D} (p - 1)`, and every prime factor `q` of `m` lies in `D` or has `q - 1`
  a power of `2`, then every `p ∈ D` divides `m`.

## Local blocking through the Davenport constant

* `exists_prod_eq_one`: in a finite commutative group `H`, every finset of at least `|H|` indices
  has a nonempty subset on which a given map multiplies to `1`.
* `card_le_of_locallyBlocked_davenport`: if `z ≥ 3` and every merge number of at least two
  elements of a set `D` of odd primes has a prime factor `ℓ ≤ z`, then
  `|D| ≤ π_odd(z) + ∏_{5 ≤ ℓ ≤ z} (ℓ - 1)`.

## Combined-blocking lemmas

* `false_of_cyclic_triple`: no primes `3 ≤ x < y < w` satisfy `w ∣ (x - 1)(y - 1) + 1`,
  `y ∣ (x - 1)(w - 1) + 1` and `x ∣ (y - 1)(w - 1) + 1`.
* `not_two_of_dvd_above`: if `u < v` are primes, `3 ≤ u`, `v < c` and `c ∣ (u - 1)(v - 1) + 1`,
  then `c mod v ≠ 2`.
* `rescue_unique`: a prime `β` divides `(c - 1) N + 1` for at most one `c` with `1 ≤ c < β`.
* `not_dvd_of_class_sizes`: let `ℓ` be an odd prime and let `G ≠ ∅` consist of integers `≥ 1`,
  all `≡ r (mod ℓ)` with `ℓ ∤ r`.  If `ℓ - 1` divides `|G|` or `|G| - 1`, then `ℓ ∤ 1 + N_G`.
* `card_filter_mod_ne_two_le` (Lemma 4.27(b)): let `k ≥ 2` and let every subset of size `k` or
  `k + 1` of a set `C` of primes `≥ 3` have an element dividing its merge number.  If `e ∈ C` has
  at least `k - 1` elements of `C` above it, then `e ≡ 2 (mod c)` for all but at most `2 k - 1`
  elements `c < e` of `C`.
* `prod_good_dvd`: for a set `C` of primes `≥ 3`, the product of the `c < e` in `C` with
  `e ≡ 2 (mod c)` divides `e - 2`.

## The 2-power group-size lemma

* `pow_two_pow_ne_neg_one`: for an odd prime `ℓ` with `2 ^ (a + 1) ∤ ℓ - 1`, no `c` in `ZMod ℓ`
  has `c ^ (2 ^ a) = -1`.
* `not_dvd_merge_of_congr`: so `ℓ` does not divide `1 + N_G` for a group `G` of `2 ^ a` integers
  `≥ 1` that are all congruent modulo `ℓ`.

## Caps, closed sets, formal fibres and pair lemmas

For a finite set `D` of odd primes, `φ (∏ D) = N_D`.  The set `D` is *divisor-closed* if every odd
prime `q` with `q - 1 ∣ N_D` lies in `D`, and *anchored* if no element of `D` divides `N_D`.  A set
`T ⊆ D` is a *cover* of `D` if, for every `d ∈ D \ T`, every odd prime factor of `d - 1` lies in
`T`.  Write `ρ(T) = ∏_{q ∈ T} q / (q - 1)`, and let `Ω(m)` count the prime factors of `m` with
multiplicity.  `D` is an *LP set* if `∏ D` is the least preimage of `φ (∏ D)`.  It is a *chain* if
`b ≡ 2 (mod a)` for all `a < b` in `D`, and *pair-blocked* if each pair merge `(a - 1)(b - 1) + 1`
of two elements of `D` is divisible by an element of `D`.

* `prod_fermat_lt_two`: a finite set of odd primes `q` with `q - 1` a power of `2` has
  `∏ q / (q - 1) < 2`.
* `ratio_lt_two_mul_primorialRatio_cardFactors` (odd-part cap): if `φ n = 2 ^ e m` with `m` odd,
  then `ratio n < 2 * primorialRatio (Ω(m) + 1)`.  `R_lt_two_mul_primorialRatio_cardFactors`: if
  `a = 2 ^ e m` with `m` odd, then `R a < 2 * primorialRatio (Ω(m) + 1)`.  The `_ordCompl` forms
  take for `m` the odd part `ordCompl[2] _`.
* `R_two_pow_mul_le_of_prime` (`2`-tower bound): if `1 ≤ j ≤ k` and `2 ^ j b + 1` is prime, then
  `R (2 ^ k b) ≤ 2 + 2 / (2 ^ j b)`.  `not_prime_of_two_add_inv_lt_R` is the contrapositive.
* `isLeast_R_two_tower` (`2`-tower formula): for a totient `a ≠ 0`, `R a` is the least element of
  `{ratio w : w odd, φ w = a} ∪ {2 ratio w : t ≥ 1, w odd, 2 ^ t φ w = a}`.
  `leastPre_eq_sInf_two_tower` is the same formula for `leastPre a`.
* `eq_prod_of_totient_eq_of_closed` (closed odd fibre lemma): if `D` is divisor-closed, then
  `∏ D` is the only odd preimage of `N_D`.
* `eq_prod_toFinset_of_totient_eq_of_finite`: if the set of odd primes `q` with `q - 1` `y`-smooth
  is finite, then its product is the only odd preimage of its totient.
* `infinite_smooth_shifted_primes_of_squarefree_moves` (move barrier): suppose every odd squarefree
  `n` with `ratio n > C` has an odd `m < n` with `φ m = φ n`.  Then there are infinitely many primes
  `q` with `q - 1` `y`-smooth, for every `y` with `∏_{3 ≤ p ≤ y + 1} p / (p - 1) > C`.
  `infinite_smooth_shifted_primes_of_squarefree_odd_preimage` asks only for an odd `m ≠ n`.
* `closed_anchored`: if `D` is divisor-closed and anchored, then `leastPre N_D = ∏ D` and
  `R N_D = ρ(D)`.
* `totient_eq_iff_of_closed`: if `D` is divisor-closed, the preimages of `N_D` are `∏ D` and the
  numbers `2 N_{D \ T} ∏ T` for the covers `T` of `D`.  `isLeast_R_of_closed`: then `R N_D` is the
  least element of `{ρ(D)} ∪ {2 ρ(T) : T a cover of D}`.
* `leastPre_d83`, `R_d83_bounds`: for `D_83 = {3, 5, 17, 167, 257, 2657, 65537}`,
  `leastPre (2 ^ 37 · 83 ^ 2) = ∏ D_83` and `2.0128 < R (2 ^ 37 · 83 ^ 2) < 2.0129`.
  `card_divisors_d83`: `2 ^ 37 · 83 ^ 2` has `114` divisors.
* `exists_LP_not_SMF`: some LP set `D` with `ratio (∏ D) > 2` has a subset `G` with `|G| ≥ 2`
  whose merge number is a prime in `D`.  The witness is `D_83` with `G = {17, 167}`, as
  `16 · 166 + 1 = 2657`.
* `totient_eq_totient_prime_pow_iff` (rigid prime powers): for a prime `p ≡ 11 (mod 12)` and even
  `K ≥ 2`, the preimages of `φ (p ^ K)` are exactly `p ^ K` and `2 p ^ K`.
* `exists_odd_forall_preimage_sq_dvd`: for every `z` there is an odd `n` such that every preimage of
  `φ n` is divisible by `q ^ 2` for a prime `q > z`.
* `formal_fibre`, `formal_fibre_eq_iff` (formal fibres): let every `r ∈ S` satisfy `r ≥ 2` and
  `e r ≥ 1`, and let `∏_{r ∈ S} r ^ (e r - 1) (r - 1) = a ≥ 2`.  Then `∏_{r ∈ S} r ^ (e r) ≥ a + 1`,
  with equality only for `S = {a + 1}` and `e (a + 1) = 1`.
* `two_pow_sub_card_le_card_filter_coprime` (Lemma Q, Lemma 4.14 of the note): let `L` be a set
  of `r` primes `≡ 3 (mod 4)`, and let `|D| = k`.  Then at least `2 ^ (k - r)` sets `G ⊆ D` have
  `1 + N_G` coprime to `∏ L`.  `two_pow_card_le_mul_card_filter_not_dvd` is the general form.
* `sub_one_mul_add_one_add_one_eq_sq`: `(p - 1)(p + 1) + 1 = p ^ 2` for `p ≥ 1`.
  `not_prime_twin_merge`: so the pair merge of twin primes is not prime.
* `not_two_of_dvd_below`, `not_two_of_dvd_between` (pair lemmas (F2) and (F3) of Lemma 4.32): let
  `c ∣ (u - 1)(v - 1) + 1`.  If `u < v` are primes and `c < u`, then `u, v ≢ 2 (mod c)`.  If
  `0 < u < c`, then `v ≢ 2 (mod c)`.
* `isChain_of_pairBlocked_triple`: a pair-blocked set of three odd primes is a chain.
* `isChain_of_pairBlocked_of_isChain_erase` (extension lemma): a pair-blocked set of odd primes that
  is a chain after removing one element is a chain.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.  Check it with `lake env lean erdos51_theory.lean`.
-/

open Finset
open scoped Nat

namespace Erdos51Theory

/-! ## Basic definitions and lemmas

`IsTotient`, `leastPre`, `R` and `ratio` are copied verbatim from `erdos51_typical.lean`. -/

/-- `a` is a value of Euler's function. -/
def IsTotient (a : ℕ) : Prop := ∃ n, φ n = a

/-- The least preimage `n_a = min {n : φ n = a}` (it is `0` when `a` is not a totient). -/
noncomputable def leastPre (a : ℕ) : ℕ := sInf {n : ℕ | φ n = a}

/-- `R a = n_a / a`. -/
noncomputable def R (a : ℕ) : ℝ := (leastPre a : ℝ) / (a : ℝ)

/-- The ratio `n / φ n`. -/
noncomputable def ratio (n : ℕ) : ℝ := (n : ℝ) / (φ n : ℝ)

/-- `primorialRatio k = ∏_{i < k} p_i / (p_i - 1)` over the first `k` primes (`p_0 = 2`). -/
noncomputable def primorialRatio (k : ℕ) : ℝ :=
  ∏ i ∈ range k, ((Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1))

/-- The least preimage of a totient `a` is a preimage: `φ n_a = a`. -/
theorem totient_leastPre {a : ℕ} (ha : IsTotient a) : φ (leastPre a) = a :=
  Nat.sInf_mem (s := {n : ℕ | φ n = a}) ha

/-- The least preimage of `a` is at most every preimage of `a`. -/
theorem leastPre_le {a m : ℕ} (h : φ m = a) : leastPre a ≤ m :=
  Nat.sInf_le (show m ∈ {n : ℕ | φ n = a} from h)

/-- The least preimage of a nonzero totient is nonzero. -/
theorem leastPre_ne_zero {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) : leastPre a ≠ 0 := by
  intro h
  have := totient_leastPre ha
  rw [h, Nat.totient_zero] at this
  exact ha0 this.symm

/-- A preimage that is at most every other preimage is the least preimage. -/
theorem leastPre_eq {b u : ℕ} (hu : φ u = b) (hmin : ∀ m, φ m = b → u ≤ m) : leastPre b = u :=
  le_antisymm (leastPre_le hu) (hmin _ (totient_leastPre ⟨u, hu⟩))

/-- The least preimage of `1` is `1`. -/
theorem leastPre_one : leastPre 1 = 1 :=
  leastPre_eq Nat.totient_one fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hm
    · exact h

/-- `R a ≥ 0` for every `a`. -/
theorem R_nonneg (a : ℕ) : 0 ≤ R a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For a totient `a`, `R a` is the ratio of its least preimage. -/
theorem R_eq_ratio {a : ℕ} (ha : IsTotient a) : R a = ratio (leastPre a) := by
  unfold R ratio
  rw [totient_leastPre ha]

/-- Every preimage bounds `R` from above: `φ m = a` gives `R a ≤ m / φ m`. -/
theorem R_le_ratio {a m : ℕ} (h : φ m = a) : R a ≤ ratio m := by
  unfold R ratio
  subst h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast leastPre_le rfl

/-- Euler's product: `ratio m = ∏_{p ∣ m} p / (p - 1)` for `m ≠ 0`. -/
theorem ratio_eq_prod {m : ℕ} (hm : m ≠ 0) :
    ratio m = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h := Nat.totient_mul_prod_primeFactors m
  have hφ : (0 : ℝ) < φ m := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)
  have hsub : ∀ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  have hpos : ∀ p ∈ m.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  have hc : (φ m : ℝ) * ∏ p ∈ m.primeFactors, (p : ℝ) =
      (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [Finset.prod_congr rfl hsub] at this
    exact this
  rw [Finset.prod_div_distrib]
  unfold ratio
  rw [div_eq_div_iff hφ.ne' (Finset.prod_pos hpos).ne']
  linarith [hc]

/-- The Euler factor `p / (p - 1)` is positive for `p ≥ 2`. -/
theorem factor_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  apply div_pos <;> linarith

/-- The Euler factor `p / (p - 1)` is at least `1` for `p ≥ 2`. -/
theorem one_le_factor {p : ℕ} (hp : 2 ≤ p) : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The Euler factor decreases: `q / (q - 1) ≤ p / (p - 1)` for `2 ≤ p ≤ q`. -/
theorem factor_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (q : ℝ) / ((q : ℝ) - 1) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have h1 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (p : ℝ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `2 ^ ω(n)` divides `φ n` for odd `n`: each odd prime factor `p` contributes the even
factor `p - 1`. -/
theorem two_pow_card_dvd_totient {n : ℕ} (hn : Odd n) : 2 ^ n.primeFactors.card ∣ φ n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hn
  have hconst : 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
  rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization, hconst]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
  exact Dvd.dvd.mul_left ⟨k, by omega⟩ _

/-- A prime factor `q` of `m` has `q - 1 ∣ φ m`, since `q - 1 = φ q` divides `φ m`. -/
theorem sub_one_dvd_totient {m q : ℕ} (hq : q.Prime) (hqm : q ∣ m) : q - 1 ∣ φ m := by
  have h := Nat.totient_dvd_of_dvd hqm
  rwa [Nat.totient_prime hq] at h

/-- The totient of a product of pairwise coprime factors is the product of their totients. -/
theorem totient_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j)) :
    φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have h' : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j) :=
      Set.Pairwise.mono (Finset.coe_subset.2 (Finset.subset_insert a s)) h
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) (by rintro rfl; exact has hj)
    rw [prod_insert has, prod_insert has, Nat.totient_mul hcop, ih h']

/-- The totient of a product of distinct primes: `φ (∏_{d ∈ D} d) = ∏_{d ∈ D} (d - 1)`. -/
theorem totient_prod_primes {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime) :
    φ (∏ d ∈ D, d) = ∏ d ∈ D, (d - 1) := by
  rw [totient_prod _ _ fun d hd d' hd' hne => (Nat.coprime_primes (hD d hd) (hD d' hd')).2 hne]
  exact Finset.prod_congr rfl fun d hd => Nat.totient_prime (hD d hd)

/-- The `i`-th prime `p_i` (with `p_0 = 2`) is at least `2`. -/
theorem nth_prime_two_le (i : ℕ) : 2 ≤ Nat.nth Nat.Prime i :=
  (Nat.prime_nth_prime i).two_le

/-- `primorialRatio (k + 1) = primorialRatio k · p_k / (p_k - 1)`. -/
theorem primorialRatio_succ (k : ℕ) : primorialRatio (k + 1) = primorialRatio k *
    ((Nat.nth Nat.Prime k : ℝ) / ((Nat.nth Nat.Prime k : ℝ) - 1)) := by
  unfold primorialRatio
  rw [Finset.prod_range_succ]

/-- `primorialRatio k ≥ 0`. -/
theorem primorialRatio_nonneg (k : ℕ) : 0 ≤ primorialRatio k :=
  Finset.prod_nonneg fun i _ => (factor_pos (nth_prime_two_le i)).le

/-- `primorialRatio` is monotone: `j ≤ k` gives `primorialRatio j ≤ primorialRatio k`. -/
theorem primorialRatio_mono {j k : ℕ} (h : j ≤ k) : primorialRatio j ≤ primorialRatio k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [primorialRatio_succ]
      have := ih (by omega)
      have h1 := one_le_factor (nth_prime_two_le k)
      have h0 := primorialRatio_nonneg k
      nlinarith
    · rw [show j = k + 1 by omega]

/-- **Rearrangement.** For a finite set `S` of primes,
`∏_{p ∈ S} p / (p - 1) ≤ primorialRatio |S|`: a product of `p / (p - 1)` over `|S|` primes is
largest for the `|S|` smallest primes. -/
theorem prod_le_primorialRatio (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ primorialRatio S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [primorialRatio]
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl M (hlt M h)
    have hM := hS M (Finset.mem_insert_self M S)
    have ih' := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hMS, Finset.card_insert_of_notMem hMS, primorialRatio_succ]
    -- the largest element `M` is at least the `|S|`-th prime
    have hcount : S.card ≤ Nat.count Nat.Prime M := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt p hp),
        hS p (Finset.mem_insert_of_mem hp)⟩
    have hnth : Nat.nth Nat.Prime S.card ≤ M := by
      have := Nat.nth_monotone Nat.infinite_setOfPred_prime hcount
      rwa [Nat.nth_count hM] at this
    have hfac := factor_anti (nth_prime_two_le S.card) hnth
    have hpos : 0 ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => (factor_pos (hS p (Finset.mem_insert_of_mem hp)).two_le).le
    have hfM := factor_pos hM.two_le
    calc (M : ℝ) / ((M : ℝ) - 1) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (M : ℝ) / ((M : ℝ) - 1) * primorialRatio S.card := mul_le_mul_of_nonneg_left ih' hfM.le
      _ ≤ ((Nat.nth Nat.Prime S.card : ℝ) / ((Nat.nth Nat.Prime S.card : ℝ) - 1)) *
            primorialRatio S.card :=
          mul_le_mul_of_nonneg_right hfac (primorialRatio_nonneg _)
      _ = primorialRatio S.card *
            ((Nat.nth Nat.Prime S.card : ℝ) / ((Nat.nth Nat.Prime S.card : ℝ) - 1)) :=
          mul_comm _ _

/-! ## Even least preimages -/

/-- An even least preimage of a nonzero totient is divisible by `4`: if it were `2 m` with `m` odd,
then `m` would be a smaller preimage. -/
theorem four_dvd_least_of_even {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (h : Even (leastPre a)) : 4 ∣ leastPre a := by
  obtain ⟨m, hm⟩ := h
  have hn := totient_leastPre ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact leastPre_ne_zero ha ha0 (by omega)
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨j, rfl⟩ := he
    exact ⟨j, by omega⟩
  · exfalso
    have h2 : φ m = a := by
      rw [← hn, hm, ← two_mul, Nat.totient_two_mul_of_odd ho]
    have := leastPre_le h2
    omega

/-- If `n_a = 2 ^ e m` with `e ≥ 1` and `m` odd, then no `F < 2 ^ e` with `φ F = 2 ^ (e - 1)` is
coprime to `m`: otherwise `F m` would be a smaller preimage of `a`.  For `e = 2` take `F = 3`: an
even least preimage `4 m` has `3 ∣ m`. -/
theorem not_coprime_of_even_least {a e m F : ℕ} (ha : IsTotient a) (he : 1 ≤ e)
    (hnm : leastPre a = 2 ^ e * m) (hm : Odd m) (hFφ : φ F = 2 ^ (e - 1)) (hFlt : F < 2 ^ e)
    (hcop : Nat.Coprime F m) : False := by
  have hm0 : 0 < m := hm.pos
  have hcop2 : Nat.Coprime (2 ^ e) m := (Nat.coprime_two_left.2 hm).pow_left e
  have hφ : φ (F * m) = a := by
    rw [Nat.totient_mul hcop, hFφ, ← totient_leastPre ha, hnm, Nat.totient_mul hcop2,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have := leastPre_le hφ
  rw [hnm] at this
  have : F * m < 2 ^ e * m := Nat.mul_lt_mul_of_pos_right hFlt hm0
  omega

/-! ## Divisor-primes, `Π(a)`, subset products, `τ(φ n)` and the size of `a` -/

/-- The factor `(d + 1) / d` of the divisor-prime product `Π(a)`. -/
noncomputable def dfac (d : ℕ) : ℝ := ((d : ℝ) + 1) / (d : ℝ)

/-- **`R(a) ≤ Π(a)`.** For a nonzero totient `a`, `R a ≤ ∏_{d ∣ a, d + 1 prime} (d + 1) / d`:
every prime factor `p` of a preimage of `a` has `p - 1 ∣ a`. -/
theorem R_le_divisorPrimeProd {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) :
    R a ≤ ∏ d ∈ a.divisors.filter (fun d => (d + 1).Prime), dfac d := by
  set n := leastPre a
  have hn0 : n ≠ 0 := leastPre_ne_zero ha ha0
  have hφn : φ n = a := totient_leastPre ha
  rw [R_eq_ratio ha, ratio_eq_prod hn0]
  set T : Finset ℕ := a.divisors.filter (fun d => (d + 1).Prime)
  set img : Finset ℕ := n.primeFactors.image (fun p : ℕ => p - 1)
  -- the map `p ↦ p - 1` sends the prime factors of `n` into `T`
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    have h2 := (Nat.prime_of_mem_primeFactors hq).one_lt
    simp only at hpq
    omega
  have himg : img ⊆ T := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, ha0⟩, ?_⟩
    · rw [← hφn]; exact sub_one_dvd_totient hpp (Nat.dvd_of_mem_primeFactors hp)
    · rw [Nat.sub_add_cancel hpp.one_lt.le]; exact hpp
  have hrw : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = ∏ d ∈ img, dfac d := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    unfold dfac
    rw [Nat.cast_sub h1.le, Nat.cast_one]
    ring_nf
  rw [hrw]
  -- every factor over `T` is at least `1`
  have hge : ∀ d ∈ T, (1 : ℝ) ≤ dfac d := by
    intro d hd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at hd
      simp [T] at hd
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    unfold dfac
    rw [le_div_iff₀ this]
    linarith
  rw [← Finset.prod_sdiff himg]
  have h1 : 1 ≤ ∏ d ∈ T \ img, dfac d :=
    Finset.one_le_prod₀ fun d hd => hge d (Finset.mem_sdiff.1 hd).1
  have h2 : 0 ≤ ∏ d ∈ img, dfac d :=
    Finset.prod_nonneg fun d hd => le_trans zero_le_one (hge d (himg hd))
  nlinarith

/-- **Counting divisor-primes.** For a nonzero totient `a`, `R a ≤ primorialRatio N` with
`N = #{d ∣ a : d + 1 prime}`.  So `R a > C` forces `primorialRatio N > C`. -/
theorem R_le_primorialRatio_card {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) :
    R a ≤ primorialRatio (a.divisors.filter (fun d => (d + 1).Prime)).card := by
  set T : Finset ℕ := a.divisors.filter (fun d => (d + 1).Prime)
  set U : Finset ℕ := T.image (fun d : ℕ => d + 1)
  have hinj : Set.InjOn (fun d : ℕ => d + 1) (T : Set ℕ) := fun x _ y _ h => by
    simp only at h; omega
  have hT : ∏ d ∈ T, dfac d = ∏ p ∈ U, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro d _
    unfold dfac
    push_cast
    ring_nf
  have hU : ∀ p ∈ U, p.Prime := fun p hp => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hp
    exact (Finset.mem_filter.1 hd).2
  calc R a ≤ ∏ d ∈ T, dfac d := R_le_divisorPrimeProd ha ha0
    _ = ∏ p ∈ U, ((p : ℝ) / ((p : ℝ) - 1)) := hT
    _ ≤ primorialRatio U.card := prod_le_primorialRatio U hU
    _ = primorialRatio T.card := by rw [Finset.card_image_of_injOn hinj]

/-- `2 ^ |S| ≤ τ(m)` for every set `S` of primes dividing `m ≠ 0`.  With `S` a set of private
primes (one prime factor of `p - 1` for each prime `p` of `n`, dividing no other `q - 1`), this is
the private-prime lemma `τ(φ n) ≥ 2 ^ |S|`. -/
theorem two_pow_card_le_card_divisors {m : ℕ} (hm : m ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ m) : 2 ^ S.card ≤ m.divisors.card := by
  have hsub : S ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.2 ⟨(hS p hp).1, (hS p hp).2, hm⟩
  rw [Nat.card_divisors hm]
  calc 2 ^ S.card ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num)
        (Finset.card_le_card hsub)
    _ = ∏ _p ∈ m.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
        apply Finset.prod_le_prod
        intro p hp
        have : 1 ≤ m.factorization p :=
          (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm
            (Nat.dvd_of_mem_primeFactors hp)
        omega

/-- **Subset products.** A finite set `S` of `k` integers, each at least `2`, has at least
`1 + k (k + 1) / 2` distinct subset products: `2 + k (k + 1) ≤ 2 · #{∏ G : G ⊆ S}`.
Let `M` be the largest element.  The `k - 1` products `∏ (S \ {x})` with `x ≠ M`, together with
`∏ S`, are `k` distinct numbers.  Each exceeds `∏ (S \ {M})`, so each is new compared with the
subset products of `S \ {M}`. -/
theorem card_image_prod_powerset {S : Finset ℕ} (hS : ∀ x ∈ S, 2 ≤ x) :
    2 + S.card * (S.card + 1) ≤ 2 * (S.powerset.image fun G => ∏ x ∈ G, x).card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M s hlt ih =>
    have hMs : M ∉ s := fun h => lt_irrefl M (hlt M h)
    have hs2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hS x (Finset.mem_insert_of_mem hx)
    have hM2 : 2 ≤ M := hS M (Finset.mem_insert_self M s)
    have hpos : ∀ t ⊆ s, 0 < ∏ x ∈ t, x := fun t ht =>
      Finset.prod_pos fun x hx => by have := hs2 x (ht hx); omega
    have herase : ∀ y ∈ s, y * ∏ x ∈ s.erase y, x = ∏ x ∈ s, x := fun y hy =>
      Finset.mul_prod_erase s (fun x => x) hy
    have hold : ∀ d ∈ s.powerset.image (fun G => ∏ x ∈ G, x), d ≤ ∏ x ∈ s, x := by
      intro d hd
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hd
      exact Nat.le_of_dvd (hpos s subset_rfl)
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 hG))
    have hnew : ∀ d ∈ insert (M * ∏ x ∈ s, x) (s.image fun y => M * ∏ x ∈ s.erase y, x),
        ∏ x ∈ s, x < d := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · have := hpos s subset_rfl
        nlinarith
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hd
        have h1 := herase y hy
        have h2 := hlt y hy
        have h3 := hpos (s.erase y) (Finset.erase_subset y s)
        nlinarith
    have hdisj : Disjoint (s.powerset.image fun G => ∏ x ∈ G, x)
        (insert (M * ∏ x ∈ s, x) (s.image fun y => M * ∏ x ∈ s.erase y, x)) :=
      Finset.disjoint_left.2 fun d hd hdN => absurd (hold d hd) (not_le.2 (hnew d hdN))
    have hinj : Set.InjOn (fun y => M * ∏ x ∈ s.erase y, x) (s : Set ℕ) := by
      intro y hy z hz h
      have h1 : ∏ x ∈ s.erase y, x = ∏ x ∈ s.erase z, x :=
        Nat.eq_of_mul_eq_mul_left (by omega) h
      have h2 := herase y hy
      have h3 := herase z hz
      rw [h1] at h2
      exact Nat.eq_of_mul_eq_mul_right (hpos (s.erase z) (Finset.erase_subset z s))
        (h2.trans h3.symm)
    have hnotmem : M * ∏ x ∈ s, x ∉ s.image fun y => M * ∏ x ∈ s.erase y, x := by
      intro h
      obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.1 h
      have h1 : ∏ x ∈ s.erase y, x = ∏ x ∈ s, x := Nat.eq_of_mul_eq_mul_left (by omega) hyeq
      have h2 := herase y hy
      have h3 := hs2 y hy
      have h4 := hpos (s.erase y) (Finset.erase_subset y s)
      nlinarith
    have hsub : (s.powerset.image fun G => ∏ x ∈ G, x) ∪
        insert (M * ∏ x ∈ s, x) (s.image fun y => M * ∏ x ∈ s.erase y, x) ⊆
        (insert M s).powerset.image fun G => ∏ x ∈ G, x := by
      intro d hd
      rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hd
        exact Finset.mem_image.2 ⟨G, Finset.mem_powerset.2
          ((Finset.mem_powerset.1 hG).trans (Finset.subset_insert M s)), rfl⟩
      · rcases Finset.mem_insert.1 hd with rfl | hd
        · exact Finset.mem_image.2 ⟨insert M s, Finset.mem_powerset_self _, Finset.prod_insert hMs⟩
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hd
          exact Finset.mem_image.2 ⟨insert M (s.erase y), Finset.mem_powerset.2
            (Finset.insert_subset_insert M (Finset.erase_subset y s)),
            Finset.prod_insert fun h => hMs (Finset.mem_of_mem_erase h)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injOn hinj] at hcard
    rw [Finset.card_insert_of_notMem hMs]
    have := ih hs2
    nlinarith

/-- `∏_{p ∣ n} (p - 1)` divides `φ n`. -/
theorem prod_primeFactors_sub_one_dvd_totient (n : ℕ) :
    ∏ p ∈ n.primeFactors, (p - 1) ∣ φ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => dvd_mul_left _ _

/-- For a set `G` of prime factors of `n`, `∏_{p ∈ G} (p - 1)` divides `φ n`. -/
theorem prod_sub_one_dvd_totient {n : ℕ} {G : Finset ℕ} (hG : G ⊆ n.primeFactors) :
    ∏ p ∈ G, (p - 1) ∣ φ n := by
  have hpr : ∀ p ∈ G, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hG hp)
  rw [← totient_prod_primes hpr]
  apply Nat.totient_dvd_of_dvd
  exact dvd_trans (Finset.prod_dvd_prod_of_subset G n.primeFactors (fun p => p) hG)
    (Nat.prod_primeFactors_dvd n)

/-- **`τ(φ n)` from subset products.** If `n ≠ 0` has `k` odd prime factors, then `φ n` has at
least `1 + k (k + 1) / 2` divisors; the statement is `2 + k (k + 1) ≤ 2 τ(φ n)`.  The numbers
`p - 1` over the odd prime factors `p` are distinct and at least `2`, and each of their subset
products divides `φ n`. -/
theorem card_divisors_totient {n : ℕ} (hn : n ≠ 0) :
    2 + (n.primeFactors.filter Odd).card * ((n.primeFactors.filter Odd).card + 1) ≤
      2 * (φ n).divisors.card := by
  have hinj : Set.InjOn (fun p => p - 1) (n.primeFactors.filter Odd : Set ℕ) := by
    intro p hp q hq h
    have hp1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).one_lt
    have hq1 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).one_lt
    simp only at h
    omega
  have hS2 : ∀ x ∈ (n.primeFactors.filter Odd).image (fun p => p - 1), 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hpn, ⟨j, hj⟩⟩ := Finset.mem_filter.1 hp
    have := (Nat.prime_of_mem_primeFactors hpn).two_le
    omega
  have hmain := card_image_prod_powerset hS2
  rw [Finset.card_image_of_injOn hinj] at hmain
  refine hmain.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro d hd
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hd
  refine Nat.mem_divisors.2 ⟨?_, (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'⟩
  calc ∏ x ∈ G, x ∣ ∏ x ∈ (n.primeFactors.filter Odd).image (fun p => p - 1), x :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.1 hG)
    _ = ∏ p ∈ n.primeFactors.filter Odd, (p - 1) := Finset.prod_image hinj
    _ ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ ∣ φ n := prod_primeFactors_sub_one_dvd_totient n

/-- Initial segments of primes minimise `∏ (p - 1)`: if `S` is a set of primes with at least as
many elements as there are primes below `N`, then `∏_{p < N} (p - 1) ≤ ∏_{p ∈ S} (p - 1)`. -/
theorem prod_primesBelow_sub_one_le (N : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hcard : (Nat.primesBelow N).card ≤ S.card) :
    ∏ p ∈ Nat.primesBelow N, (p - 1) ≤ ∏ p ∈ S, (p - 1) := by
  induction N generalizing S with
  | zero =>
    rw [Nat.primesBelow_zero, Finset.prod_empty]
    have hpos : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp => by
      have := (hS p hp).two_le
      omega
    omega
  | succ N ih =>
    rw [Nat.primesBelow_succ] at hcard ⊢
    split_ifs at hcard ⊢ with hN
    · have hNT := Nat.notMem_primesBelow N
      rw [Finset.card_insert_of_notMem hNT] at hcard
      rw [Finset.prod_insert hNT]
      have hq : ∃ q ∈ S, N ≤ q := by
        by_contra h
        push Not at h
        have hsub : S ⊆ Nat.primesBelow N := fun p hp =>
          Nat.mem_primesBelow.2 ⟨h p hp, hS p hp⟩
        have := Finset.card_le_card hsub
        omega
      obtain ⟨q, hqS, hNq⟩ := hq
      rw [← Finset.mul_prod_erase S _ hqS]
      have hcard' : (Nat.primesBelow N).card ≤ (S.erase q).card := by
        rw [Finset.card_erase_of_mem hqS]
        omega
      exact Nat.mul_le_mul (by omega) (ih (fun p hp => hS p (Finset.mem_of_mem_erase hp)) hcard')
    · exact ih hS hcard

/-! ## The two-adic cap (Theorem 2.4 of the note) -/

/-- **Theorem 2.4(a).** `ω(n) ≤ v₂(φ n) + 1` for `n ≠ 0`.  Write `n = 2 ^ e m` with `m` odd.  Then
`ω(n) ≤ ω(m) + 1`, and `2 ^ ω(m) ∣ φ m ∣ φ n`. -/
theorem card_primeFactors_le_factorization_two_totient {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.card ≤ (φ n).factorization 2 + 1 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  have hsub : (2 ^ e * m).primeFactors ⊆ insert 2 m.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases hpp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hp) with h | h
    · exact Finset.mem_insert.2
        (Or.inl ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 (hpp.dvd_of_dvd_pow h)))
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hpp, h, hm0⟩)
  have h1 : (2 ^ e * m).primeFactors.card ≤ m.primeFactors.card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hφ : φ (2 ^ e * m) ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  have hdvd : 2 ^ m.primeFactors.card ∣ φ (2 ^ e * m) :=
    (two_pow_card_dvd_totient hm).trans (Nat.totient_dvd_of_dvd (dvd_mul_left _ _))
  have h2 : m.primeFactors.card ≤ (φ (2 ^ e * m)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hφ).1 hdvd
  omega

/-- **The `2`-adic cap for least preimages.** The least preimage of a nonzero totient `a` has at
most `v₂(a)` distinct prime factors.  (Every preimage has at most `v₂(a) + 1`, by
`card_primeFactors_le_factorization_two_totient`.) -/
theorem card_primeFactors_leastPre_le {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) :
    (leastPre a).primeFactors.card ≤ a.factorization 2 := by
  set n := leastPre a with hn_def
  have hn0 : n ≠ 0 := leastPre_ne_zero ha ha0
  have hφn : φ n = a := totient_leastPre ha
  -- it suffices to show `2 ^ ω(n) ∣ a`
  suffices hdvd : 2 ^ n.primeFactors.card ∣ a from
    (Nat.prime_two.pow_dvd_iff_le_factorization ha0).1 hdvd
  rcases Nat.even_or_odd n with hev | hodd
  · -- `n = 2^e m` with `m` odd and `e ≥ 2`
    have h4 : 4 ∣ n := four_dvd_least_of_even ha ha0 hev
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hm
    have he2 : 2 ≤ e := by
      by_contra hlt
      have hlt : e < 2 := not_le.1 hlt
      interval_cases e
      · rw [hnm, pow_zero, one_mul] at h4
        exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h4))
      · rw [hnm, pow_one] at h4
        have : 2 ∣ m := by omega
        exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 this)
    have hcop : Nat.Coprime (2 ^ e) m := (Nat.coprime_two_left.2 hm).pow_left e
    have hpf : n.primeFactors = insert 2 m.primeFactors := by
      rw [hnm, Nat.primeFactors_mul (pow_ne_zero _ two_ne_zero) hm0,
        Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
      rfl
    have h2notin : 2 ∉ m.primeFactors := by
      intro h2
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors h2))
    have hcard : n.primeFactors.card = m.primeFactors.card + 1 := by
      rw [hpf, Finset.card_insert_of_notMem h2notin]
    have hφ : a = 2 ^ (e - 1) * φ m := by
      rw [← hφn, hnm, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    rw [hcard, hφ, pow_succ, mul_comm (2 ^ m.primeFactors.card) 2]
    apply mul_dvd_mul _ (two_pow_card_dvd_totient hm)
    exact dvd_pow_self 2 (by omega)
  · rw [← hφn]
    exact two_pow_card_dvd_totient hodd

/-- **The `2`-adic budget.** For odd `n`, `v₂(φ n) = ∑_{p ∣ n} v₂(p - 1)`.  So an odd least
preimage `n_a` satisfies `∑_{p ∣ n_a} v₂(p - 1) = v₂(a)`. -/
theorem factorization_two_totient_of_odd {n : ℕ} (hn : Odd n) :
    (φ n).factorization 2 = ∑ p ∈ n.primeFactors, (p - 1).factorization 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hn
  rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization]
  have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) ≠ 0 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega)
  rw [Nat.factorization_prod hne, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (by have := hpp.two_le; omega),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization hpp, Finsupp.single_apply, ite_eq_right hp2]
  simp

/-- **The `2`-adic cap.** `R a ≤ primorialRatio (v₂(a))` for every nonzero totient `a`.  Hence
`R a > C` forces `primorialRatio (v₂(a)) > C`. -/
theorem R_le_primorialRatio_factorization_two {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) :
    R a ≤ primorialRatio (a.factorization 2) := by
  have hn0 := leastPre_ne_zero ha ha0
  rw [R_eq_ratio ha, ratio_eq_prod hn0]
  calc _ ≤ primorialRatio (leastPre a).primeFactors.card :=
        prod_le_primorialRatio _ fun p hp => Nat.prime_of_mem_primeFactors hp
    _ ≤ primorialRatio (a.factorization 2) :=
        primorialRatio_mono (card_primeFactors_leastPre_le ha ha0)

/-- **Prime-counting comparison, general form.**  If `S` is a set of primes with at most as many
elements as there are primes below `N`, then `∏_{p ∈ S} p / (p - 1) ≤ ∏_{p < N} p / (p - 1)`. -/
theorem prod_le_prod_primesBelow (N : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ (Nat.primesBelow N).card) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ Nat.primesBelow N, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction N generalizing S with
  | zero =>
    rw [Nat.primesBelow_zero, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard
    rw [hcard, Nat.primesBelow_zero]
  | succ N ih =>
    rw [Nat.primesBelow_succ] at hcard ⊢
    split_ifs at hcard ⊢ with hN
    · have hNT := Nat.notMem_primesBelow N
      rw [Finset.card_insert_of_notMem hNT] at hcard
      rw [Finset.prod_insert hNT]
      have hfN : (1 : ℝ) ≤ (N : ℝ) / ((N : ℝ) - 1) := one_le_factor hN.two_le
      have hT : 0 ≤ ∏ p ∈ Nat.primesBelow N, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg fun p hp =>
          zero_le_one.trans (one_le_factor (Nat.prime_of_mem_primesBelow hp).two_le)
      by_cases hq : ∃ q ∈ S, N ≤ q
      · obtain ⟨q, hqS, hNq⟩ := hq
        rw [← Finset.mul_prod_erase S _ hqS]
        have hcard' : (S.erase q).card ≤ (Nat.primesBelow N).card := by
          rw [Finset.card_erase_of_mem hqS]
          omega
        exact mul_le_mul (factor_anti hN.two_le hNq)
          (ih (fun p hp => hS p (Finset.mem_of_mem_erase hp)) hcard')
          (Finset.prod_nonneg fun p hp =>
            zero_le_one.trans (one_le_factor (hS p (Finset.mem_of_mem_erase hp)).two_le))
          (zero_le_one.trans hfN)
      · push Not at hq
        have hsub : S ⊆ Nat.primesBelow N := fun p hp =>
          Nat.mem_primesBelow.2 ⟨hq p hp, hS p hp⟩
        exact (ih hS (Finset.card_le_card hsub)).trans (le_mul_of_one_le_left hT hfN)
    · exact ih hS hcard

/-- **Prime-counting comparison.** If `S` is a set of primes with `|S| ≤ π(X)`, then
`∏_{p ∈ S} p / (p - 1) ≤ ∏_{p ≤ X} p / (p - 1)`. -/
theorem prod_le_prod_primesLE (X : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ Nat.primeCounting X) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) :=
  prod_le_prod_primesBelow (X + 1) hS (by rwa [← Nat.primesLE_card_eq_primeCounting] at hcard)

/-- If `n ≠ 0` has at most `π(X)` prime factors, then
`n / φ n ≤ ∏_{p ≤ X} p / (p - 1)`. -/
theorem ratio_le_prod_primesLE {n X : ℕ} (hn : n ≠ 0)
    (hcard : n.primeFactors.card ≤ Nat.primeCounting X) :
    ratio n ≤ ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [ratio_eq_prod hn]
  exact prod_le_prod_primesLE X (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard

/-- **The `2`-adic cap, prime-counting form** (Theorem 2.4(b) with `π(X)` for `v₂(a) + 1`).  For a
totient `a ≠ 0` and every `X` with `π(X) ≥ v₂(a) + 1`, `R a ≤ ∏_{p ≤ X} p / (p - 1)`. -/
theorem R_le_prod_primesLE {a X : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (hX : a.factorization 2 + 1 ≤ Nat.primeCounting X) :
    R a ≤ ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) := by
  obtain ⟨n, hn⟩ := ha
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hn, Nat.totient_zero])
  have h := card_primeFactors_le_factorization_two_totient hn0
  rw [hn] at h
  exact (R_le_ratio hn).trans (ratio_le_prod_primesLE hn0 (h.trans hX))

/-- **A weak form of Theorem 2.4(b).** If `a ≠ 0` is a totient and `C < R a`, then
`π(X) < v₂(a) + 1` for every `X` with `∏_{p ≤ X} p / (p - 1) ≤ C`. -/
theorem primeCounting_lt_of_lt_R {a X : ℕ} {C : ℝ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (hC : C < R a) (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    Nat.primeCounting X < a.factorization 2 + 1 := by
  by_contra h
  have := R_le_prod_primesLE ha ha0 (not_lt.1 h)
  linarith

/-- If `C < R a` and `∏_{p ≤ X} p / (p - 1) ≤ C`, then every preimage of `a ≠ 0` has more than
`π(X)` distinct prime factors. -/
theorem primeCounting_lt_card_primeFactors {a n X : ℕ} {C : ℝ} (hn : φ n = a) (ha0 : a ≠ 0)
    (hC : C < R a) (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    Nat.primeCounting X < n.primeFactors.card := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hn, Nat.totient_zero])
  by_contra h
  have := (R_le_ratio hn).trans (ratio_le_prod_primesLE hn0 (not_lt.1 h))
  linarith

/-- **Theorem 2.4(c), divisor bound.** If `a ≠ 0` is a totient, `C < R a` and
`∏_{p ≤ X} p / (p - 1) ≤ C`, then `a` has at least `1 + π(X) (π(X) + 1) / 2` divisors.  A preimage
has more than `π(X)` prime factors, so at least `π(X)` odd ones. -/
theorem card_divisors_of_lt_R {a X : ℕ} {C : ℝ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (hC : C < R a) (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    2 + Nat.primeCounting X * (Nat.primeCounting X + 1) ≤ 2 * a.divisors.card := by
  obtain ⟨n, hn⟩ := ha
  have hω := primeCounting_lt_card_primeFactors hn ha0 hC hX
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hn, Nat.totient_zero])
  have hev : (n.primeFactors.filter fun p => ¬ Odd p).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    rw [Nat.not_odd_iff_even] at hp2 hq2
    rw [(Nat.prime_of_mem_primeFactors hp1).even_iff.1 hp2,
      (Nat.prime_of_mem_primeFactors hq1).even_iff.1 hq2]
  have hsplit := Finset.card_filter_add_card_filter_not (s := n.primeFactors) Odd
  have hk : Nat.primeCounting X ≤ (n.primeFactors.filter Odd).card := by omega
  have hmain := card_divisors_totient hn0
  rw [hn] at hmain
  refine le_trans ?_ hmain
  have := Nat.mul_le_mul hk (Nat.add_le_add_right hk 1)
  omega

/-- **Theorem 2.4(c), size bound, strong form.**  If `a ≠ 0` is a totient, `C < R a` and
`∏_{p ≤ X} p / (p - 1) ≤ C`, then `∏_{p < N} (p - 1) ≤ a` for every `N` with at most `π(X) + 1`
primes below it.  So `a` is at least the product of `p - 1` over the first `π(X) + 1` primes.  A
preimage `n` has more than `π(X)` prime factors, and `∏_{p ∣ n} (p - 1)` divides `φ n = a`. -/
theorem prod_primesBelow_sub_one_le_of_lt_R {a X N : ℕ} {C : ℝ} (ha : IsTotient a)
    (ha0 : a ≠ 0) (hC : C < R a) (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C)
    (hN : (Nat.primesBelow N).card ≤ Nat.primeCounting X + 1) :
    ∏ p ∈ Nat.primesBelow N, (p - 1) ≤ a := by
  obtain ⟨n, hn⟩ := ha
  have hω := primeCounting_lt_card_primeFactors hn ha0 hC hX
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hn, Nat.totient_zero])
  calc ∏ p ∈ Nat.primesBelow N, (p - 1)
      ≤ ∏ p ∈ n.primeFactors, (p - 1) :=
        prod_primesBelow_sub_one_le N (fun p hp => Nat.prime_of_mem_primeFactors hp) (by omega)
    _ ≤ φ n := Nat.le_of_dvd (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn0))
        (prod_primeFactors_sub_one_dvd_totient n)
    _ = a := hn

/-- **Theorem 2.4(c), size bound.** If `a ≠ 0` is a totient, `C < R a` and
`∏_{p ≤ X} p / (p - 1) ≤ C`, then `∏_{p ≤ X} (p - 1) ≤ a`. -/
theorem prod_primesLE_sub_one_le_of_lt_R {a X : ℕ} {C : ℝ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (hC : C < R a) (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    ∏ p ∈ Nat.primesLE X, (p - 1) ≤ a :=
  prod_primesBelow_sub_one_le_of_lt_R ha ha0 hC hX
    ((Nat.primesLE_card_eq_primeCounting X).trans_le (Nat.le_succ _))

/-- **Theorem 2.4(c), combined form.** Let `a ≠ 0` be a totient with `C < R a`, and let `X` satisfy
`∏_{p ≤ X} p / (p - 1) ≤ C`.  Then (i) `π(X) < v₂(a) + 1`; (ii) `a` has at least
`1 + π(X) (π(X) + 1) / 2` divisors; (iii) `∏_{p ≤ X} (p - 1) ≤ a`. -/
theorem two_adic_cap_of_lt_R {a X : ℕ} {C : ℝ} (ha : IsTotient a) (ha0 : a ≠ 0) (hC : C < R a)
    (hX : ∏ p ∈ Nat.primesLE X, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    Nat.primeCounting X < a.factorization 2 + 1 ∧
      2 + Nat.primeCounting X * (Nat.primeCounting X + 1) ≤ 2 * a.divisors.card ∧
      ∏ p ∈ Nat.primesLE X, (p - 1) ≤ a :=
  ⟨primeCounting_lt_of_lt_R ha ha0 hC hX, card_divisors_of_lt_R ha ha0 hC hX,
    prod_primesLE_sub_one_le_of_lt_R ha ha0 hC hX⟩

/-- The hypotheses `IsTotient a` and `a ≠ 0` in `two_adic_cap_of_lt_R` follow from `0 ≤ C < R a`,
since `R a = 0` when `a = 0` or `a` is not a totient.  There `1 ≤ ∏_{p ≤ X} p / (p - 1) ≤ C`. -/
theorem isTotient_of_lt_R {a : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hC : C < R a) :
    IsTotient a ∧ a ≠ 0 := by
  have hR : R a ≠ 0 := (hC0.trans_lt hC).ne'
  refine ⟨?_, ?_⟩
  · by_contra h
    apply hR
    have hempty : {n : ℕ | φ n = a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun n hn => h ⟨n, hn⟩
    unfold R leastPre
    rw [hempty, Nat.sInf_empty, Nat.cast_zero, zero_div]
  · rintro rfl
    apply hR
    unfold R
    rw [Nat.cast_zero, div_zero]

/-! ## Odd least preimages -/

/-- `φ (2 ^ k u) = 2 ^ (k - 1) φ u` for `k ≥ 1` and odd `u`. -/
theorem totient_two_pow_mul {k u : ℕ} (hk : 0 < k) (hu : Odd u) :
    φ (2 ^ k * u) = 2 ^ (k - 1) * φ u := by
  rw [Nat.totient_mul ((Nat.coprime_two_left.2 hu).pow_left k),
    Nat.totient_prime_pow Nat.prime_two hk]
  simp

/-- An even `n ≠ 0` has the form `2 ^ k u` with `k ≥ 1` and `u` odd. -/
theorem exists_odd_part {n : ℕ} (hn0 : n ≠ 0) (he : Even n) :
    ∃ k u, 0 < k ∧ Odd u ∧ n = 2 ^ k * u := by
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  refine ⟨k, u, Nat.pos_of_ne_zero fun hk => ?_, hu, rfl⟩
  subst hk
  rw [pow_zero, one_mul] at he
  exact (Nat.not_even_iff_odd.2 hu) he

/-- **Odd part lemma.** If the least preimage of a totient `a` is `2 ^ k u` with `k ≥ 1` and `u`
odd, then `u` is the least preimage of `φ u`. -/
theorem leastPre_odd_part {a k u : ℕ} (ha : IsTotient a) (hk : 0 < k) (hu : Odd u)
    (hn : leastPre a = 2 ^ k * u) : leastPre (φ u) = u := by
  have hφn : 2 ^ (k - 1) * φ u = a := by
    rw [← totient_two_pow_mul hk hu, ← hn]
    exact totient_leastPre ha
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hu
  have hφu : φ u ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hu0)).ne'
  refine leastPre_eq rfl fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hm
    exact hφu hm.symm
  obtain ⟨j, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · -- an odd preimage `w` of `φ u` gives the preimage `2 ^ k * w` of `a`
    rw [pow_zero, one_mul] at hm ⊢
    have h1 : φ (2 ^ k * w) = a := by rw [totient_two_pow_mul hk hw, hm, hφn]
    have h2 := leastPre_le h1
    rw [hn] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  · -- an even preimage `2 ^ j * w` of `φ u` gives the preimage `2 ^ (k - 1 + j) * w` of `a`
    have hm' : 2 ^ (j - 1) * φ w = φ u := by
      rw [← totient_two_pow_mul hj hw]
      exact hm
    have h1 : φ (2 ^ (k - 1 + j) * w) = a := by
      calc φ (2 ^ (k - 1 + j) * w) = 2 ^ (k - 1 + j - 1) * φ w :=
            totient_two_pow_mul (by omega) hw
        _ = 2 ^ (k - 1) * (2 ^ (j - 1) * φ w) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega
        _ = 2 ^ (k - 1) * φ u := by rw [hm']
        _ = a := hφn
    have h2 := leastPre_le h1
    rw [hn] at h2
    have e1 : 2 ^ (k - 1 + j) * w = 2 ^ (k - 1) * (2 ^ j * w) := by rw [pow_add, mul_assoc]
    have e2 : 2 ^ k * u = 2 ^ (k - 1) * (2 * u) := by
      rw [← mul_assoc, ← pow_succ]
      congr 2
      omega
    rw [e1, e2] at h2
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    omega

/-- In the situation of the odd part lemma, `R a = 2 R (φ u)`. -/
theorem R_odd_part {a k u : ℕ} (ha : IsTotient a) (hk : 0 < k) (hu : Odd u)
    (hn : leastPre a = 2 ^ k * u) : R a = 2 * R (φ u) := by
  have hφn : 2 ^ (k - 1) * φ u = a := by
    rw [← totient_two_pow_mul hk hu, ← hn]
    exact totient_leastPre ha
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hu
  have hφu : (0 : ℝ) < φ u := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hu0)
  unfold R
  rw [leastPre_odd_part ha hk hu hn, hn, ← hφn]
  have hpow : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  push_cast
  rw [hpow]
  field_simp

/-- **The odd least preimages control `R`.** If `R b ≤ C` for every totient `b ≠ 0` whose least
preimage is odd, then `R a ≤ 2 C` for every totient `a ≠ 0`. -/
theorem R_le_two_mul_of_oddLeast {C : ℝ}
    (h : ∀ b, IsTotient b → b ≠ 0 → Odd (leastPre b) → R b ≤ C) :
    ∀ a, IsTotient a → a ≠ 0 → R a ≤ 2 * C := by
  have hC : 0 ≤ C := le_trans (R_nonneg 1)
    (h 1 ⟨1, Nat.totient_one⟩ one_ne_zero (by rw [leastPre_one]; exact odd_one))
  intro a ha ha0
  rcases Nat.even_or_odd (leastPre a) with he | ho
  · obtain ⟨k, u, hk, hu, hn⟩ := exists_odd_part (leastPre_ne_zero ha ha0) he
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hu
    have hb : leastPre (φ u) = u := leastPre_odd_part ha hk hu hn
    have hbR := h (φ u) ⟨u, rfl⟩ (Nat.totient_pos.2 (Nat.pos_of_ne_zero hu0)).ne'
      (by rw [hb]; exact hu)
    rw [R_odd_part ha hk hu hn]
    linarith
  · linarith [h a ha ha0 ho]

/-- `R` is bounded on all nonzero totients exactly when it is bounded on the nonzero totients
with an odd least preimage. -/
theorem bounded_iff_oddLeast_bounded :
    (∃ C : ℝ, ∀ a, IsTotient a → a ≠ 0 → R a ≤ C) ↔
      (∃ C : ℝ, ∀ b, IsTotient b → b ≠ 0 → Odd (leastPre b) → R b ≤ C) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun b hb hb0 _ => hC b hb hb0⟩
  · rintro ⟨C, hC⟩
    exact ⟨2 * C, R_le_two_mul_of_oddLeast hC⟩

/-- **The bridge in terms of ratios** (`H_LP(C)` implies `sup R ≤ 2 C`). If every odd `n ≠ 0`
that is the least preimage of `φ n` has `ratio n ≤ C`, then `R a ≤ 2 C` for every totient
`a ≠ 0`. -/
theorem R_le_two_mul_of_ratio_oddLeast {C : ℝ}
    (h : ∀ n, n ≠ 0 → Odd n → leastPre (φ n) = n → ratio n ≤ C) :
    ∀ a, IsTotient a → a ≠ 0 → R a ≤ 2 * C := by
  apply R_le_two_mul_of_oddLeast
  intro b hb hb0 hodd
  rw [R_eq_ratio hb]
  exact h _ (leastPre_ne_zero hb hb0) hodd (by rw [totient_leastPre hb])

/-- **The converse of the bridge** (`sup R ≤ C` implies `H_LP(C)`), in the form used by
`R_le_two_mul_of_oddLeast`: if `R a ≤ C` for every totient `a ≠ 0`, then `R b ≤ C` for every
totient `b ≠ 0` with an odd least preimage. -/
theorem R_oddLeast_le_of_R_le {C : ℝ} (h : ∀ a, IsTotient a → a ≠ 0 → R a ≤ C) :
    ∀ b, IsTotient b → b ≠ 0 → Odd (leastPre b) → R b ≤ C :=
  fun b hb hb0 _ => h b hb hb0

/-- **The converse of the bridge, in terms of ratios.** If `R a ≤ C` for every totient `a ≠ 0`,
then every `n ≠ 0` that is the least preimage of `φ n`, in particular every odd one, has
`ratio n ≤ C`. -/
theorem ratio_le_of_R_le {C : ℝ} (h : ∀ a, IsTotient a → a ≠ 0 → R a ≤ C) {n : ℕ} (hn : n ≠ 0)
    (hleast : leastPre (φ n) = n) : ratio n ≤ C := by
  have ht : IsTotient (φ n) := ⟨n, rfl⟩
  have h0 : φ n ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  calc ratio n = R (φ n) := by rw [R_eq_ratio ht, hleast]
    _ ≤ C := h _ ht h0

/-- **The bridge as an equivalence, in terms of ratios.** `R` is bounded on the nonzero totients
if and only if `ratio` is bounded on the odd least preimages, that is, `H_LP(C)` holds for some
`C`. -/
theorem bounded_iff_ratio_oddLeast_bounded :
    (∃ C : ℝ, ∀ a, IsTotient a → a ≠ 0 → R a ≤ C) ↔
      (∃ C : ℝ, ∀ n, n ≠ 0 → Odd n → leastPre (φ n) = n → ratio n ≤ C) :=
  ⟨fun ⟨C, h⟩ => ⟨C, fun _ hn _ hl => ratio_le_of_R_le h hn hl⟩,
    fun ⟨C, h⟩ => ⟨2 * C, R_le_two_mul_of_ratio_oddLeast h⟩⟩

/-! ## Smooth fibres and the smooth counting bound -/

/-- If `q` is prime, `q ^ 2 ∣ n` and `φ n = a`, then `q ∣ a`, since `q (q - 1) = φ (q ^ 2)`
divides `φ n`. -/
theorem dvd_of_sq_dvd {n a q : ℕ} (h : φ n = a) (hq : q.Prime) (hqn : q ^ 2 ∣ n) :
    q ∣ a := by
  have h1 := Nat.totient_dvd_of_dvd hqn
  rw [Nat.totient_prime_pow hq (by norm_num), h] at h1
  exact Dvd.dvd.trans (by simp) h1

/-- **Smooth core.** Let every prime factor of `a` be at most `y`, let `φ n = a`, and let `q` be a
prime factor of `n`.  Then every prime factor of `q - 1` is at most `y`, and `q ^ 2 ∤ n` when
`q > y`. -/
theorem smooth_core {n a y q : ℕ} (h : φ n = a)
    (hsm : ∀ l, l.Prime → l ∣ a → l ≤ y) (hq : q.Prime) (hqn : q ∣ n) :
    (∀ l, l.Prime → l ∣ q - 1 → l ≤ y) ∧ (y < q → ¬ q ^ 2 ∣ n) := by
  have hqa : q - 1 ∣ a := by
    rw [← h]
    exact sub_one_dvd_totient hq hqn
  refine ⟨fun l hl hlq => hsm l hl (hlq.trans hqa), fun hyq hsq => ?_⟩
  have := hsm q hq (dvd_of_sq_dvd h hq hsq)
  omega

/-- **Smooth fibres.** Let every prime factor of `a ≠ 0` be at most `y`, and let `φ m = a`.
For each prime factor `q` of `m`, every prime factor of `q - 1` is at most `y`, because
`q - 1 = φ q` divides `φ m`. -/
theorem le_of_mem_primeFactors_sub_one {a y m q : ℕ} (ha : a ≠ 0)
    (hy : ∀ p ∈ a.primeFactors, p ≤ y) (hm : φ m = a) (hq : q.Prime) (hqm : q ∣ m) :
    ∀ r ∈ (q - 1).primeFactors, r ≤ y := by
  intro r hr
  obtain ⟨hrp, hrq, -⟩ := Nat.mem_primeFactors.1 hr
  have hdvd : q - 1 ∣ a := by
    rw [← hm, ← Nat.totient_prime hq]
    exact Nat.totient_dvd_of_dvd hqm
  exact hy r (Nat.mem_primeFactors.2 ⟨hrp, hrq.trans hdvd, ha⟩)

/-- **Smooth fibres, large primes.** In the same setting, a prime `q > y` does not divide `m`
twice: `q ^ 2 ∣ m` would give `q ∣ φ (q ^ 2) ∣ φ m = a`. -/
theorem not_sq_dvd_of_lt {a y m q : ℕ} (ha : a ≠ 0)
    (hy : ∀ p ∈ a.primeFactors, p ≤ y) (hm : φ m = a) (hq : q.Prime) (hqy : y < q) :
    ¬ q ^ 2 ∣ m := by
  intro hqm
  have hdvd : q ∣ a := by
    rw [← hm]
    refine dvd_trans ?_ (Nat.totient_dvd_of_dvd hqm)
    rw [Nat.totient_prime_pow hq (by norm_num)]
    exact dvd_mul_of_dvd_left (dvd_pow_self q (by norm_num)) _
  have := hy q (Nat.mem_primeFactors.2 ⟨hq, hdvd, ha⟩)
  omega

/-- **The preimage behind `R(2 ^ A 3 ^ B) ≤ 3`.** `φ (2 ^ A 3 ^ (B + 1)) = 2 ^ A 3 ^ B` for
`A ≥ 1`. -/
theorem totient_two_three (A B : ℕ) (hA : 1 ≤ A) :
    φ (2 ^ A * 3 ^ (B + 1)) = 2 ^ A * 3 ^ B := by
  have hc : Nat.Coprime (2 ^ A) (3 ^ (B + 1)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow Nat.prime_two (by omega),
    Nat.totient_prime_pow Nat.prime_three (by omega)]
  obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  simp [pow_succ]
  ring

/-- **Smooth counting.** At most `(⌊log₂ x⌋ + 1) ^ π(y)` numbers `n ∈ [1, x]` have every prime
factor at most `y`.  Such an `n` is determined by its exponents at the primes up to `y`, and each
exponent is at most `⌊log₂ x⌋`. -/
theorem card_smooth_le (x y : ℕ) :
    ((Finset.Icc 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y)).card ≤
      (Nat.log 2 x + 1) ^ ((Finset.range (y + 1)).filter Nat.Prime).card := by
  set P := (Finset.range (y + 1)).filter Nat.Prime
  set S := (Finset.Icc 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y)
  let f : ℕ → (P → ℕ) := fun n l => n.factorization l
  have hmaps : Set.MapsTo f S (Fintype.piFinset fun _ : P => Finset.range (Nat.log 2 x + 1)) := by
    intro n hn
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro l
    rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1
    have hl : (l : ℕ).Prime := (Finset.mem_filter.1 l.2).2
    apply Nat.le_log_of_pow_le one_lt_two
    calc 2 ^ n.factorization l ≤ (l : ℕ) ^ n.factorization l := Nat.pow_le_pow_left hl.two_le _
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n l)
      _ ≤ x := hnx
  have hinj : Set.InjOn f S := by
    intro n₁ h₁ n₂ h₂ heq
    obtain ⟨hn₁, hs₁⟩ := Finset.mem_filter.1 h₁
    obtain ⟨hn₂, hs₂⟩ := Finset.mem_filter.1 h₂
    have h₁0 : n₁ ≠ 0 := by have := (Finset.mem_Icc.1 hn₁).1; omega
    have h₂0 : n₂ ≠ 0 := by have := (Finset.mem_Icc.1 hn₂).1; omega
    apply Nat.eq_of_factorization_eq h₁0 h₂0
    intro p
    by_cases hp : p.Prime
    · by_cases hpy : p ≤ y
      · exact congrFun heq ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩⟩
      · have hz : ∀ n, n ≠ 0 → (∀ r ∈ n.primeFactors, r ≤ y) → n.factorization p = 0 :=
          fun n hn hs => Nat.factorization_eq_zero_of_not_dvd fun hpn =>
            hpy (hs p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩))
        rw [hz n₁ h₁0 hs₁, hz n₂ h₂0 hs₂]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  calc S.card ≤ (Fintype.piFinset fun _ : P => Finset.range (Nat.log 2 x + 1)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (Nat.log 2 x + 1) ^ P.card := by simp

/-- **Smooth counting for shifted primes.** At most `(⌊log₂ (x - 1)⌋ + 1) ^ π(y)` primes `q ≤ x`
have every prime factor of `q - 1` at most `y`: the map `q ↦ q - 1` is injective and lands in the
set counted by `card_smooth_le`. -/
theorem card_prime_smooth_le (x y : ℕ) :
    ((Finset.Iic x).filter (fun q => q.Prime ∧ ∀ p ∈ (q - 1).primeFactors, p ≤ y)).card ≤
      (Nat.log 2 (x - 1) + 1) ^ ((Finset.range (y + 1)).filter Nat.Prime).card := by
  refine le_trans (Finset.card_le_card_of_injOn (fun q => q - 1) ?_ ?_) (card_smooth_le (x - 1) y)
  · intro q hq
    obtain ⟨hqx, hqp, hqs⟩ := Finset.mem_filter.1 hq
    have h2 := hqp.two_le
    have hqx' := Finset.mem_Iic.1 hqx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hqs⟩
  · intro q₁ h₁ q₂ h₂ h
    have := (Finset.mem_filter.1 h₁).2.1.two_le
    have := (Finset.mem_filter.1 h₂).2.1.two_le
    simp only at h
    omega

/-- The exponent in `card_smooth_le` is the prime-counting function `π y`. -/
theorem card_filter_prime_range (y : ℕ) :
    ((Finset.range (y + 1)).filter Nat.Prime).card = Nat.primeCounting y :=
  Nat.primesBelow_card_eq_primeCounting' (y + 1)

/-- `card_smooth_le` with the exponent written as `π y`. -/
theorem card_smooth_le_primeCounting (x y : ℕ) :
    ((Finset.Icc 1 x).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y)).card ≤
      (Nat.log 2 x + 1) ^ Nat.primeCounting y := by
  rw [← card_filter_prime_range]
  exact card_smooth_le x y

/-- `card_prime_smooth_le` with the exponent written as `π y`. -/
theorem card_prime_smooth_le_primeCounting (x y : ℕ) :
    ((Finset.Iic x).filter (fun q => q.Prime ∧ ∀ p ∈ (q - 1).primeFactors, p ≤ y)).card ≤
      (Nat.log 2 (x - 1) + 1) ^ Nat.primeCounting y := by
  rw [← card_filter_prime_range]
  exact card_prime_smooth_le x y

/-! ## Invisibility and the `r`-trick -/

/-- If `q ≥ 2`, `q - 1 ∣ a`, every odd prime factor of `a` exceeds `y`, and every prime factor of
`q - 1` is at most `y`, then `q - 1` is a power of `2`. -/
theorem pow_two_of_smooth {a q y : ℕ} (hqa : q - 1 ∣ a) (hq : 2 ≤ q)
    (hrough : ∀ ℓ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ a → y < ℓ)
    (hsmooth : ∀ ℓ, ℓ.Prime → ℓ ∣ q - 1 → ℓ ≤ y) :
    ∃ j, q - 1 = 2 ^ j := by
  have hq1 : q - 1 ≠ 0 := by omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hq1 ?_⟩
  intro d hd hdq
  by_contra hne
  have h1 := hrough d hd hne (dvd_trans hdq hqa)
  have h2 := hsmooth d hd hdq
  omega

/-- **Invisibility.** Let `D` be a finite set of primes such that no odd prime `l ≤ y` divides
`p - 1` for `p ∈ D`.  Let `φ m = φ (∏ D)`, and let `q` be a prime factor of `m` such that every
prime factor of `q - 1` is at most `y`.  Then `q - 1` is a power of `2`: an odd prime factor `l`
of `q - 1` would divide `φ m = ∏_{p ∈ D} (p - 1)`, so it would divide some `p - 1`. -/
theorem sub_one_eq_two_pow {D : Finset ℕ} {y m q : ℕ} (hD : ∀ p ∈ D, p.Prime)
    (hDy : ∀ p ∈ D, ∀ l, l.Prime → Odd l → l ≤ y → ¬ l ∣ p - 1)
    (hm : φ m = φ (∏ p ∈ D, p)) (hq : q.Prime) (hqm : q ∣ m)
    (hqy : ∀ r ∈ (q - 1).primeFactors, r ≤ y) : ∃ k, q - 1 = 2 ^ k := by
  have hq1 : q - 1 ≠ 0 := by
    have := hq.two_le
    omega
  have hqφ : q - 1 ∣ ∏ p ∈ D, (p - 1) := by
    rw [← totient_prod_primes hD, ← hm, ← Nat.totient_prime hq]
    exact Nat.totient_dvd_of_dvd hqm
  refine ⟨(q - 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd hq1 ?_⟩
  intro r hr hrq
  by_contra hr2
  obtain ⟨p, hp, hrp⟩ := hr.prime.exists_mem_finset_dvd (hrq.trans hqφ)
  exact hDy p hp r hr (hr.odd_of_ne_two hr2) (hqy r (Nat.mem_primeFactors.2 ⟨hr, hrq, hq1⟩)) hrp

open ArithmeticFunction in
/-- **The primes of a progression have a divergent reciprocal sum.** Let `a` be a unit modulo
`q`.  Mathlib proves that `Λ n / n` over the primes `n ≡ a (mod q)` is not summable
(`ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`).  The same lower bound for
the `L`-series near `1` (`ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`) gives
this sharper form, because `log p / p ^ x ≤ 1 / ((x - 1) p)`. -/
theorem not_summable_one_div_prime_residueClass {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0 := by
  intro H
  set f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    split_ifs
    · positivity
    · exact le_rfl
  have hnp0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) := by
    intro n
    split_ifs
    · simp
    · exact div_nonneg (vonMangoldt.residueClass_nonneg a n) (Nat.cast_nonneg n)
  obtain ⟨C', hC'⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hsnp := vonMangoldt.summable_residueClass_non_primes_div a
  set C₁ := ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) with hC₁
  set ι := (q.totient : ℝ)⁻¹ with hι
  have hq : 0 < ι :=
    inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q)))
  obtain ⟨N, hN⟩ : ∃ N, ∑' i, f (i + N) < ι / 2 :=
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds (half_pos hq))).exists
  set T := ∑' i, f (i + N) with hT
  set F := ∑ n ∈ Finset.range N, Real.log n with hF
  have hT0 : 0 ≤ T := tsum_nonneg fun i => hf0 _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun n _ => Real.log_natCast_nonneg n
  have hC₁0 : 0 ≤ C₁ := tsum_nonneg hnp0
  -- a finite part of the tail of `f` is at most `T`
  have htail : ∀ u : Finset ℕ, ∑ n ∈ u.filter (N ≤ ·), f n ≤ T := by
    intro u
    have hdisj : Disjoint (u.filter (N ≤ ·)) (Finset.range N) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      have h1 := (Finset.mem_filter.1 hn).2
      have h2 := Finset.mem_range.1 hn'
      omega
    have h1 := H.sum_le_tsum (u.filter (N ≤ ·) ∪ Finset.range N) (fun i _ => hf0 i)
    rw [Finset.sum_union hdisj, ← H.sum_add_tsum_nat_add N] at h1
    linarith
  -- an upper bound for the `L`-series of the class
  have hup : ∀ x : ℝ, 1 < x →
      ∑' n, vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤ C₁ + F + T / (x - 1) := by
    intro x hx
    have hx1 : 0 < x - 1 := sub_pos.2 hx
    have hpt : ∀ n : ℕ, vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
        (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) +
          (if n < N then Real.log n else 0) + (if N ≤ n then f n / (x - 1) else 0) := by
      intro n
      have hB : 0 ≤ (if n < N then Real.log n else 0) := by
        split_ifs
        · exact Real.log_natCast_nonneg n
        · exact le_rfl
      have hC : 0 ≤ (if N ≤ n then f n / (x - 1) else 0) := by
        split_ifs
        · exact div_nonneg (hf0 n) hx1.le
        · exact le_rfl
      by_cases hp : n.Prime
      · rw [ite_eq_left hp, zero_div, zero_add]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hp.one_lt.le
        have hn0 : (0 : ℝ) < n := by linarith
        by_cases hna : (n : ZMod q) = a
        · have hr : vonMangoldt.residueClass a n = Real.log n := by
            rw [vonMangoldt.residueClass,
              Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod q) = a} from hna),
              vonMangoldt_apply_prime hp]
          rw [hr]
          by_cases hnN : n < N
          · rw [ite_eq_left hnN, ite_eq_right (by omega), add_zero]
            exact div_le_self (Real.log_natCast_nonneg n) (Real.one_le_rpow hn1 (by linarith))
          · rw [ite_eq_right hnN, ite_eq_left (by omega), zero_add]
            have hfn : f n = 1 / n := by simp only [hf]; rw [ite_eq_left ⟨hp, hna⟩]
            rw [hfn]
            have hP : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hn0 _
            have hnx : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
              conv_lhs => rw [show x = (x - 1) + 1 by ring]
              exact Real.rpow_add_one hn0.ne' (x - 1)
            have hlog : Real.log n ≤ (n : ℝ) ^ (x - 1) / (x - 1) :=
              Real.log_le_rpow_div hn0.le hx1
            calc Real.log n / (n : ℝ) ^ x = Real.log n / ((n : ℝ) ^ (x - 1) * n) := by rw [hnx]
              _ ≤ ((n : ℝ) ^ (x - 1) / (x - 1)) / ((n : ℝ) ^ (x - 1) * n) :=
                  div_le_div_of_nonneg_right hlog (by positivity)
              _ = 1 / n / (x - 1) := by field_simp
        · have hr : vonMangoldt.residueClass a n = 0 := by
            rw [vonMangoldt.residueClass,
              Set.indicator_of_notMem (show n ∉ {n : ℕ | (n : ZMod q) = a} from hna)]
          rw [hr, zero_div]
          exact add_nonneg hB hC
      · rw [ite_eq_right hp]
        have hle : vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
            vonMangoldt.residueClass a n / n := by
          rcases Nat.eq_zero_or_pos n with rfl | hnpos
          · simp
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
            apply div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n) (by linarith)
            calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le hn1 hx.le
        linarith
    refine Real.tsum_le_of_sum_le (fun n => div_nonneg (vonMangoldt.residueClass_nonneg a n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) x)) fun u => ?_
    calc ∑ n ∈ u, vonMangoldt.residueClass a n / (n : ℝ) ^ x
        ≤ ∑ n ∈ u, ((if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) +
          (if n < N then Real.log n else 0) + (if N ≤ n then f n / (x - 1) else 0)) :=
          Finset.sum_le_sum fun n _ => hpt n
      _ = ∑ n ∈ u, (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) +
          ∑ n ∈ u.filter (· < N), Real.log n + (∑ n ∈ u.filter (N ≤ ·), f n) / (x - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter,
            Finset.sum_filter, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp
      _ ≤ C₁ + F + T / (x - 1) := by
          gcongr
          · exact hsnp.sum_le_tsum u fun n _ => hnp0 n
          · exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => Finset.mem_range.2 (Finset.mem_filter.1 hn).2)
              fun n _ _ => Real.log_natCast_nonneg n
          · exact htail u
  -- compare the two bounds at `x = 1 + δ`
  set K := |C'| + C₁ + F + 1 with hK
  have hKpos : 0 < K := by positivity
  set δ := min 1 (ι / (4 * K)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : δ * K ≤ ι / 4 := by
    have h := min_le_right 1 (ι / (4 * K))
    calc δ * K ≤ ι / (4 * K) * K := by gcongr
      _ = ι / 4 := by field_simp
  have hx : 1 + δ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hlow := hC' hx
  have hupx := hup (1 + δ) (by linarith)
  rw [add_sub_cancel_left] at hlow hupx
  have e : ∀ y : ℝ, δ * (y / δ) = y := fun y => by
    rw [← mul_div_assoc, mul_div_cancel_left₀ y hδpos.ne']
  have key := mul_le_mul_of_nonneg_left (hlow.trans hupx) hδpos.le
  rw [mul_sub, e, mul_add, e] at key
  have hC'K : δ * (C' + (C₁ + F)) ≤ δ * K := by
    apply mul_le_mul_of_nonneg_left _ hδpos.le
    have := le_abs_self C'
    linarith
  nlinarith

/-- `1 + ∑ x ≤ ∏ (1 + x)` for nonnegative `x`. -/
theorem one_add_sum_le_prod {s : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ih' := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + x a)
      (by linarith : 0 ≤ ∏ i ∈ s, (1 + x i) - (1 + ∑ i ∈ s, x i)), mul_nonneg hxa hs0]

/-- `1 + 1 / d ≤ d / (d - 1)` for real `d ≥ 2`. -/
theorem one_add_one_div_le_div {d : ℝ} (hd : 2 ≤ d) : 1 + 1 / d ≤ d / (d - 1) := by
  rw [le_div_iff₀ (by linarith)]
  have h : (1 + 1 / d) * (d - 1) = d - 1 / d := by field_simp; ring
  rw [h]
  have : 0 < 1 / d := one_div_pos.2 (by linarith)
  linarith

/-- **Existence of invisible sets.** For every `y` and every real `C` there is a finite set `D` of
odd primes, all above `y + 1`, such that no odd prime `l ≤ y` divides `p - 1` for `p ∈ D`, and
`∏_{p ∈ D} p / (p - 1) > C`.  The proof takes primes in the class `2` modulo the product `L` of the
odd primes up to `y`: then `p - 1 ≡ 1 (mod l)` for each odd prime `l ≤ y`.  Since `L` is odd, `2`
is a unit modulo `L`, so the reciprocals of these primes have a divergent sum. -/
theorem exists_invisible (y : ℕ) (C : ℝ) :
    ∃ D : Finset ℕ, (∀ p ∈ D, p.Prime ∧ Odd p ∧ y + 1 < p) ∧
      (∀ p ∈ D, ∀ l, l.Prime → Odd l → l ≤ y → ¬ l ∣ p - 1) ∧
      C < ∏ p ∈ D, (p : ℝ) / (p - 1) := by
  set L := ∏ l ∈ (Finset.range (y + 1)).filter (fun l => l.Prime ∧ Odd l), l
  have hL2 : Nat.Coprime 2 L := Nat.Coprime.prod_right fun l hl =>
    Nat.coprime_two_left.2 (Finset.mem_filter.1 hl).2.2
  have hL0 : L ≠ 0 := (Finset.prod_pos fun l hl => (Finset.mem_filter.1 hl).2.1.pos).ne'
  have : NeZero L := ⟨hL0⟩
  have ha : IsUnit ((2 : ℕ) : ZMod L) := (ZMod.isUnit_iff_coprime 2 L).2 hL2
  have hns := not_summable_one_div_prime_residueClass ha
  set g : ℕ → ℝ := fun n =>
    if n.Prime ∧ (n : ZMod L) = ((2 : ℕ) : ZMod L) ∧ y + 2 < n then (1 : ℝ) / n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]
    split_ifs
    · positivity
    · exact le_rfl
  have hgns : ¬ Summable g := by
    intro hgs
    apply hns
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (hgs.add (summable_of_ne_finset_zero (s := Finset.range (y + 3))
        (f := fun n => if n ≤ y + 2 then (1 : ℝ) else 0) fun n hn => ?_))
    · split_ifs
      · positivity
      · exact le_rfl
    · by_cases hny : n ≤ y + 2
      · have h1 : (if n.Prime ∧ (n : ZMod L) = ((2 : ℕ) : ZMod L) then (1 : ℝ) / n else 0)
            ≤ 1 := by
          split_ifs with h
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h.1.one_lt.le
            exact div_le_one_of_le₀ this (by linarith)
          · exact zero_le_one
        rw [ite_eq_left hny]
        linarith [hg0 n]
      · rw [ite_eq_right hny, add_zero]
        simp only [hg]
        by_cases h : n.Prime ∧ (n : ZMod L) = ((2 : ℕ) : ZMod L)
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, by omega⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    · have : ¬ n ≤ y + 2 := fun h => hn (Finset.mem_range.2 (by omega))
      simp [this]
  obtain ⟨M, hM⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg hg0).1 hgns).eventually_ge_atTop
    C).exists
  set D := (Finset.range M).filter
    fun n : ℕ => n.Prime ∧ (n : ZMod L) = ((2 : ℕ) : ZMod L) ∧ y + 2 < n with hDdef
  have hsum : ∑ i ∈ Finset.range M, g i = ∑ d ∈ D, 1 / (d : ℝ) := by
    rw [hDdef, Finset.sum_filter]
  refine ⟨D, fun p hp => ?_, fun p hp l hl hlo hly hlp => ?_, ?_⟩
  · obtain ⟨-, hpp, -, hpy⟩ := Finset.mem_filter.1 hp
    exact ⟨hpp, hpp.odd_of_ne_two (by omega), by omega⟩
  · obtain ⟨-, -, hp2, hpy⟩ := Finset.mem_filter.1 hp
    have hmod : p ≡ 2 [MOD L] := (ZMod.natCast_eq_natCast_iff p 2 L).1 hp2
    have hlL : l ∣ L := Finset.dvd_prod_of_mem (fun l => l)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hl, hlo⟩)
    have h1 : l ∣ p - 2 := (Nat.modEq_iff_dvd' (by omega)).1 (hmod.of_dvd hlL).symm
    have h2 : l ∣ (p - 1) - (p - 2) := Nat.dvd_sub hlp h1
    rw [show (p - 1) - (p - 2) = 1 by omega] at h2
    exact hl.one_lt.ne' (Nat.dvd_one.1 h2)
  · have hD2 : ∀ d ∈ D, (2 : ℝ) ≤ d := fun d hd => by
      exact_mod_cast (Finset.mem_filter.1 hd).2.1.two_le
    calc C ≤ ∑ d ∈ D, 1 / (d : ℝ) := hsum ▸ hM
      _ < 1 + ∑ d ∈ D, 1 / (d : ℝ) := by linarith
      _ ≤ ∏ d ∈ D, (1 + 1 / (d : ℝ)) := one_add_sum_le_prod fun d _ => by positivity
      _ ≤ ∏ d ∈ D, (d : ℝ) / (d - 1) :=
          Finset.prod_le_prod₀ (fun d _ => by positivity)
            fun d hd => one_add_one_div_le_div (hD2 d hd)

/-- **Invisibility and existence together.** For every `y` and every real `C` there is a finite
set `D` of odd primes, all above `y + 1`, with `∏_{p ∈ D} p / (p - 1) > C`, such that the
following holds.  For every `m` with `φ m = φ (∏ D)` and every prime factor `q` of `m` such that
every prime factor of `q - 1` is at most `y`, `q - 1` is a power of `2`. -/
theorem exists_invisible_fibre (y : ℕ) (C : ℝ) :
    ∃ D : Finset ℕ, (∀ p ∈ D, p.Prime ∧ Odd p ∧ y + 1 < p) ∧
      C < ∏ p ∈ D, (p : ℝ) / (p - 1) ∧
      ∀ m q, φ m = φ (∏ p ∈ D, p) → q.Prime → q ∣ m →
        (∀ r ∈ (q - 1).primeFactors, r ≤ y) → ∃ k, q - 1 = 2 ^ k := by
  obtain ⟨D, hD, hDy, hC⟩ := exists_invisible y C
  exact ⟨D, hD, hC, fun m q hm hq hqm hqy =>
    sub_one_eq_two_pow (fun p hp => (hD p hp).1) hDy hm hq hqm hqy⟩

/-- The `r`-adic valuation of `φ m` when the prime `r` does not divide `m ≠ 0`:
`v_r(φ m) = ∑_{q ∣ m} v_r(q - 1)`. -/
theorem factorization_totient_of_not_dvd {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime) (hrm : ¬ r ∣ m) :
    (φ m).factorization r = ∑ q ∈ m.primeFactors, (q - 1).factorization r := by
  rw [Nat.totient_eq_prod_factorization hm, Finsupp.prod, Nat.support_factorization,
    Nat.factorization_prod]
  · rw [Finset.sum_apply']
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqr : q ≠ r := by
      rintro rfl
      exact hrm (Nat.dvd_of_mem_primeFactors hq)
    have h1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
    rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) h1, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, hqp.factorization,
      Finsupp.single_eq_of_ne hqr.symm]
    simp
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
    exact mul_ne_zero (pow_ne_zero _ hqp.ne_zero) h1

/-- **The `r`-trick.** Let `r` be an odd prime such that `r - 1` is not a power of `2`, let `D` be
a finite set of primes with `r ∣ p - 1` for every `p ∈ D`, let `m ≠ 0` satisfy
`φ m = ∏_{p ∈ D} (p - 1)`, and let every prime factor `q` of `m` lie in `D` or have `q - 1` a power
of `2`.  Then every `p ∈ D` divides `m`: compare `r`-adic valuations, using that `r ∤ m` and that
each `p ∈ D` contributes at least one factor `r`. -/
theorem dvd_of_rtrick (D : Finset ℕ) {r m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrF : ∀ j, r - 1 ≠ 2 ^ j)
    (hD : ∀ p ∈ D, p.Prime ∧ r ∣ p - 1) (hm : m ≠ 0)
    (hφ : φ m = ∏ p ∈ D, (p - 1))
    (hsupp : ∀ q ∈ m.primeFactors, q ∈ D ∨ ∃ j, q - 1 = 2 ^ j) :
    ∀ p ∈ D, p ∣ m := by
  -- `r` is not a prime factor of `m`
  have hrD : r ∉ D := by
    intro h
    have := (hD r h).2
    have h2 := hr.two_le
    have : r ≤ r - 1 := Nat.le_of_dvd (by omega) this
    omega
  have hrm : ¬ r ∣ m := by
    intro h
    rcases hsupp r (Nat.mem_primeFactors.2 ⟨hr, h, hm⟩) with h' | ⟨j, hj⟩
    · exact hrD h'
    · exact hrF j hj
  have hDne : ∀ p ∈ D, p - 1 ≠ 0 := fun p hp => by have := (hD p hp).1.two_le; omega
  -- valuations
  have hL := factorization_totient_of_not_dvd hm hr hrm
  have hR : (∏ p ∈ D, (p - 1)).factorization r = ∑ p ∈ D, (p - 1).factorization r := by
    rw [Nat.factorization_prod hDne, Finset.sum_apply']
  -- terms of the left sum outside `D` vanish
  have hzero : ∀ q ∈ m.primeFactors, q ∉ D → (q - 1).factorization r = 0 := by
    intro q hq hqD
    rcases hsupp q hq with h | ⟨j, hj⟩
    · exact absurd h hqD
    · rw [hj, Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization,
        Finsupp.single_eq_of_ne hr2]
      simp
  have hsplit : ∑ q ∈ m.primeFactors, (q - 1).factorization r
      = ∑ q ∈ m.primeFactors ∩ D, (q - 1).factorization r := by
    rw [Finset.sum_subset Finset.inter_subset_left]
    intro q hq hq'
    have : q ∉ D := fun h => hq' (Finset.mem_inter.2 ⟨hq, h⟩)
    exact hzero q hq this
  intro p hp
  by_contra hpm
  have hpos : ∀ p ∈ D, 1 ≤ (p - 1).factorization r := fun p hp =>
    (Nat.Prime.dvd_iff_one_le_factorization hr (hDne p hp)).1 (hD p hp).2
  have hsub : m.primeFactors ∩ D ⊆ D.erase p := by
    intro q hq
    rcases Finset.mem_inter.1 hq with ⟨hq1, hq2⟩
    refine Finset.mem_erase.2 ⟨?_, hq2⟩
    rintro rfl
    exact hpm (Nat.dvd_of_mem_primeFactors hq1)
  have hle : ∑ q ∈ m.primeFactors ∩ D, (q - 1).factorization r
      ≤ ∑ q ∈ D.erase p, (q - 1).factorization r :=
    Finset.sum_le_sum_of_subset hsub
  have heq : ∑ q ∈ D.erase p, (q - 1).factorization r + (p - 1).factorization r
      = ∑ q ∈ D, (q - 1).factorization r := Finset.sum_erase_add D _ hp
  have hval : (φ m).factorization r = (∏ p ∈ D, (p - 1)).factorization r := by rw [hφ]
  rw [hL, hsplit, hR] at hval
  have := hpos p hp
  omega

/-! ## Local blocking through the Davenport constant

A finite set `D` of odd primes is *locally blocked at `z`* if for every `G ⊆ D` with `|G| ≥ 2`
some prime `ℓ ≤ z` divides `1 + N_G`.  The definitions follow `erdos51_sprint2.lean`. -/

/-- **Davenport's bound `D(H) ≤ |H|`.** In a finite commutative group, any finset of at least
`|H|` indices has a nonempty subset on which `f` multiplies to `1`. -/
theorem exists_prod_eq_one {H : Type*} [CommGroup H] [Fintype H] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → H) (hs : Fintype.card H ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ ∏ x ∈ t, f x = 1 := by
  set l := s.toList with hl
  have hlen : l.length = s.card := Finset.length_toList s
  have hnd : l.Nodup := Finset.nodup_toList s
  let g : Fin (s.card + 1) → H := fun i => ((l.take i).map f).prod
  have hcard : Fintype.card H < Fintype.card (Fin (s.card + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have key : ∀ i j : Fin (s.card + 1), (i : ℕ) < j → g i = g j →
      ∃ t ⊆ s, t.Nonempty ∧ ∏ x ∈ t, f x = 1 := by
    intro i j hlt hg
    set u := (l.drop i).take (j - i) with hu
    have hsub : u.Sublist l := (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have hund : u.Nodup := hsub.nodup hnd
    have hsplit : l.take j = l.take i ++ u := by
      rw [hu, ← List.take_add]
      congr 1
      omega
    have hprod : (u.map f).prod = 1 := by
      have h1 : g j = g i * (u.map f).prod := by
        show ((l.take j).map f).prod = ((l.take i).map f).prod * (u.map f).prod
        rw [hsplit, List.map_append, List.prod_append]
      rw [← hg] at h1
      exact (mul_eq_left.1 h1.symm)
    refine ⟨u.toFinset, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_toList.1 (hsub.subset hx)
    · have hj : (j : ℕ) ≤ s.card := Nat.lt_succ_iff.1 j.2
      have hlenu : u.length = j - i := by
        rw [hu, List.length_take, List.length_drop, hlen]
        omega
      have hne : u ≠ [] := by
        intro h
        rw [h, List.length_nil] at hlenu
        omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil u hne
      exact ⟨x, List.mem_toFinset.2 hx⟩
    · rw [List.prod_toFinset _ hund]
      exact hprod
  rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j => hij (Fin.ext h)) with h | h
  · exact key i j h hg
  · exact key j i h hg.symm

/-- The primes `5 ≤ ℓ ≤ z`. -/
def bigPrimesUpTo (z : ℕ) : Finset ℕ := (Finset.range (z + 1)).filter fun ℓ => ℓ.Prime ∧ 5 ≤ ℓ

/-- The odd primes up to `z` (as in `erdos51_sprint2.lean`). -/
def oddPrimesUpTo (z : ℕ) : Finset ℕ := (Finset.range (z + 1)).filter fun ℓ => ℓ.Prime ∧ ℓ ≠ 2

/-- `D` is locally blocked at `z`: for every `G ⊆ D` with `|G| ≥ 2`, some prime `ℓ ≤ z` divides
`1 + N_G` (as in `erdos51_sprint2.lean`). -/
def LocallyBlocked (z : ℕ) (D : Finset ℕ) : Prop :=
  ∀ G ⊆ D, 2 ≤ G.card → ∃ ℓ, ℓ.Prime ∧ ℓ ≤ z ∧ ℓ ∣ ∏ d ∈ G, (d - 1) + 1

/-- Every element of `bigPrimesUpTo z` is prime. -/
theorem prime_of_mem_big {z : ℕ} (ℓ : bigPrimesUpTo z) : (ℓ : ℕ).Prime :=
  (Finset.mem_filter.1 ℓ.2).2.1

/-- The primality of the elements of `bigPrimesUpTo z`, as an instance. -/
instance factPrime (z : ℕ) (ℓ : bigPrimesUpTo z) : Fact (ℓ : ℕ).Prime := ⟨prime_of_mem_big ℓ⟩

/-- `H'_z = ∏_{5 ≤ ℓ ≤ z} (ZMod ℓ)ˣ`. -/
abbrev Hz (z : ℕ) : Type := (ℓ : bigPrimesUpTo z) → (ZMod (ℓ : ℕ))ˣ

/-- The residue vector of `d`: `d - 1 mod ℓ`, replaced by `1` when `d ≡ 1 (mod ℓ)`. -/
noncomputable def residueVector (z d : ℕ) : Hz z := fun ℓ =>
  if h : ((d : ZMod (ℓ : ℕ)) - 1) = 0 then 1 else Units.mk0 ((d : ZMod (ℓ : ℕ)) - 1) h

/-- `|H'_z| = ∏_{5 ≤ ℓ ≤ z} (ℓ - 1)`. -/
theorem card_Hz (z : ℕ) : Fintype.card (Hz z) = ∏ ℓ ∈ bigPrimesUpTo z, (ℓ - 1) := by
  rw [Fintype.card_pi]
  rw [← Finset.prod_coe_sort (bigPrimesUpTo z) (fun ℓ => ℓ - 1)]
  apply Finset.prod_congr rfl
  intro ℓ _
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (prime_of_mem_big ℓ)]

/-- **Key step.** Let `G` be a nonempty set of primes above `z ≥ 3` whose residue vectors multiply
to `1` in `H'_z`.  Then no prime `ℓ ≤ z` divides `1 + N_G`. -/
theorem not_dvd_of_prod_residueVector_eq_one {z : ℕ} (hz : 3 ≤ z) {G : Finset ℕ}
    (hG : ∀ d ∈ G, d.Prime ∧ z < d) (hne : G.Nonempty) (hu : ∏ d ∈ G, residueVector z d = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓz : ℓ ≤ z) : ¬ ℓ ∣ ∏ d ∈ G, (d - 1) + 1 := by
  have hodd : ∀ d ∈ G, Odd d := fun d hd =>
    (hG d hd).1.odd_of_ne_two (by have := (hG d hd).2; omega)
  by_cases h2 : ℓ = 2
  · subst h2
    obtain ⟨d0, hd0⟩ := hne
    have hev : 2 ∣ ∏ d ∈ G, (d - 1) := by
      apply dvd_trans _ (Finset.dvd_prod_of_mem _ hd0)
      obtain ⟨k, hk⟩ := hodd d0 hd0
      exact ⟨k, by omega⟩
    omega
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, Nat.cast_one]
  have hcast : ∀ d ∈ G, ((d - 1 : ℕ) : ZMod ℓ) = (d : ZMod ℓ) - 1 := fun d hd => by
    rw [Nat.cast_sub (hG d hd).1.one_lt.le, Nat.cast_one]
  rw [Finset.prod_congr rfl hcast]
  by_cases h3 : ℓ = 3
  · -- each factor is `0` or `1` modulo `3`
    subst h3
    have hfac : ∀ d ∈ G, (d : ZMod 3) - 1 = 0 ∨ (d : ZMod 3) - 1 = 1 := by
      intro d hd
      have hd3 : (d : ZMod 3) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h3d
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hG d hd).1).1 h3d
        have := (hG d hd).2
        omega
      generalize (d : ZMod 3) = x at hd3 ⊢
      fin_cases x
      · exact absurd rfl hd3
      · left; rfl
      · right; rfl
    have hprod : ∀ s ⊆ G, ∏ d ∈ s, ((d : ZMod 3) - 1) = 0 ∨ ∏ d ∈ s, ((d : ZMod 3) - 1) = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => right; simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ih' := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
        rcases hfac a (hs (Finset.mem_insert_self a s)) with h | h <;> rw [h]
        · left; simp
        · rcases ih' with h' | h' <;> rw [h'] <;> simp
    rcases hprod G subset_rfl with h | h <;> rw [h]
    · simp
    · intro h11
      have : ((1 + 1 : ℕ) : ZMod 3) = 0 := by rw [Nat.cast_add, Nat.cast_one]; exact h11
      rw [ZMod.natCast_eq_zero_iff] at this
      omega
  · -- `ℓ ≥ 5`
    have := Fact.mk hℓ
    have hℓ5 : 5 ≤ ℓ := by
      have := hℓ.two_le
      by_contra hcon
      push Not at hcon
      interval_cases ℓ
      · exact h2 rfl
      · exact h3 rfl
      · exact absurd hℓ (by decide)
    have hmem : ℓ ∈ bigPrimesUpTo z := by
      simp only [bigPrimesUpTo, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hℓ, hℓ5⟩
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    by_cases hone : ∃ d ∈ G, (d : ZMod ℓ) - 1 = 0
    · obtain ⟨d, hd, hd0⟩ := hone
      rw [Finset.prod_eq_zero hd hd0, zero_add]
      exact one_ne_zero
    · push Not at hone
      have hval : ∀ d ∈ G,
          (d : ZMod ℓ) - 1 = ((residueVector z d ⟨ℓ, hmem⟩ : (ZMod ℓ)ˣ) : ZMod ℓ) := by
        intro d hd
        simp [residueVector, hone d hd]
      rw [Finset.prod_congr rfl hval, ← Units.coe_prod, ← Finset.prod_apply, hu]
      simp only [Pi.one_apply, Units.val_one]
      intro h
      apply h2ne
      rw [← h]
      norm_num

/-- **Local blocking.** Let `z ≥ 3` and let `D` be a finite set of odd primes, locally blocked at
`z`.  Then `|D| ≤ π_odd(z) + |H'_z|`, where `|H'_z| = ∏_{5 ≤ ℓ ≤ z} (ℓ - 1)`.  This improves
`card_le_of_locallyBlocked` of `erdos51_sprint2.lean`, whose bound is `π_odd(z) + (Λ - 1) Λ`
with `Λ = ∏_{3 ≤ ℓ ≤ z} (ℓ - 1)`. -/
theorem card_le_of_locallyBlocked_davenport {z : ℕ} (hz : 3 ≤ z) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d.Prime ∧ d ≠ 2) (h : LocallyBlocked z D) :
    D.card ≤ (oddPrimesUpTo z).card + ∏ ℓ ∈ bigPrimesUpTo z, (ℓ - 1) := by
  classical
  set Ds := D.filter (· ≤ z)
  set Db := D.filter (fun d => ¬ d ≤ z)
  have hsplit : D.card = Ds.card + Db.card := (Finset.card_filter_add_card_filter_not _).symm
  have hs : Ds.card ≤ (oddPrimesUpTo z).card := by
    apply Finset.card_le_card
    intro d hd
    have := Finset.mem_filter.1 hd
    simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hD d this.1).1, (hD d this.1).2⟩
  have hDb : ∀ d ∈ Db, d ∈ D ∧ d.Prime ∧ z < d := fun d hd => by
    have := Finset.mem_filter.1 hd
    exact ⟨this.1, (hD d this.1).1, by omega⟩
  -- a zero-sum group of size at least two contradicts local blocking
  have hbad : ∀ G ⊆ Db, 2 ≤ G.card → ∏ d ∈ G, residueVector z d = 1 → False := by
    intro G hGsub hG2 hGu
    have hGD : G ⊆ D := fun x hx => (hDb x (hGsub hx)).1
    obtain ⟨ℓ, hℓ, hℓz, hdvd⟩ := h G hGD hG2
    exact not_dvd_of_prod_residueVector_eq_one hz
      (fun d hd => ⟨(hDb d (hGsub hd)).2.1, (hDb d (hGsub hd)).2.2⟩)
      (Finset.card_pos.1 (by omega)) hGu hℓ hℓz hdvd
  have hb : Db.card ≤ Fintype.card (Hz z) := by
    by_contra hcon
    push Not at hcon
    set E := Db.filter (fun d => residueVector z d = 1)
    by_cases hE : 2 ≤ E.card
    · obtain ⟨G, hGE, hGc⟩ := Finset.exists_subset_card_eq hE
      apply hbad G (fun x hx => (Finset.mem_filter.1 (hGE hx)).1) (by omega)
      exact Finset.prod_eq_one fun d hd => (Finset.mem_filter.1 (hGE hd)).2
    · set F := Db.filter (fun d => residueVector z d ≠ 1)
      have hEF : E.card + F.card = Db.card := Finset.card_filter_add_card_filter_not _
      obtain ⟨t, htF, htne, htu⟩ := exists_prod_eq_one F (residueVector z) (by omega)
      apply hbad t (fun x hx => (Finset.mem_filter.1 (htF hx)).1) _ htu
      by_contra h1
      push Not at h1
      have hcard1 : t.card = 1 := by
        have := Finset.card_pos.2 htne
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      rw [hx, Finset.prod_singleton] at htu
      exact (Finset.mem_filter.1 (htF (by rw [hx]; exact Finset.mem_singleton_self x))).2 htu
  rw [card_Hz] at hb
  omega

/-- At `z = 3` the bound of `card_le_of_locallyBlocked_davenport` is `1 + 1 = 2`.  It is attained by
`{3, 5}`, whose merge number `9` is divisible by `3`. -/
example : (oddPrimesUpTo 3).card + ∏ ℓ ∈ bigPrimesUpTo 3, (ℓ - 1) = 2 := by decide

/-- At `z = 5` the bound is `2 + 4 = 6`; `card_le_of_locallyBlocked` of `erdos51_sprint2.lean`
gives `58`. -/
example : (oddPrimesUpTo 5).card + ∏ ℓ ∈ bigPrimesUpTo 5, (ℓ - 1) = 6 := by decide

/-! ## Combined-blocking lemmas

For a finite set `S`, `prodSubOne S = ∏_{d ∈ S} (d - 1)`, and the merge number of `S` is
`prodSubOne S + 1`. The pair merge of `a` and `b` is `(a - 1)(b - 1) + 1`. -/

/-- For `d ≥ 1`, the cast of the natural number `d - 1` to `ZMod n` is `d - 1`. -/
theorem cast_sub_one {n d : ℕ} (hd : 1 ≤ d) : ((d - 1 : ℕ) : ZMod n) = (d : ZMod n) - 1 := by
  rw [Nat.cast_sub hd, Nat.cast_one]

/-- **The cyclic triple is impossible.** No primes `3 ≤ x < y < w` satisfy `w ∣ (x-1)(y-1)+1`,
`y ∣ (x-1)(w-1)+1` and `x ∣ (y-1)(w-1)+1`.  Solutions in odd integers that are not all prime
exist, e.g. `5, 15, 57`. -/
theorem false_of_cyclic_triple {x y w : ℕ} (hx : x.Prime) (hy : y.Prime) (hw : w.Prime)
    (hx3 : 3 ≤ x) (hxy : x < y) (hyw : y < w)
    (h1 : w ∣ (x - 1) * (y - 1) + 1) (h2 : y ∣ (x - 1) * (w - 1) + 1)
    (h3 : x ∣ (y - 1) * (w - 1) + 1) : False := by
  obtain ⟨k, hk⟩ := h1
  -- `k < x - 1`
  have hk_lt : k < x - 1 := by
    by_contra hcon
    push Not at hcon
    have hA : (x - 1) * w ≤ w * k := by
      rw [mul_comm]; exact Nat.mul_le_mul_left w hcon
    have hB : (x - 1) * (y - 1) + 1 < (x - 1) * w := by
      have hy1 : y - 1 + 1 ≤ w := by omega
      have : (x - 1) * (y - 1 + 1) ≤ (x - 1) * w := Nat.mul_le_mul_left _ hy1
      have : (x - 1) * (y - 1 + 1) = (x - 1) * (y - 1) + (x - 1) := by ring
      omega
    omega
  -- work modulo `y`
  have hyk : y ∣ k + x - 1 := by
    have := Fact.mk hy
    have e1 : ((x : ZMod y) - 1) * ((y : ZMod y) - 1) + 1 = (w : ZMod y) * k := by
      have := congrArg (fun n : ℕ => (n : ZMod y)) hk
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
      rw [cast_sub_one (show 1 ≤ x by omega), cast_sub_one (show 1 ≤ y by omega)] at this
      exact this
    have e2 : ((x : ZMod y) - 1) * ((w : ZMod y) - 1) + 1 = 0 := by
      rw [← cast_sub_one (show 1 ≤ x by omega), ← cast_sub_one (show 1 ≤ w by omega)]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h2
    rw [ZMod.natCast_self] at e1
    have key : ((x : ZMod y) - 2) * ((k : ZMod y) + x - 1) = 0 := by
      linear_combination (-(x : ZMod y) + 1) * e1 + (-(k : ZMod y)) * e2
    rcases mul_eq_zero.1 key with h | h
    · exfalso
      have h' : (((x - 2 : ℕ)) : ZMod y) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have : 0 < x - 2 := by omega
      have := Nat.le_of_dvd this h'
      omega
    · have h' : (((k + x - 1 : ℕ)) : ZMod y) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; exact h
      exact (ZMod.natCast_eq_zero_iff _ _).1 h'
  have hk_eq : k + x - 1 = y := by
    obtain ⟨m, hm⟩ := hyk
    have hpos : 0 < k + x - 1 := by omega
    rcases m with _ | _ | m
    · omega
    · omega
    · have : y * (m + 1 + 1) ≥ 2 * y := by nlinarith
      omega
  -- work modulo `x`
  have := Fact.mk hx
  have e1 : ((x : ZMod x) - 1) * ((y : ZMod x) - 1) + 1 = (w : ZMod x) * k := by
    have := congrArg (fun n : ℕ => (n : ZMod x)) hk
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
    rw [cast_sub_one (show 1 ≤ x by omega), cast_sub_one (show 1 ≤ y by omega)] at this
    exact this
  have e3 : ((y : ZMod x) - 1) * ((w : ZMod x) - 1) + 1 = 0 := by
    rw [← cast_sub_one (show 1 ≤ y by omega), ← cast_sub_one (show 1 ≤ w by omega)]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 h3
  have ek : (k : ZMod x) + x - 1 = y := by
    have := congrArg (fun n : ℕ => (n : ZMod x)) hk_eq
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  rw [ZMod.natCast_self] at e1 ek
  have key : (2 : ZMod x) * y * w = 0 := by
    linear_combination (-1 : ZMod x) * e1 + e3 + (-(w : ZMod x)) * ek
  have h2y : ((2 * y * w : ℕ) : ZMod x) = 0 := by push_cast; exact key
  rw [ZMod.natCast_eq_zero_iff] at h2y
  rcases (Nat.Prime.dvd_mul hx).1 h2y with h | h
  · rcases (Nat.Prime.dvd_mul hx).1 h with h | h
    · have := Nat.le_of_dvd (by norm_num) h; omega
    · rcases (Nat.prime_dvd_prime_iff_eq hx hy).1 h with rfl; omega
  · rcases (Nat.prime_dvd_prime_iff_eq hx hw).1 h with rfl; omega

/-- **No blocker above a pair is `≡ 2` modulo its larger element.** If `u < v` are primes,
`3 ≤ u`, `v < c` and `c ∣ (u - 1)(v - 1) + 1`, then `c % v ≠ 2`. -/
theorem not_two_of_dvd_above {u v c : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hu3 : 3 ≤ u) (huv : u < v) (hvc : v < c) (h : c ∣ (u - 1) * (v - 1) + 1) : c % v ≠ 2 := by
  intro hmod
  obtain ⟨k, hk⟩ := h
  have hcv := Nat.div_add_mod c v
  rw [hmod] at hcv
  set t := c / v with ht
  -- `k < u - 1`
  have hk_lt : k < u - 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : c * (u - 1) ≤ c * k := Nat.mul_le_mul_left c hcon
    have h2 : (v + 1) * (u - 1) ≤ c * (u - 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (v + 1) * (u - 1) = (u - 1) * (v - 1) + 2 * (u - 1) := by
      rcases Nat.exists_eq_add_of_le (show 1 ≤ v by omega) with ⟨a, rfl⟩
      simp only [Nat.add_sub_cancel_left]
      ring
    omega
  -- an integer identity: `v (u - 1 - t k) = u + 2k - 2`
  have hk' : ((u : ℤ) - 1) * ((v : ℤ) - 1) + 1 = (c : ℤ) * k := by
    have : (((u - 1) * (v - 1) + 1 : ℕ) : ℤ) = ((c * k : ℕ) : ℤ) := by rw [hk]
    push_cast [Nat.cast_sub (show 1 ≤ u by omega), Nat.cast_sub (show 1 ≤ v by omega)] at this
    linarith
  have hc' : (c : ℤ) = (v : ℤ) * t + 2 := by
    have : ((v * t + 2 : ℕ) : ℤ) = (c : ℤ) := by rw [hcv]
    push_cast at this
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = (u : ℤ) - 1 - t * k := ⟨_, rfl⟩
  have hvq : (v : ℤ) * q = u + 2 * k - 2 := by
    rw [hq]; linear_combination hk' + (k : ℤ) * hc'
  have hvpos : (0 : ℤ) < v := by exact_mod_cast hv.pos
  have hq_pos : 0 < q := by
    by_contra hn
    push Not at hn
    have : (v : ℤ) * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hvpos.le hn
    have : (3 : ℤ) ≤ u := by exact_mod_cast hu3
    linarith
  have hq_lt : q < 3 := by
    by_contra hn
    push Not at hn
    have : (v : ℤ) * 3 ≤ (v : ℤ) * q := mul_le_mul_of_nonneg_left hn hvpos.le
    have h1 : (k : ℤ) < u - 1 := by
      have := hk_lt; zify [show 1 ≤ u by omega] at this; linarith
    have h2 : (u : ℤ) < v := by exact_mod_cast huv
    linarith
  have hu_odd : u % 2 = 1 := Nat.odd_iff.1 (hu.odd_of_ne_two (by omega))
  interval_cases q
  · -- `q = 1`: `t k = u - 2` and `v = k (t + 2)`
    have htk : (t : ℤ) * k = u - 2 := by linarith
    have hvk : (v : ℤ) = k * (t + 2) := by linear_combination hvq - htk
    have hvk' : v = k * (t + 2) := by exact_mod_cast hvk
    have hkv : k ∣ v := ⟨t + 2, hvk'⟩
    rcases (Nat.dvd_prime hv).1 hkv with h1 | h1
    · subst h1
      push_cast at htk hvk
      have : (v : ℤ) = u := by linarith
      have : v = u := by exact_mod_cast this
      omega
    · omega
  · -- `q = 2`: then `u` is even
    have : (2 : ℤ) * v + 2 = u + 2 * k := by linarith
    have : 2 * v + 2 = u + 2 * k := by exact_mod_cast this
    omega

/-- **Rescue is unique.** If `β` is prime and `c₁, c₂ < β` (both at least `1`) satisfy
`β ∣ (cᵢ - 1) N + 1`, then `c₁ = c₂`.  So an element of `T` rescues at most one `c`. -/
theorem rescue_unique {β N c₁ c₂ : ℕ} (hβ : β.Prime) (h1 : 1 ≤ c₁) (h2 : 1 ≤ c₂)
    (hc1 : c₁ < β) (hc2 : c₂ < β) (d1 : β ∣ (c₁ - 1) * N + 1) (d2 : β ∣ (c₂ - 1) * N + 1) :
    c₁ = c₂ := by
  have := Fact.mk hβ
  have e1 : ((c₁ : ZMod β) - 1) * N + 1 = 0 := by
    rw [← cast_sub_one h1]; exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 d1
  have e2 : ((c₂ : ZMod β) - 1) * N + 1 = 0 := by
    rw [← cast_sub_one h2]; exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 d2
  have hN : (N : ZMod β) ≠ 0 := by
    intro h0; rw [h0] at e1; simp at e1
  have hdiff : ((c₁ : ZMod β) - c₂) * N = 0 := by linear_combination e1 - e2
  rcases mul_eq_zero.1 hdiff with h | h
  · have heq : (c₁ : ZMod β) = c₂ := sub_eq_zero.1 h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at heq
    exact heq
  · exact absurd h hN

/-- **Class merges of sizes `≡ 0, 1 (mod ℓ - 1)` avoid `ℓ`.** Let `ℓ` be an odd prime and let
every element of `G` be `≡ r (mod ℓ)` with `ℓ ∤ r`.  If `ℓ - 1` divides `|G|` or `|G| - 1`, and
`G ≠ ∅`, then `ℓ ∤ 1 + N_G`. -/
theorem not_dvd_of_class_sizes {ℓ r : ℕ} {G : Finset ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hG1 : ∀ d ∈ G, 1 ≤ d) (hGr : ∀ d ∈ G, d % ℓ = r % ℓ) (hr : ¬ ℓ ∣ r)
    (hne : G.Nonempty) (hsize : (ℓ - 1) ∣ G.card ∨ (ℓ - 1) ∣ G.card - 1) :
    ¬ ℓ ∣ ∏ d ∈ G, (d - 1) + 1 := by
  have := Fact.mk hℓ
  have hcast : ∀ d ∈ G, ((d - 1 : ℕ) : ZMod ℓ) = (r : ZMod ℓ) - 1 := by
    intro d hd
    rw [cast_sub_one (hG1 d hd)]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff']
    exact hGr d hd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, Nat.cast_one,
    Finset.prod_congr rfl hcast, Finset.prod_const]
  have hcard : 1 ≤ G.card := Finset.card_pos.2 hne
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hℓ.two_le
    omega
  have hr0 : (r : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hr
  by_cases hx : (r : ZMod ℓ) - 1 = 0
  · rw [hx, zero_pow (by omega), zero_add]; exact one_ne_zero
  · have hferm : ((r : ZMod ℓ) - 1) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    rcases hsize with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, pow_mul, hferm, one_pow]
      intro h; apply h2; linear_combination h
    · have : G.card = (ℓ - 1) * m + 1 := by omega
      rw [this, pow_succ, pow_mul, hferm, one_pow, one_mul]
      intro h; apply hr0; linear_combination h

/-- `prodSubOne S = ∏_{d ∈ S} (d - 1)`. -/
def prodSubOne (S : Finset ℕ) : ℕ := ∏ d ∈ S, (d - 1)

/-- Every subset of `C` with `k` or `k + 1` elements has an element dividing its merge number. -/
def KBlocked (k : ℕ) (C : Finset ℕ) : Prop :=
  ∀ S ⊆ C, (S.card = k ∨ S.card = k + 1) → ∃ β ∈ S, β ∣ prodSubOne S + 1

/-- The bad set of `T`: the `c ∈ C` below every element of `T` with `¬ c ∣ (c - 1) N_T + 1`. -/
def bad (C T : Finset ℕ) : Finset ℕ :=
  C.filter fun c => (∀ t ∈ T, c < t) ∧ ¬ c ∣ (c - 1) * prodSubOne T + 1

/-- **Bad elements are few.** If `C` is a set of primes that is `k`-blocked and `T ⊆ C` has
`k - 1` or `k` elements, then at most `|T|` elements of `C` below `T` are bad for `T`: each is
rescued by an element of `T`, and `rescue_unique` makes the rescue injective. -/
theorem card_bad_le {k : ℕ} {C T : Finset ℕ} (hC : ∀ c ∈ C, c.Prime) (hk : KBlocked k C)
    (hT : T ⊆ C) (hTk : T.card + 1 = k ∨ T.card + 1 = k + 1) :
    (bad C T).card ≤ T.card := by
  have key : ∀ c ∈ bad C T, ∃ β ∈ T, β ∣ (c - 1) * prodSubOne T + 1 := by
    intro c hc
    obtain ⟨hcC, hlt, hnd⟩ := Finset.mem_filter.1 hc
    have hcT : c ∉ T := fun h => lt_irrefl c (hlt c h)
    have hS : insert c T ⊆ C := Finset.insert_subset hcC hT
    have hScard : (insert c T).card = T.card + 1 := Finset.card_insert_of_notMem hcT
    obtain ⟨β, hβS, hβ⟩ := hk _ hS (by omega)
    have hNS : prodSubOne (insert c T) = (c - 1) * prodSubOne T := by
      unfold prodSubOne; rw [Finset.prod_insert hcT]
    rw [hNS] at hβ
    rcases Finset.mem_insert.1 hβS with rfl | hβT
    · exact absurd hβ hnd
    · exact ⟨β, hβT, hβ⟩
  choose! f hfT hfdvd using key
  apply Finset.card_le_card_of_injOn f (fun c hc => hfT c hc)
  intro c₁ hc₁ c₂ hc₂ heq
  have h1 := Finset.mem_filter.1 hc₁
  have h2 := Finset.mem_filter.1 hc₂
  have hβ : (f c₁).Prime := hC _ (hT (hfT c₁ hc₁))
  have hc1lt : c₁ < f c₁ := h1.2.1 _ (hfT c₁ hc₁)
  have hc2lt : c₂ < f c₁ := by rw [heq]; exact h2.2.1 _ (hfT c₂ hc₂)
  have d1 := hfdvd c₁ hc₁
  have d2 : f c₁ ∣ (c₂ - 1) * prodSubOne T + 1 := by rw [heq]; exact hfdvd c₂ hc₂
  exact rescue_unique hβ (hC c₁ h1.1).one_lt.le (hC c₂ h2.1).one_lt.le hc1lt hc2lt d1 d2

/-- **Near-chain lemma** (Lemma 4.27(b) of the note). Let `k ≥ 2` and let `C` be a finite set of
primes `≥ 3` in which every subset of size `k` or `k + 1` has an element dividing its merge
number.  If at least `k - 1` elements of `C` lie above `e ∈ C`, then `e ≡ 2 (mod c)` for all
`c ∈ C` below `e` except at most `2 k - 1` of them. -/
theorem card_filter_mod_ne_two_le {k : ℕ} (hk2 : 2 ≤ k) {C : Finset ℕ}
    (hC : ∀ c ∈ C, c.Prime ∧ 3 ≤ c)
    (hk : KBlocked k C) {e : ℕ} (he : e ∈ C) (habove : k - 1 ≤ (C.filter (e < ·)).card) :
    (C.filter fun c => c < e ∧ e % c ≠ 2).card ≤ 2 * k - 1 := by
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq habove
  have hT₀C : T₀ ⊆ C := fun x hx => (Finset.mem_filter.1 (hT₀sub hx)).1
  have hT₀e : ∀ t ∈ T₀, e < t := fun x hx => (Finset.mem_filter.1 (hT₀sub hx)).2
  have heT₀ : e ∉ T₀ := fun h => lt_irrefl e (hT₀e e h)
  have hT₁C : insert e T₀ ⊆ C := Finset.insert_subset he hT₀C
  have hT₁card : (insert e T₀).card = k := by
    rw [Finset.card_insert_of_notMem heT₀]; omega
  have hCp : ∀ c ∈ C, c.Prime := fun c hc => (hC c hc).1
  have hsub : (C.filter fun c => c < e ∧ e % c ≠ 2) ⊆ bad C T₀ ∪ bad C (insert e T₀) := by
    intro c hc
    obtain ⟨hcC, hce, hmod⟩ := Finset.mem_filter.1 hc
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hlt0 : ∀ t ∈ T₀, c < t := fun t ht => lt_trans hce (hT₀e t ht)
    have hlt1 : ∀ t ∈ insert e T₀, c < t := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hce
      · exact hlt0 t ht
    have d0 : c ∣ (c - 1) * prodSubOne T₀ + 1 := by
      by_contra h; exact hnot.1 (Finset.mem_filter.2 ⟨hcC, hlt0, h⟩)
    have d1 : c ∣ (c - 1) * prodSubOne (insert e T₀) + 1 := by
      by_contra h; exact hnot.2 (Finset.mem_filter.2 ⟨hcC, hlt1, h⟩)
    have hN1 : prodSubOne (insert e T₀) = (e - 1) * prodSubOne T₀ := by
      unfold prodSubOne; rw [Finset.prod_insert heT₀]
    rw [hN1] at d1
    have hc3 := (hC c hcC).2
    have he3 := (hC e he).2
    have : Fact c.Prime := ⟨(hC c hcC).1⟩
    have z0 : ((c : ZMod c) - 1) * (prodSubOne T₀ : ZMod c) + 1 = 0 := by
      rw [← cast_sub_one (show 1 ≤ c by omega)]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 d0
    have z1 : ((c : ZMod c) - 1) * (((e : ZMod c) - 1) * (prodSubOne T₀ : ZMod c)) + 1 = 0 := by
      rw [← cast_sub_one (show 1 ≤ c by omega), ← cast_sub_one (show 1 ≤ e by omega)]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 d1
    rw [ZMod.natCast_self] at z0 z1
    have he2 : (e : ZMod c) = ((2 : ℕ) : ZMod c) := by
      push_cast
      linear_combination ((e : ZMod c) - 1) * z0 - z1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 2 < c by omega)] at he2
    exact hmod he2
  calc (C.filter fun c => c < e ∧ e % c ≠ 2).card
      ≤ (bad C T₀ ∪ bad C (insert e T₀)).card := Finset.card_le_card hsub
    _ ≤ (bad C T₀).card + (bad C (insert e T₀)).card := Finset.card_union_le _ _
    _ ≤ T₀.card + (insert e T₀).card :=
        add_le_add (card_bad_le hCp hk hT₀C (by omega)) (card_bad_le hCp hk hT₁C (by omega))
    _ = 2 * k - 1 := by omega

/-- **Growth.** For a set `C` of primes `≥ 3` and any `e`, `e - 2` is divisible by the product of
the elements `c < e` of `C` with `e ≡ 2 (mod c)`.  Under the hypotheses of
`card_filter_mod_ne_two_le` these are all the elements of `C` below `e` except at most
`2 k - 1`. -/
theorem prod_good_dvd {C : Finset ℕ} (hC : ∀ c ∈ C, c.Prime ∧ 3 ≤ c) (e : ℕ) :
    ∏ c ∈ C.filter (fun c => c < e ∧ e % c = 2), c ∣ e - 2 := by
  apply Finset.prod_primes_dvd
  · intro c hc; exact (hC c (Finset.mem_filter.1 hc).1).1.prime
  · intro c hc
    have h := (Finset.mem_filter.1 hc).2.2
    have hd := Nat.div_add_mod e c
    rw [h] at hd
    exact ⟨e / c, by omega⟩

/-! ## The 2-power group-size lemma

Let `ℓ` be an odd prime with `2 ^ (a + 1) ∤ ℓ - 1`.  Then a group of `2 ^ a` integers that are all
congruent modulo `ℓ` has a merge number prime to `ℓ`.  With `a = max_{3 ≤ ℓ ≤ w} v₂(ℓ - 1)` the
hypothesis holds for every odd prime `ℓ ≤ w` at once. -/

/-- **The 2-power group-size lemma.** Let `ℓ` be an odd prime with `2 ^ (a + 1) ∤ ℓ - 1`.  Then no
`c ∈ ZMod ℓ` satisfies `c ^ (2 ^ a) = -1`. -/
theorem pow_two_pow_ne_neg_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a : ℕ}
    (hdiv : ¬ 2 ^ (a + 1) ∣ ℓ - 1) (c : ZMod ℓ) : c ^ (2 ^ a) ≠ -1 := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hle := Nat.le_of_dvd (by norm_num) h'
    have hge := hℓ.out.two_le
    omega
  have hne : (1 : ZMod ℓ) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  intro h
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at h
    exact one_ne_zero (by linear_combination h : (1 : ZMod ℓ) = 0)
  have hsq : c ^ (2 ^ (a + 1)) = 1 := by
    rw [pow_succ, pow_mul, h]
    norm_num
  have hord : orderOf c ∣ 2 ^ (a + 1) := orderOf_dvd_of_pow_eq_one hsq
  have hord2 : orderOf c ∣ ℓ - 1 := ZMod.orderOf_dvd_card_sub_one hc
  obtain ⟨m, hm, hm'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hord
  by_cases hma : m ≤ a
  · have hdv : orderOf c ∣ 2 ^ a := by
      rw [hm']
      exact Nat.pow_dvd_pow 2 hma
    have h1 : c ^ (2 ^ a) = 1 := orderOf_dvd_iff_pow_eq_one.1 hdv
    exact hne (h1 ▸ h)
  · have hm2 : m = a + 1 := by omega
    rw [hm', hm2] at hord2
    exact hdiv hord2

/-- **The 2-power group-size lemma, merge form.** Let `ℓ` be an odd prime with
`2 ^ (a + 1) ∤ ℓ - 1`.  If `G` has `2 ^ a` elements, all at least `1` and all congruent modulo `ℓ`,
then `ℓ ∤ 1 + ∏_{d ∈ G} (d - 1)`. -/
theorem not_dvd_merge_of_congr {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2) {a : ℕ}
    (hdiv : ¬ 2 ^ (a + 1) ∣ ℓ - 1) (G : Finset ℕ) (hG : G.card = 2 ^ a) (r : ℕ)
    (hr : ∀ d ∈ G, d % ℓ = r % ℓ) (h1 : ∀ d ∈ G, 1 ≤ d) :
    ¬ ℓ ∣ ∏ d ∈ G, (d - 1) + 1 := by
  intro hdvd
  have hcast : ((∏ d ∈ G, (d - 1) + 1 : ℕ) : ZMod ℓ) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hprod : ((∏ d ∈ G, (d - 1) : ℕ) : ZMod ℓ) = ((r : ZMod ℓ) - 1) ^ (2 ^ a) := by
    rw [Nat.cast_prod, ← hG, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [Nat.cast_sub (h1 d hd), Nat.cast_one]
    congr 1
    exact (ZMod.natCast_eq_natCast_iff' d r ℓ).2 (hr d hd)
  push_cast at hcast
  rw [← Nat.cast_prod] at hcast
  rw [hprod] at hcast
  exact pow_two_pow_ne_neg_one hodd hdiv ((r : ZMod ℓ) - 1) (by linear_combination hcast)

/-- Modulo `5` (where `5 - 1 = 2 ^ 2`), a group of `4` integers `≡ 3 (mod 5)` is not blocked by
`5`, while a group of `2` such integers is. -/
example : ¬ 5 ∣ (3 - 1) ^ 4 + 1 := by norm_num
example : 5 ∣ (3 - 1) ^ 2 + 1 := by norm_num

/-! ## Caps, closed sets, formal fibres and pair lemmas

For a finite set `D` of odd primes put `N_D = ∏_{d ∈ D} (d - 1)`, so that `φ (∏ D) = N_D`.  The set
`D` is *divisor-closed* if every odd prime `q` with `q - 1 ∣ N_D` lies in `D`, and *anchored* if no
element of `D` divides `N_D`.  A set `T ⊆ D` is a *cover* of `D` if, for every `d ∈ D \ T`, every
odd prime factor of `d - 1` lies in `T`.  `Ω(m)` is the number of prime factors of `m` counted with
multiplicity (`ArithmeticFunction.cardFactors`). -/

/-! ### Helpers: positivity, odd products and Fermat primes -/

/-- `primorialRatio k > 0`. -/
theorem primorialRatio_pos (k : ℕ) : 0 < primorialRatio k :=
  Finset.prod_pos fun i _ => factor_pos (nth_prime_two_le i)

/-- A product of odd numbers is odd. -/
theorem odd_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.odd_mul.2 ⟨h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

/-- `∏_{p ∈ D} (p - 1) > 0` for a finite set `D` of primes. -/
theorem prod_sub_one_pos {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) : 0 < ∏ p ∈ D, (p - 1) :=
  Finset.prod_pos fun p hp => by
    have := (hD p hp).two_le
    omega

/-- `(∏_{i < N} (1 + x ^ 2 ^ i)) (1 - x) = 1 - x ^ 2 ^ N`. -/
theorem prod_one_add_pow_two_pow_mul (x : ℝ) (N : ℕ) :
    (∏ i ∈ Finset.range N, (1 + x ^ 2 ^ i)) * (1 - x) = 1 - x ^ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, pow_succ, pow_mul]
    ring

/-- `∏_{i < N} (1 + 2 ^ (-2 ^ i)) = 2 (1 - 2 ^ (-2 ^ N)) < 2`. -/
theorem prod_one_add_half_pow_two_pow_lt_two (N : ℕ) :
    ∏ i ∈ Finset.range N, (1 + (1 / 2 : ℝ) ^ 2 ^ i) < 2 := by
  have h := prod_one_add_pow_two_pow_mul (1 / 2) N
  have hpos : (0 : ℝ) < (1 / 2) ^ 2 ^ N := by positivity
  linarith

/-- **Fermat primes.** A finite set `F` of odd primes `q` with `q - 1` a power of `2` has
`∏_{q ∈ F} q / (q - 1) < 2`. Each such `q` is a Fermat prime `2 ^ 2 ^ i + 1`, with distinct `i`,
and `∏_{i < N} (1 + 2 ^ (-2 ^ i)) < 2`. -/
theorem prod_fermat_lt_two {F : Finset ℕ} (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ ∃ j, q - 1 = 2 ^ j) :
    ∏ q ∈ F, ((q : ℝ) / ((q : ℝ) - 1)) < 2 := by
  classical
  -- each `q ∈ F` is `2 ^ 2 ^ e q + 1`
  set e : ℕ → ℕ := fun q => Nat.log 2 (Nat.log 2 (q - 1)) with he_def
  have he : ∀ q ∈ F, q = 2 ^ 2 ^ e q + 1 := by
    intro q hq
    obtain ⟨hqp, hq2, j, hj⟩ := hF q hq
    have hq3 : 3 ≤ q := by
      have := hqp.two_le
      omega
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj
      omega
    have hqj : q = 2 ^ j + 1 := by omega
    obtain ⟨i, hi⟩ := Nat.pow_of_pow_add_prime one_lt_two hj0 (by rw [← hqj]; exact hqp)
    have hei : e q = i := by
      simp only [he_def, hj, hi, Nat.log_pow one_lt_two]
    rw [hei, ← hi]
    exact hqj
  have hinj : Set.InjOn e F := by
    intro q hq q' hq' h
    rw [he q hq, he q' hq', h]
  have hfac : ∀ q ∈ F, (q : ℝ) / ((q : ℝ) - 1) = 1 + (1 / 2 : ℝ) ^ 2 ^ e q := by
    intro q hq
    have hq' : (q : ℝ) = 2 ^ 2 ^ e q + 1 := by exact_mod_cast he q hq
    have hpos : (0 : ℝ) < 2 ^ 2 ^ e q := by positivity
    rw [hq', add_sub_cancel_right, one_div_pow, add_div, div_self hpos.ne']
  rw [Finset.prod_congr rfl hfac,
    ← Finset.prod_image (f := fun i => 1 + (1 / 2 : ℝ) ^ 2 ^ i) hinj]
  have hI : F.image e ⊆ Finset.range ((F.image e).sup id + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc ∏ i ∈ F.image e, (1 + (1 / 2 : ℝ) ^ 2 ^ i)
      ≤ ∏ i ∈ Finset.range ((F.image e).sup id + 1), (1 + (1 / 2 : ℝ) ^ 2 ^ i) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hI (fun i _ => by positivity)
          fun i _ _ => by
            have : (0 : ℝ) ≤ (1 / 2) ^ 2 ^ i := by positivity
            linarith
    _ < 2 := prod_one_add_half_pow_two_pow_lt_two _

/-- A finite set `F` of primes `q ≠ 2` with `q - 1` a power of `2` has
`∏_{q ∈ F} q < 2 ∏_{q ∈ F} (q - 1)`. This is `prod_fermat_lt_two` in `ℕ`. -/
theorem prod_lt_two_mul_prod_sub_one {F : Finset ℕ}
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ ∃ j, q - 1 = 2 ^ j) :
    ∏ q ∈ F, q < 2 * ∏ q ∈ F, (q - 1) := by
  have h := prod_fermat_lt_two hF
  have hpos : ∀ q ∈ F, (0 : ℝ) < (q : ℝ) - 1 := by
    intro q hq
    have : (2 : ℝ) ≤ q := by exact_mod_cast (hF q hq).1.two_le
    linarith
  rw [Finset.prod_div_distrib, div_lt_iff₀ (Finset.prod_pos hpos)] at h
  have hcast : ((∏ q ∈ F, (q - 1) : ℕ) : ℝ) = ∏ q ∈ F, ((q : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun q hq => by
      rw [Nat.cast_sub (hF q hq).1.one_lt.le, Nat.cast_one]
  have h' : ((∏ q ∈ F, q : ℕ) : ℝ) < ((2 * ∏ q ∈ F, (q - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, hcast]
    push_cast
    linarith
  exact_mod_cast h'

/-! ### The odd-part cap -/

/-- A set `S` of odd primes has `2 ∏_{p ∈ S} p / (p - 1) ≤ primorialRatio (|S| + 1)`: the right
side is `2` times the product over the first `|S|` odd primes. -/
theorem two_mul_prod_le_primorialRatio {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    2 * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ primorialRatio (S.card + 1) := by
  have h2 : 2 ∉ S := fun h => (hS 2 h).2 rfl
  have h := prod_le_primorialRatio (insert 2 S) fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Nat.prime_two
    · exact (hS p hp).1
  rw [Finset.prod_insert h2, Finset.card_insert_of_notMem h2] at h
  have h22 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rwa [h22] at h

/-- `Ω` of a product of primes is the number of factors. -/
theorem cardFactors_prod_primes {ι : Type*} (T : Finset ι) {r : ι → ℕ}
    (hr : ∀ i ∈ T, (r i).Prime) : ArithmeticFunction.cardFactors (∏ i ∈ T, r i) = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hra := hr a (Finset.mem_insert_self a T)
    have hT : ∀ i ∈ T, (r i).Prime := fun i hi => hr i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      ArithmeticFunction.cardFactors_mul hra.ne_zero
        (Finset.prod_ne_zero_iff.2 fun i hi => (hT i hi).ne_zero),
      ArithmeticFunction.cardFactors_apply_prime hra, ih hT]
    ring

/-- If `φ n = 2 ^ e m` with `m` odd, then at most `Ω(m)` prime factors `q` of `n` have `q - 1` not
a power of `2`: each has an odd prime factor `r_q` of `q - 1`, and `∏ r_q` divides `m`. -/
theorem card_le_cardFactors_of_not_two_pow {n e m : ℕ} (he : φ n = 2 ^ e * m) (hm : Odd m)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (hT2 : ∀ q ∈ T, ¬ ∃ j, q - 1 = 2 ^ j) :
    T.card ≤ ArithmeticFunction.cardFactors m := by
  -- an odd prime factor of each `q - 1`
  have hex : ∀ q ∈ T, ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ q - 1 := by
    intro q hq
    have hq1 : q - 1 ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors (hT hq)).two_le
      omega
    by_contra h
    push Not at h
    exact hT2 q hq ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hq1 fun {d} hd hdq => by
      by_contra hd2
      exact h d hd hd2 hdq⟩
  choose! r hr using hex
  have hdvdφ : ∏ q ∈ T, r q ∣ φ n :=
    calc ∏ q ∈ T, r q ∣ ∏ q ∈ T, (q - 1) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (hr q hq).2.2
      _ ∣ ∏ q ∈ n.primeFactors, (q - 1) := Finset.prod_dvd_prod_of_subset _ _ _ hT
      _ ∣ φ n := prod_primeFactors_sub_one_dvd_totient n
  have hodd : Odd (∏ q ∈ T, r q) :=
    odd_prod fun q hq => (hr q hq).1.odd_of_ne_two (hr q hq).2.1
  have hcop : Nat.Coprime (∏ q ∈ T, r q) (2 ^ e) := (Nat.coprime_two_right.2 hodd).pow_right e
  have hdvd : ∏ q ∈ T, r q ∣ m := hcop.dvd_of_dvd_mul_left (he ▸ hdvdφ)
  have hΩ := cardFactors_prod_primes T fun q hq => (hr q hq).1
  obtain ⟨c, hc⟩ := hdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hm0 hc
  have hprod0 : ∏ q ∈ T, r q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hr q hq).1.ne_zero
  rw [hc, ArithmeticFunction.cardFactors_mul hprod0 hc0, hΩ]
  omega

/-- **The odd-part cap.** If `φ n = 2 ^ e m` with `m` odd, then
`ratio n < 2 * primorialRatio (Ω(m) + 1)`.  The prime `2` contributes at most `2`. The odd primes
`q ∣ n` with `q - 1` a power of `2` are Fermat primes and contribute less than `2`. The other prime
factors number at most `Ω(m)`, and contribute at most `primorialRatio (Ω(m) + 1) / 2`. -/
theorem ratio_lt_two_mul_primorialRatio_cardFactors {n e m : ℕ} (he : φ n = 2 ^ e * m)
    (hm : Odd m) :
    ratio n < 2 * primorialRatio (ArithmeticFunction.cardFactors m + 1) := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at he
    have : 0 < 2 ^ e * m := Nat.mul_pos (pow_pos two_pos e) hm.pos
    omega
  set A := n.primeFactors with hA
  set F := A.filter fun q => ∃ j, q - 1 = 2 ^ j with hF_def
  set T := A.filter fun q => ¬ ∃ j, q - 1 = 2 ^ j with hT_def
  have hsplit : ratio n = (∏ q ∈ F, ((q : ℝ) / ((q : ℝ) - 1))) *
      ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [ratio_eq_prod hn0, Finset.prod_filter_mul_prod_filter_not]
  -- the prime `2` and the Fermat primes contribute less than `4`
  have hF : ∏ q ∈ F, ((q : ℝ) / ((q : ℝ) - 1)) < 4 := by
    have hF' : ∏ q ∈ F.erase 2, ((q : ℝ) / ((q : ℝ) - 1)) < 2 := prod_fermat_lt_two fun q hq => by
      obtain ⟨hq2, hqF⟩ := Finset.mem_erase.1 hq
      obtain ⟨hqA, hj⟩ := Finset.mem_filter.1 hqF
      exact ⟨Nat.prime_of_mem_primeFactors hqA, hq2, hj⟩
    by_cases h2 : 2 ∈ F
    · rw [← Finset.mul_prod_erase F _ h2]
      have h22 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
      rw [h22]
      linarith
    · rw [Finset.erase_eq_of_notMem h2] at hF'
      linarith
  -- the other primes number at most `Ω(m)`
  have hTodd : ∀ q ∈ T, q.Prime ∧ q ≠ 2 := by
    intro q hq
    obtain ⟨hqA, hq⟩ := Finset.mem_filter.1 hq
    refine ⟨Nat.prime_of_mem_primeFactors hqA, ?_⟩
    rintro rfl
    exact hq ⟨0, rfl⟩
  have hT : 2 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) ≤ primorialRatio (T.card + 1) :=
    two_mul_prod_le_primorialRatio hTodd
  have hcard : T.card ≤ ArithmeticFunction.cardFactors m :=
    card_le_cardFactors_of_not_two_pow he hm (Finset.filter_subset _ _)
      fun q hq => (Finset.mem_filter.1 hq).2
  have hP : primorialRatio (T.card + 1) ≤ primorialRatio (ArithmeticFunction.cardFactors m + 1) :=
    primorialRatio_mono (by omega)
  have hTpos : 0 < ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) :=
    Finset.prod_pos fun q hq => factor_pos (hTodd q hq).1.two_le
  rw [hsplit]
  calc (∏ q ∈ F, ((q : ℝ) / ((q : ℝ) - 1))) * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1))
      < 4 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := mul_lt_mul_of_pos_right hF hTpos
    _ = 2 * (2 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1))) := by ring
    _ ≤ 2 * primorialRatio (ArithmeticFunction.cardFactors m + 1) := by linarith

/-- **The odd-part cap**, with `m = ordCompl[2] (φ n)` the odd part of `φ n`: for `n ≠ 0`,
`ratio n < 2 * primorialRatio (Ω(m) + 1)`. -/
theorem ratio_lt_two_mul_primorialRatio_cardFactors_ordCompl {n : ℕ} (hn : n ≠ 0) :
    ratio n < 2 * primorialRatio (ArithmeticFunction.cardFactors (ordCompl[2] (φ n)) + 1) := by
  have hφ0 : φ n ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  exact ratio_lt_two_mul_primorialRatio_cardFactors (Nat.ordProj_mul_ordCompl_eq_self (φ n) 2).symm
    (Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hφ0))

/-- **The odd-part cap for `R`.** If `a = 2 ^ e m` with `m` odd, then
`R a < 2 * primorialRatio (Ω(m) + 1)`.  (If `a` is not a totient, `R a = 0`.) -/
theorem R_lt_two_mul_primorialRatio_cardFactors {a e m : ℕ} (ha : a = 2 ^ e * m) (hm : Odd m) :
    R a < 2 * primorialRatio (ArithmeticFunction.cardFactors m + 1) := by
  by_cases h : IsTotient a
  · obtain ⟨n, hn⟩ := h
    exact (R_le_ratio hn).trans_lt (ratio_lt_two_mul_primorialRatio_cardFactors (hn.trans ha) hm)
  · have hempty : {n : ℕ | φ n = a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun n hn => h ⟨n, hn⟩
    have hR : R a = 0 := by
      unfold R leastPre
      rw [hempty, Nat.sInf_empty, Nat.cast_zero, zero_div]
    rw [hR]
    linarith [primorialRatio_pos (ArithmeticFunction.cardFactors m + 1)]

/-- **The odd-part cap for `R`**, with `ordCompl[2] a` the odd part of `a ≠ 0`. -/
theorem R_lt_two_mul_primorialRatio_cardFactors_ordCompl {a : ℕ} (ha : a ≠ 0) :
    R a < 2 * primorialRatio (ArithmeticFunction.cardFactors (ordCompl[2] a) + 1) :=
  R_lt_two_mul_primorialRatio_cardFactors (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
    (Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two ha))

/-! ### The `2`-tower -/

/-- **The `2`-tower bound.** Let `1 ≤ j ≤ k`. If `2 ^ j b + 1` is prime, then
`R (2 ^ k b) ≤ 2 + 2 / (2 ^ j b)`. The witness is `n = 2 ^ (k - j + 1) (2 ^ j b + 1)`, with
`φ n = 2 ^ k b` and `ratio n = 2 + 2 / (2 ^ j b)`. In the application `b` is the odd part of
`a = 2 ^ k b`, but oddness of `b` is not needed. -/
theorem R_two_pow_mul_le_of_prime {k b j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hp : (2 ^ j * b + 1).Prime) :
    R (2 ^ k * b) ≤ 2 + 2 / ((2 : ℝ) ^ j * b) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [mul_zero, zero_add] at hp
      exact absurd hp Nat.not_prime_one
    · exact hb
  have hqodd : Odd (2 ^ j * b + 1) := by
    refine Even.add_one ?_
    exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right b
  have hcop : Nat.Coprime (2 ^ (d + 1)) (2 ^ j * b + 1) :=
    (Nat.coprime_two_left.2 hqodd).pow_left _
  have hφ : φ (2 ^ (d + 1) * (2 ^ j * b + 1)) = 2 ^ (j + d) * b := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega),
      Nat.totient_prime hp, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_add]
    ring
  refine (R_le_ratio hφ).trans (le_of_eq ?_)
  unfold ratio
  rw [hφ]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast
  rw [pow_add, pow_succ]
  field_simp
  ring

/-- **The `2`-tower criterion.** If `R (2 ^ k b) > 2 + 1 / b`, then `2 ^ j b + 1` is composite for
every `1 ≤ j ≤ k`. This is the contrapositive of `R_two_pow_mul_le_of_prime`, since
`2 / (2 ^ j b) ≤ 1 / b` for `j ≥ 1`. -/
theorem not_prime_of_two_add_inv_lt_R {k b : ℕ} (hR : 2 + 1 / (b : ℝ) < R (2 ^ k * b)) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) : ¬ (2 ^ j * b + 1).Prime := by
  intro hp
  have h := R_two_pow_mul_le_of_prime hj hjk hp
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [mul_zero, zero_add] at hp
      exact absurd hp Nat.not_prime_one
    · exact hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2j : (2 : ℝ) ≤ 2 ^ j := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h2 : 2 / ((2 : ℝ) ^ j * b) ≤ 1 / b := by
    rw [div_le_div_iff₀ (by positivity) hb0]
    nlinarith
  linarith

/-- `ratio (2 ^ (t + 1) w) = 2 ratio w` for odd `w`. -/
theorem ratio_two_pow_succ_mul {t w : ℕ} (hw : Odd w) :
    ratio (2 ^ (t + 1) * w) = 2 * ratio w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hw
  have hφw : (0 : ℝ) < φ w := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hw0)
  unfold ratio
  rw [totient_two_pow_mul (Nat.add_one_pos t) hw, Nat.add_sub_cancel]
  push_cast
  rw [pow_succ]
  field_simp

/-- **The `2`-tower formula.** For a totient `a ≠ 0`, `R a` is the least element of
`{ratio w : w odd, φ w = a} ∪ {2 ratio w : t ≥ 1, w odd, 2 ^ t φ w = a}`. Equivalently,
`R(a) = min(R_odd(a), 2 min_{1 ≤ t ≤ v₂(a)} R_odd(a / 2 ^ t))`, where `R_odd(c)` is the least
`ratio w` over odd `w` with `φ w = c`. An even preimage `2 ^ e w` with `e = 1` is beaten by `w`. -/
theorem isLeast_R_two_tower {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) :
    IsLeast ({x | ∃ w, Odd w ∧ φ w = a ∧ x = ratio w} ∪
      {x | ∃ t w, 1 ≤ t ∧ Odd w ∧ 2 ^ t * φ w = a ∧ x = 2 * ratio w}) (R a) := by
  constructor
  · have hn0 := leastPre_ne_zero ha ha0
    have hφ := totient_leastPre ha
    obtain ⟨e, w, hw, hn⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    rw [R_eq_ratio ha, Set.mem_union]
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · left
        refine ⟨leastPre a, ?_, hφ, rfl⟩
        rw [hn, pow_zero, one_mul]
        exact hw
      · exfalso
        have h1 : φ w = a := by rw [← hφ, hn, pow_one, Nat.totient_two_mul_of_odd hw]
        have h2 := leastPre_le h1
        have h3 := hw.pos
        omega
    · right
      obtain ⟨s, rfl⟩ : ∃ s, e = s + 1 := ⟨e - 1, by omega⟩
      refine ⟨s, w, by omega, hw, ?_, ?_⟩
      · rw [← hφ, hn, totient_two_pow_mul (Nat.add_one_pos s) hw, Nat.add_sub_cancel]
      · rw [hn, ratio_two_pow_succ_mul hw]
  · rintro x (⟨w, hw, hφ, rfl⟩ | ⟨t, w, ht, hw, hφ, rfl⟩)
    · exact R_le_ratio hφ
    · have h1 : φ (2 ^ (t + 1) * w) = a := by
        rw [totient_two_pow_mul (Nat.add_one_pos t) hw, Nat.add_sub_cancel, hφ]
      rw [← ratio_two_pow_succ_mul hw]
      exact R_le_ratio h1

/-- **The `2`-tower formula for `leastPre`.** For every `a`, `leastPre a` is the least element of
the union of the odd preimages of `a` and the numbers `2 ^ (t + 1) w` with `t ≥ 1`, `w` odd and
`2 ^ t φ w = a`. (Both sides are `0` when `a = 0` or `a` is not a totient.) -/
theorem leastPre_eq_sInf_two_tower (a : ℕ) :
    leastPre a = sInf ({w | Odd w ∧ φ w = a} ∪
      {n | ∃ t w, 1 ≤ t ∧ Odd w ∧ 2 ^ t * φ w = a ∧ n = 2 ^ (t + 1) * w}) := by
  set S := {w | Odd w ∧ φ w = a} ∪
    {n | ∃ t w, 1 ≤ t ∧ Odd w ∧ 2 ^ t * φ w = a ∧ n = 2 ^ (t + 1) * w} with hS
  -- every element of `S` is a preimage of `a`
  have hsub : ∀ n ∈ S, φ n = a := by
    rintro n (⟨_, hφ⟩ | ⟨t, w, -, hw, hφ, rfl⟩)
    · exact hφ
    · rw [totient_two_pow_mul (Nat.add_one_pos t) hw, Nat.add_sub_cancel, hφ]
  -- every nonzero preimage of `a` is at least some element of `S`
  have hdom : ∀ n, φ n = a → n ≠ 0 → ∃ s ∈ S, s ≤ n := by
    intro n hn hn0
    obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · refine ⟨2 ^ 0 * w, Or.inl ⟨by rw [pow_zero, one_mul]; exact hw, hn⟩, le_rfl⟩
      · refine ⟨w, Or.inl ⟨hw, ?_⟩, ?_⟩
        · rw [← hn, pow_one, Nat.totient_two_mul_of_odd hw]
        · rw [pow_one]
          omega
    · obtain ⟨s, rfl⟩ : ∃ s, e = s + 1 := ⟨e - 1, by omega⟩
      refine ⟨2 ^ (s + 1) * w, Or.inr ⟨s, w, by omega, hw, ?_, rfl⟩, le_rfl⟩
      rw [← hn, totient_two_pow_mul (Nat.add_one_pos s) hw, Nat.add_sub_cancel]
  rcases Set.eq_empty_or_nonempty S with hS0 | hS0
  · -- `S` is empty, so `a` has no nonzero preimage
    rw [hS0, Nat.sInf_empty]
    by_contra hne
    have hT : IsTotient a := by
      by_contra hT
      apply hne
      have hempty : {n : ℕ | φ n = a} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun n hn => hT ⟨n, hn⟩
      unfold leastPre
      rw [hempty, Nat.sInf_empty]
    obtain ⟨s, hs, -⟩ := hdom (leastPre a) (totient_leastPre hT) hne
    rw [hS0] at hs
    exact hs
  · apply le_antisymm
    · exact leastPre_le (hsub _ (Nat.sInf_mem hS0))
    · obtain ⟨s0, hs0⟩ := hS0
      have hT : IsTotient a := ⟨s0, hsub s0 hs0⟩
      have ha0 : a ≠ 0 := by
        rcases hs0 with ⟨hw, hφ⟩ | ⟨t, w, -, hw, hφ, -⟩
        · rw [← hφ]
          exact (Nat.totient_pos.2 hw.pos).ne'
        · rw [← hφ]
          exact Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.totient_pos.2 hw.pos).ne'
      obtain ⟨s, hs, hle⟩ := hdom (leastPre a) (totient_leastPre hT) (leastPre_ne_zero hT ha0)
      exact (Nat.sInf_le hs).trans hle

/-! ### Closed odd fibres and the move barrier -/

/-- **Closed odd fibre lemma.** Let `D` be a finite set of odd primes such that every odd prime
`q` with `q - 1 ∣ ∏_{p ∈ D} (p - 1)` lies in `D`. Then `∏ D` is the only odd preimage of
`φ (∏ D)`. Proof: an odd preimage `m` has its prime factors in `D`. Comparing
`v₂(φ m) = ∑_{q ∣ m} v₂(q - 1)` with the same sum over `D`, where every term is at least `1`,
gives `m.primeFactors = D`. Euler's product formula then gives `m = ∏ D`. -/
theorem eq_prod_of_totient_eq_of_closed {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D)
    {m : ℕ} (hm : Odd m) (hφ : φ m = φ (∏ p ∈ D, p)) : m = ∏ p ∈ D, p := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes hDp
  -- the prime factors of `m` lie in `D`
  have hsub : m.primeFactors ⊆ D := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    apply hclosed q hqp (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    rw [← hN, ← hφ, ← Nat.totient_prime hqp]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  -- every `p ∈ D` has `v₂(p - 1) ≥ 1`
  have hpos : ∀ p ∈ D, 0 < (p - 1).factorization 2 := by
    intro p hp
    obtain ⟨hpp, k, hk⟩ := hD p hp
    have hp1 : p - 1 ≠ 0 := by
      have := hpp.two_le
      omega
    have h2 : 2 ∣ p - 1 := ⟨k, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hp1).1 h2
  -- the `2`-adic count
  have hsum : ∑ q ∈ m.primeFactors, (q - 1).factorization 2 =
      ∑ p ∈ D, (p - 1).factorization 2 := by
    have h1 := factorization_two_totient_of_odd hm
    have h2 := factorization_two_totient_of_odd (odd_prod fun p hp => (hD p hp).2)
    rw [Nat.primeFactors_prod hDp] at h2
    rw [← h1, ← h2, hφ]
  have heq : m.primeFactors = D := by
    by_contra hne
    obtain ⟨p, hpD, hpm⟩ : ∃ p ∈ D, p ∉ m.primeFactors := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm hsub h)
    have := Finset.sum_lt_sum_of_subset (f := fun q => (q - 1).factorization 2) hsub hpD hpm
      (hpos p hpD) fun _ _ _ => Nat.zero_le _
    omega
  -- Euler's product formula: `φ m ∏ D = m ∏_{p ∈ D} (p - 1)`
  have h := Nat.totient_mul_prod_primeFactors m
  rw [heq, hφ, hN] at h
  have hne : 0 < ∏ p ∈ D, (p - 1) := Finset.prod_pos fun p hp => by
    have := (hDp p hp).two_le
    omega
  exact Nat.eq_of_mul_eq_mul_right hne (h.symm.trans (mul_comm _ _))

/-- **Closed odd fibre lemma for smooth shifted primes.** Let `D` be the set of odd primes `q`
such that every prime factor of `q - 1` is at most `y` (assumed finite). Then `∏ D` is the only
odd preimage of `φ (∏ D)`. The set `D` is closed: if `q - 1 ∣ ∏_{p ∈ D} (p - 1)`, every prime
factor of `q - 1` divides some `p - 1`, so it is at most `y`. -/
theorem eq_prod_of_totient_eq_of_smooth {y : ℕ} {D : Finset ℕ}
    (hD : ∀ q, q ∈ D ↔ q.Prime ∧ Odd q ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y)
    {m : ℕ} (hm : Odd m) (hφ : φ m = φ (∏ q ∈ D, q)) : m = ∏ q ∈ D, q := by
  refine eq_prod_of_totient_eq_of_closed (fun p hp => ⟨((hD p).1 hp).1, ((hD p).1 hp).2.1⟩)
    ?_ hm hφ
  intro q hq hqodd hdvd
  refine (hD q).2 ⟨hq, hqodd, fun r hr => ?_⟩
  obtain ⟨hrp, hrq, -⟩ := Nat.mem_primeFactors.1 hr
  obtain ⟨p, hpD, hrp'⟩ := (hrp.prime.dvd_finsetProd_iff _).1 (hrq.trans hdvd)
  have hp := (hD p).1 hpD
  have hp1 : p - 1 ≠ 0 := by
    have := hp.1.two_le
    omega
  exact hp.2.2 r (Nat.mem_primeFactors.2 ⟨hrp, hrp', hp1⟩)

/-- The same statement with the hypothesis that the set of odd primes `q` with `q - 1` `y`-smooth
is finite. -/
theorem eq_prod_toFinset_of_totient_eq_of_finite {y : ℕ}
    (hfin : {q : ℕ | q.Prime ∧ Odd q ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y}.Finite)
    {m : ℕ} (hm : Odd m) (hφ : φ m = φ (∏ q ∈ hfin.toFinset, q)) :
    m = ∏ q ∈ hfin.toFinset, q :=
  eq_prod_of_totient_eq_of_smooth (fun _ => hfin.mem_toFinset) hm hφ

/-- **Move barrier, general form.** Suppose every odd squarefree `n` with `ratio n > C` has another
odd preimage: an odd `m ≠ n` with `φ m = φ n`. Then for every `y` with
`∏_{3 ≤ p ≤ y + 1, p prime} p / (p - 1) > C`, there are infinitely many primes `q` such that every
prime factor of `q - 1` is at most `y`. Proof: if there were finitely many, the product `n` of the
odd ones would be odd and squarefree, with `ratio n > C`, since it contains every odd prime
`p ≤ y + 1`. By the closed odd fibre lemma, `n` is the only odd preimage of `φ n`. -/
theorem infinite_smooth_shifted_primes_of_squarefree_odd_preimage {C : ℝ}
    (hmove : ∀ n : ℕ, Odd n → Squarefree n → C < ratio n → ∃ m, Odd m ∧ m ≠ n ∧ φ m = φ n)
    {y : ℕ}
    (hy : C < ∏ p ∈ (Finset.Icc 3 (y + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) :
    {q : ℕ | q.Prime ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y}.Infinite := by
  intro hfin
  have hfin' : {q : ℕ | q.Prime ∧ Odd q ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y}.Finite :=
    hfin.subset fun q hq => ⟨hq.1, hq.2.2⟩
  have hD : ∀ q, q ∈ hfin'.toFinset ↔ q.Prime ∧ Odd q ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y :=
    fun _ => hfin'.mem_toFinset
  have hDp : ∀ p ∈ hfin'.toFinset, p.Prime := fun p hp => ((hD p).1 hp).1
  have hodd : Odd (∏ p ∈ hfin'.toFinset, p) := odd_prod fun p hp => ((hD p).1 hp).2.1
  have hsq : Squarefree (∏ p ∈ hfin'.toFinset, p) := by
    have := Nat.squarefree_prod_primeFactors (∏ p ∈ hfin'.toFinset, p)
    rwa [Nat.primeFactors_prod hDp] at this
  have hn0 : ∏ p ∈ hfin'.toFinset, p ≠ 0 := by
    rintro h
    rw [h] at hodd
    exact Nat.not_odd_zero hodd
  -- every odd prime `p ≤ y + 1` lies in the set
  have hsub : (Finset.Icc 3 (y + 1)).filter Nat.Prime ⊆ hfin'.toFinset := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp3, hpy⟩ := Finset.mem_Icc.1 hpI
    refine (hD p).2 ⟨hpp, hpp.odd_of_ne_two (by omega), fun r hr => ?_⟩
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)
    omega
  have hle : ∏ p ∈ (Finset.Icc 3 (y + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ratio (∏ p ∈ hfin'.toFinset, p) := by
    rw [ratio_eq_prod hn0, Nat.primeFactors_prod hDp]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => zero_le_one.trans (one_le_factor (Finset.mem_filter.1 hp).2.two_le))
      fun p hp _ => one_le_factor (hDp p hp).two_le
  obtain ⟨m, hm, hmn, hφ⟩ := hmove _ hodd hsq (hy.trans_le hle)
  exact hmn (eq_prod_of_totient_eq_of_smooth hD hm hφ)

/-- **Move barrier.** Suppose every odd squarefree `n` with `ratio n > C` has an odd `m < n` with
`φ m = φ n`. Then for every `y` with `∏_{3 ≤ p ≤ y + 1, p prime} p / (p - 1) > C`, there are
infinitely many primes `q` such that every prime factor of `q - 1` is at most `y`. -/
theorem infinite_smooth_shifted_primes_of_squarefree_moves {C : ℝ}
    (hmove : ∀ n : ℕ, Odd n → Squarefree n → C < ratio n → ∃ m, Odd m ∧ m < n ∧ φ m = φ n)
    {y : ℕ}
    (hy : C < ∏ p ∈ (Finset.Icc 3 (y + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) :
    {q : ℕ | q.Prime ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y}.Infinite := by
  refine infinite_smooth_shifted_primes_of_squarefree_odd_preimage (fun n hn hsq hC => ?_) hy
  obtain ⟨m, hm, hmn, hφ⟩ := hmove n hn hsq hC
  exact ⟨m, hm, hmn.ne, hφ⟩

/-- **Move barrier, all odd `n`.** The same conclusion under the stronger hypothesis that every odd
`n` with `ratio n > C` has an odd `m < n` with `φ m = φ n`. -/
theorem infinite_smooth_shifted_primes_of_odd_moves {C : ℝ}
    (hmove : ∀ n : ℕ, Odd n → C < ratio n → ∃ m, Odd m ∧ m < n ∧ φ m = φ n)
    {y : ℕ}
    (hy : C < ∏ p ∈ (Finset.Icc 3 (y + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) :
    {q : ℕ | q.Prime ∧ ∀ r ∈ (q - 1).primeFactors, r ≤ y}.Infinite :=
  infinite_smooth_shifted_primes_of_squarefree_moves (fun n hn _ hC => hmove n hn hC) hy

/-! ### Closed anchored sets and the fibre of a divisor-closed set -/

/-- **Even preimages of a divisor-closed set.** Let `D` be a finite set such that every odd prime
`q` with `q - 1 ∣ N_D = ∏_{p ∈ D} (p - 1)` lies in `D`. Let `2 ^ e w`, with `e ≥ 1` and `w` odd,
be a preimage of `N_D`, and let `T` be the set of prime factors of `w`. Then `T ⊆ D`,
`2 ^ e w = 2 N_{D \ T} ∏ T`, and `T` is a cover: for every `d ∈ D \ T`, every odd prime factor of
`d - 1` lies in `T`. Proof: cancel `∏_{q ∈ T} (q - 1)` in `2 ^ (e - 1) φ w ∏ T = N_D ∏ T`, using
Euler's product `φ w ∏ T = w ∏_{q ∈ T} (q - 1)`. This gives `2 ^ (e - 1) w = N_{D \ T} ∏ T`. -/
theorem even_preimage_of_closed {D : Finset ℕ}
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D)
    {e w : ℕ} (he : 0 < e) (hw : Odd w) (hφ : φ (2 ^ e * w) = ∏ p ∈ D, (p - 1)) :
    w.primeFactors ⊆ D ∧
      2 ^ e * w = 2 * (∏ d ∈ D \ w.primeFactors, (d - 1)) * ∏ q ∈ w.primeFactors, q ∧
      ∀ d ∈ D \ w.primeFactors, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ w.primeFactors := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hw
  -- the prime factors of `w` lie in `D`
  have hT : w.primeFactors ⊆ D := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqw := Nat.dvd_of_mem_primeFactors hq
    apply hclosed q hqp (hw.of_dvd_nat hqw)
    rw [← hφ]
    exact sub_one_dvd_totient hqp (Dvd.dvd.mul_left hqw _)
  -- the identity `2 ^ (e - 1) w = N_{D \ T} ∏ T`
  have hφw : 2 ^ (e - 1) * φ w = ∏ p ∈ D, (p - 1) := by
    rw [← totient_two_pow_mul he hw, hφ]
  have hE := Nat.totient_mul_prod_primeFactors w
  have hsplit : (∏ d ∈ D \ w.primeFactors, (d - 1)) * ∏ q ∈ w.primeFactors, (q - 1) =
      ∏ p ∈ D, (p - 1) := Finset.prod_sdiff hT
  have hpos : 0 < ∏ q ∈ w.primeFactors, (q - 1) :=
    prod_sub_one_pos fun q hq => Nat.prime_of_mem_primeFactors hq
  have hkey : 2 ^ (e - 1) * w =
      (∏ d ∈ D \ w.primeFactors, (d - 1)) * ∏ q ∈ w.primeFactors, q := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : 2 ^ (e - 1) * w * ∏ q ∈ w.primeFactors, (q - 1) =
        2 ^ (e - 1) * φ w * ∏ q ∈ w.primeFactors, q := by
      rw [mul_assoc, ← hE, ← mul_assoc]
    rw [h1, hφw, ← hsplit]
    ring
  refine ⟨hT, ?_, ?_⟩
  · have h2 : 2 ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, mul_assoc, hkey, mul_assoc]
  · intro d hd r hr hr2 hrd
    have h1 : r ∣ 2 ^ (e - 1) * w := by
      rw [hkey]
      exact Dvd.dvd.mul_right (hrd.trans (Finset.dvd_prod_of_mem (fun p => p - 1) hd)) _
    have hcop : Nat.Coprime r (2 ^ (e - 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hr Nat.prime_two).2 hr2)
    exact Nat.mem_primeFactors.2 ⟨hr, hcop.dvd_of_dvd_mul_left h1, hw0⟩

/-- **Preimages of a closed anchored set.** Let `D` be a finite set of odd primes and
`N = ∏_{d ∈ D} (d - 1)`. Suppose `D` is divisor-closed (every odd prime `q` with `q - 1 ∣ N` lies
in `D`) and anchored (no element of `D` divides `N`). Then every preimage `m` of `N` has
`∏ D ≤ m`. An odd `m` equals `∏ D` by the closed odd fibre lemma. An even `m` is
`2 N_{D \ T} ∏ T` for a cover `T`; by anchoring, `d - 1` has no odd prime factor for
`d ∈ D \ T`, so `d` is a Fermat prime and `∏_{d ∈ D \ T} d < 2 N_{D \ T}`. -/
theorem prod_le_of_totient_eq_of_closed_anchored {D : Finset ℕ}
    (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D)
    (hanch : ∀ d ∈ D, ¬ d ∣ ∏ p ∈ D, (p - 1)) {m : ℕ} (hm : φ m = ∏ p ∈ D, (p - 1)) :
    ∏ p ∈ D, p ≤ m := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes hDp
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hm
    exact (prod_sub_one_pos hDp).ne hm
  obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, one_mul] at hm ⊢
    exact (eq_prod_of_totient_eq_of_closed hD hclosed hw (hm.trans hN.symm)).ge
  · obtain ⟨hT, heq, hcov⟩ := even_preimage_of_closed hclosed he hw hm
    -- every `d ∈ D \ T` has `d - 1` a power of `2`
    have hF : ∀ d ∈ D \ w.primeFactors, d.Prime ∧ d ≠ 2 ∧ ∃ j, d - 1 = 2 ^ j := by
      intro d hd
      have hdD := (Finset.mem_sdiff.1 hd).1
      obtain ⟨hdp, hdo⟩ := hD d hdD
      have hd1 : d - 1 ≠ 0 := by
        have := hdp.two_le
        omega
      refine ⟨hdp, ?_, _, Nat.eq_prime_pow_of_unique_prime_dvd hd1 fun {r} hr hrd => ?_⟩
      · rintro rfl
        exact Nat.not_even_iff_odd.2 hdo even_two
      · by_contra hr2
        exact hanch r (hT (hcov d hd r hr hr2 hrd)) (hrd.trans (Finset.dvd_prod_of_mem _ hdD))
    have hsplit : (∏ p ∈ D \ w.primeFactors, p) * ∏ p ∈ w.primeFactors, p = ∏ p ∈ D, p :=
      Finset.prod_sdiff hT
    rw [heq, ← hsplit]
    exact Nat.mul_le_mul_right _ (prod_lt_two_mul_prod_sub_one hF).le

/-- **Closed anchored sets.** Let `D` be a finite set of odd primes and `N = ∏_{d ∈ D} (d - 1)`.
Suppose `D` is divisor-closed (every odd prime `q` with `q - 1 ∣ N` lies in `D`) and anchored (no
element of `D` divides `N`). Then `leastPre N = ∏ D` and
`R N = ratio (∏ D) = ∏_{d ∈ D} d / (d - 1)`. -/
theorem closed_anchored {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D)
    (hanch : ∀ d ∈ D, ¬ d ∣ ∏ p ∈ D, (p - 1)) :
    leastPre (∏ p ∈ D, (p - 1)) = ∏ p ∈ D, p ∧
      R (∏ p ∈ D, (p - 1)) = ratio (∏ p ∈ D, p) ∧
      ratio (∏ p ∈ D, p) = ∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes hDp
  have hleast : leastPre (∏ p ∈ D, (p - 1)) = ∏ p ∈ D, p :=
    leastPre_eq hN fun m hm => prod_le_of_totient_eq_of_closed_anchored hD hclosed hanch hm
  have h0 : ∏ p ∈ D, p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hDp p hp).ne_zero
  refine ⟨hleast, ?_, ?_⟩
  · unfold R ratio
    rw [hleast, hN]
  · rw [ratio_eq_prod h0, Nat.primeFactors_prod hDp]

/-- For a cover `T ⊆ D` of a finite set `D` of primes, the prime factors of `2 N_{D \ T} ∏ T` are
`2` and the elements of `T`. -/
theorem primeFactors_cover {D T : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (hT : T ⊆ D)
    (hcov : ∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) :
    (2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q).primeFactors = insert 2 T := by
  have hTp : ∀ q ∈ T, q.Prime := fun q hq => hD q (hT hq)
  have hA : ∏ d ∈ D \ T, (d - 1) ≠ 0 :=
    (prod_sub_one_pos fun d hd => hD d (Finset.mem_sdiff.1 hd).1).ne'
  have hB : ∏ q ∈ T, q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq => (hTp q hq).ne_zero
  rw [Nat.primeFactors_mul (mul_ne_zero two_ne_zero hA) hB,
    Nat.primeFactors_mul two_ne_zero hA, Nat.prime_two.primeFactors, Nat.primeFactors_prod hTp]
  ext r
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨hr, hrA, -⟩ := Nat.mem_primeFactors.1 h
      obtain ⟨d, hd, hrd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hrA
      by_cases hr2 : r = 2
      · exact Or.inl hr2
      · exact Or.inr (hcov d hd r hr hr2 hrd)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- **Covers give preimages.** For a cover `T ⊆ D` of a finite set `D` of odd primes,
`φ (2 N_{D \ T} ∏ T) = N_D`. -/
theorem totient_cover {D T : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p) (hT : T ⊆ D)
    (hcov : ∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) :
    φ (2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q) = ∏ p ∈ D, (p - 1) := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hTp : ∀ q ∈ T, q.Prime := fun q hq => hDp q (hT hq)
  have h2T : 2 ∉ T := fun h => Nat.not_even_iff_odd.2 (hD 2 (hT h)).2 even_two
  have hE := Nat.totient_mul_prod_primeFactors (2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q)
  rw [primeFactors_cover hDp hT hcov, Finset.prod_insert h2T, Finset.prod_insert h2T,
    show (2 : ℕ) - 1 = 1 from rfl, one_mul] at hE
  have hsplit : (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, (q - 1) = ∏ p ∈ D, (p - 1) :=
    Finset.prod_sdiff hT
  have hB : 0 < 2 * ∏ q ∈ T, q :=
    Nat.mul_pos two_pos (Finset.prod_pos fun q hq => (hTp q hq).pos)
  apply Nat.eq_of_mul_eq_mul_right hB
  rw [hE, ← hsplit]
  ring

/-- For a cover `T ⊆ D` of a finite set `D` of odd primes,
`ratio (2 N_{D \ T} ∏ T) = 2 ∏_{q ∈ T} q / (q - 1)`. -/
theorem ratio_cover {D T : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p) (hT : T ⊆ D)
    (hcov : ∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) :
    ratio (2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q) =
      2 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hTp : ∀ q ∈ T, q.Prime := fun q hq => hDp q (hT hq)
  have h2T : 2 ∉ T := fun h => Nat.not_even_iff_odd.2 (hD 2 (hT h)).2 even_two
  have hM : 2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero
      (prod_sub_one_pos fun d hd => hDp d (Finset.mem_sdiff.1 hd).1).ne')
      (Finset.prod_ne_zero_iff.2 fun q hq => (hTp q hq).ne_zero)
  rw [ratio_eq_prod hM, primeFactors_cover hDp hT hcov, Finset.prod_insert h2T]
  norm_num

/-- **The fibre of a divisor-closed set.** Let `D` be a finite set of odd primes such that every
odd prime `q` with `q - 1 ∣ N_D = ∏_{p ∈ D} (p - 1)` lies in `D`. Then `φ m = N_D` if and only if
`m = ∏ D`, or `m = 2 N_{D \ T} ∏ T` for a cover `T ⊆ D` (for every `d ∈ D \ T`, every odd prime
factor of `d - 1` lies in `T`). -/
theorem totient_eq_iff_of_closed {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D) (m : ℕ) :
    φ m = ∏ p ∈ D, (p - 1) ↔ m = ∏ p ∈ D, p ∨
      ∃ T ⊆ D, (∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) ∧
        m = 2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes hDp
  constructor
  · intro hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [Nat.totient_zero] at hm
      exact (prod_sub_one_pos hDp).ne hm
    obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
    rcases Nat.eq_zero_or_pos e with rfl | he
    · left
      rw [pow_zero, one_mul] at hm ⊢
      exact eq_prod_of_totient_eq_of_closed hD hclosed hw (hm.trans hN.symm)
    · obtain ⟨hT, heq, hcov⟩ := even_preimage_of_closed hclosed he hw hm
      exact Or.inr ⟨w.primeFactors, hT, hcov, heq⟩
  · rintro (rfl | ⟨T, hT, hcov, rfl⟩)
    · exact hN
    · exact totient_cover hD hT hcov

/-- **The least preimage of `N_D` for a divisor-closed `D`.** Let `D` be a finite set of odd
primes such that every odd prime `q` with `q - 1 ∣ N_D` lies in `D`. Then `leastPre N_D` is the
least element of `{∏ D} ∪ {2 N_{D \ T} ∏ T : T ⊆ D a cover}`. -/
theorem isLeast_leastPre_of_closed {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D) :
    IsLeast (insert (∏ p ∈ D, p) {m | ∃ T ⊆ D,
      (∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) ∧
        m = 2 * (∏ d ∈ D \ T, (d - 1)) * ∏ q ∈ T, q}) (leastPre (∏ p ∈ D, (p - 1))) := by
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes fun p hp => (hD p hp).1
  have hT : IsTotient (∏ p ∈ D, (p - 1)) := ⟨_, hN⟩
  constructor
  · rcases (totient_eq_iff_of_closed hD hclosed _).1 (totient_leastPre hT) with h | h
    · rw [h]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ h
  · rintro m (rfl | ⟨T, hTD, hcov, rfl⟩)
    · exact leastPre_le hN
    · exact leastPre_le (totient_cover hD hTD hcov)

/-- **`R` of a divisor-closed set.** Let `D` be a finite set of odd primes such that every odd
prime `q` with `q - 1 ∣ N_D` lies in `D`. Then `R N_D` is the least element of
`{ρ(D)} ∪ {2 ρ(T) : T ⊆ D a cover}`, where `ρ(T) = ∏_{q ∈ T} q / (q - 1)`. So
`R N_D = min(ρ(D), 2 cov(D))`, where `cov(D)` is the least `ρ(T)` over the covers `T` of `D`. -/
theorem isLeast_R_of_closed {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ Odd p)
    (hclosed : ∀ q, q.Prime → Odd q → q - 1 ∣ ∏ p ∈ D, (p - 1) → q ∈ D) :
    IsLeast (insert (∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1))) {x | ∃ T ⊆ D,
      (∀ d ∈ D \ T, ∀ r, r.Prime → r ≠ 2 → r ∣ d - 1 → r ∈ T) ∧
        x = 2 * ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1))}) (R (∏ p ∈ D, (p - 1))) := by
  have hDp : ∀ p ∈ D, p.Prime := fun p hp => (hD p hp).1
  have hN : φ (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := totient_prod_primes hDp
  have hT : IsTotient (∏ p ∈ D, (p - 1)) := ⟨_, hN⟩
  have hρ : ratio (∏ p ∈ D, p) = ∏ p ∈ D, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [ratio_eq_prod (Finset.prod_ne_zero_iff.2 fun p hp => (hDp p hp).ne_zero),
      Nat.primeFactors_prod hDp]
  constructor
  · rw [R_eq_ratio hT]
    rcases (totient_eq_iff_of_closed hD hclosed _).1 (totient_leastPre hT) with
      h | ⟨T, hTD, hcov, h⟩
    · rw [h, hρ]
      exact Set.mem_insert _ _
    · rw [h, ratio_cover hD hTD hcov]
      exact Set.mem_insert_of_mem _ ⟨T, hTD, hcov, rfl⟩
  · rintro x (rfl | ⟨T, hTD, hcov, rfl⟩)
    · rw [← hρ]
      exact R_le_ratio hN
    · rw [← ratio_cover hD hTD hcov]
      exact R_le_ratio (totient_cover hD hTD hcov)

/-! ### The set `D_83`: LP sets need not be strongly merge-free -/

/-- The set `D_83 = {3, 5, 17, 167, 257, 2657, 65537}`. -/
def d83 : Finset ℕ := {3, 5, 17, 167, 257, 2657, 65537}

/-- Every element of `D_83` is an odd prime. -/
theorem d83_prime : ∀ d ∈ d83, d.Prime ∧ Odd d := by
  intro d hd
  simp only [d83, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

/-- `N_{D_83} = ∏_{d ∈ D_83} (d - 1) = 2 ^ 37 · 83 ^ 2`. -/
theorem d83_prod_sub_one : ∏ d ∈ d83, (d - 1) = 2 ^ 37 * 83 ^ 2 := by
  decide +kernel

/-- `N_{D_83} = 2 ^ 37 · 83 ^ 2` has `114` divisors. -/
theorem card_divisors_d83 : (2 ^ 37 * 83 ^ 2).divisors.card = 114 := by
  rw [Nat.Coprime.card_divisors_mul (by norm_num), Nat.divisors_prime_pow Nat.prime_two,
    Nat.divisors_prime_pow (by norm_num)]
  simp

/-- `∏ D_83 = 3 · 5 · 17 · 167 · 257 · 2657 · 65537`. -/
theorem d83_prod : ∏ d ∈ d83, d = 3 * 5 * 17 * 167 * 257 * 2657 * 65537 := by
  decide +kernel

/-- **`D_83` is divisor-closed.** Every odd prime `q` with `q - 1 ∣ 2 ^ 37 · 83 ^ 2` lies in
`D_83`. Write `q - 1 = 2 ^ i 83 ^ j` with `i ≤ 37` and `j ≤ 2`. Among the `114` numbers
`2 ^ i 83 ^ j + 1`, the odd primes are exactly the elements of `D_83`. Each other one is even, or
`norm_num` finds a factor (the largest least factor needed is `66361`, for `2 ^ 37 · 83 + 1`). -/
theorem d83_closed : ∀ q, q.Prime → Odd q → q - 1 ∣ 2 ^ 37 * 83 ^ 2 → q ∈ d83 := by
  intro q hq hodd hdvd
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.1 hdvd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 83)).1 hb
  have hq1 : q = 2 ^ i * 83 ^ j + 1 := by
    have := hq.two_le
    omega
  subst hq1
  interval_cases i <;> interval_cases j <;>
    first
    | decide
    | exact absurd hodd (by decide)
    | exact absurd hq (by norm_num)

/-- **`D_83` is anchored.** No element of `D_83` divides `2 ^ 37 · 83 ^ 2`. -/
theorem d83_anchored : ∀ d ∈ d83, ¬ d ∣ 2 ^ 37 * 83 ^ 2 := by
  decide +kernel

/-- `closed_anchored` for `D_83`. -/
theorem closed_anchored_d83 :
    leastPre (∏ p ∈ d83, (p - 1)) = ∏ p ∈ d83, p ∧
      R (∏ p ∈ d83, (p - 1)) = ratio (∏ p ∈ d83, p) ∧
      ratio (∏ p ∈ d83, p) = ∏ p ∈ d83, ((p : ℝ) / ((p : ℝ) - 1)) :=
  closed_anchored d83_prime (by rw [d83_prod_sub_one]; exact d83_closed)
    (by rw [d83_prod_sub_one]; exact d83_anchored)

/-- **The least preimage of `2 ^ 37 · 83 ^ 2`** is
`∏ D_83 = 3 · 5 · 17 · 167 · 257 · 2657 · 65537`. -/
theorem leastPre_d83 :
    leastPre (2 ^ 37 * 83 ^ 2) = 3 * 5 * 17 * 167 * 257 * 2657 * 65537 := by
  have h := closed_anchored_d83.1
  rwa [d83_prod_sub_one, d83_prod] at h

/-- `R (2 ^ 37 · 83 ^ 2) = ∏ D_83 / (2 ^ 37 · 83 ^ 2) = 1905758593170105 / 946816950468608`. -/
theorem R_d83 : R (2 ^ 37 * 83 ^ 2) = 1905758593170105 / 946816950468608 := by
  unfold R
  rw [leastPre_d83]
  norm_num

/-- `2.0128 < R (2 ^ 37 · 83 ^ 2) < 2.0129`. -/
theorem R_d83_bounds : 2.0128 < R (2 ^ 37 * 83 ^ 2) ∧ R (2 ^ 37 * 83 ^ 2) < 2.0129 := by
  rw [R_d83]
  constructor <;> norm_num

/-- **LP sets need not be strongly merge-free.** There is a finite set `D` of odd primes such that
`∏ D` is the least preimage of `φ (∏ D)` (an LP set), `ratio (∏ D) > 2`, and some `G ⊆ D` with
`|G| ≥ 2` has a prime merge number `∏_{d ∈ G} (d - 1) + 1`, which even lies in `D`. Witness:
`D_83`, `G = {17, 167}`, `16 · 166 + 1 = 2657`. -/
theorem exists_LP_not_SMF : ∃ D : Finset ℕ, (∀ d ∈ D, d.Prime ∧ Odd d) ∧
    leastPre (φ (∏ d ∈ D, d)) = ∏ d ∈ D, d ∧ 2 < ratio (∏ d ∈ D, d) ∧
    ∃ G ⊆ D, 2 ≤ G.card ∧ ((∏ d ∈ G, (d - 1)) + 1).Prime ∧ (∏ d ∈ G, (d - 1)) + 1 ∈ D := by
  obtain ⟨hleast, hR, -⟩ := closed_anchored_d83
  refine ⟨d83, d83_prime, ?_, ?_, {17, 167}, ?_, ?_, ?_, ?_⟩
  · rw [totient_prod_primes fun d hd => (d83_prime d hd).1]
    exact hleast
  · rw [← hR, d83_prod_sub_one, R_d83]
    norm_num
  · decide +kernel
  · decide +kernel
  · have h : (∏ d ∈ ({17, 167} : Finset ℕ), (d - 1)) + 1 = 2657 := by decide +kernel
    rw [h]
    norm_num
  · decide +kernel

/-! ### Rigid prime powers -/

/-- **Rigid prime powers.** Let `p ≡ 11 (mod 12)` be prime and `K ≥ 2` even. Then every preimage
of `φ (p ^ K)` is `p ^ K` or `2 p ^ K`. -/
theorem eq_of_totient_eq_totient_prime_pow {p K m : ℕ} (hp : p.Prime) (hp12 : p % 12 = 11)
    (hK : Even K) (hK2 : 2 ≤ K) (hm : φ m = φ (p ^ K)) : m = p ^ K ∨ m = 2 * p ^ K := by
  rw [Nat.totient_prime_pow hp (by omega)] at hm
  have hp11 : 11 ≤ p := by omega
  have hpodd : Odd p := Nat.odd_iff.2 (by omega)
  -- `4 ∤ φ (p ^ K)`
  have h4a : ¬ 4 ∣ p ^ (K - 1) * (p - 1) := by
    intro h4
    have hcop : Nat.Coprime 4 (p ^ (K - 1)) := by
      have : Nat.Coprime 2 (p ^ (K - 1)) := Nat.coprime_two_left.2 hpodd.pow
      simpa using Nat.Coprime.pow_left 2 this
    have := hcop.dvd_of_dvd_mul_left h4
    omega
  have ha0 : p ^ (K - 1) * (p - 1) ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hm
    exact ha0 hm.symm
  have two_dvd : ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ∣ q - 1 := by
    intro q hq hq2
    have := Nat.odd_iff.1 (hq.odd_of_ne_two hq2)
    omega
  -- two distinct odd primes cannot both divide `m`
  have uniq : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ≠ 2 → q₂ ≠ 2 → q₁ ∣ m → q₂ ∣ m →
      q₁ = q₂ := by
    intro q₁ q₂ h1 h2 h12 h22 d1 d2
    by_contra hne
    apply h4a
    have hcop := (Nat.coprime_primes h1 h2).2 hne
    have hdvd : φ (q₁ * q₂) ∣ p ^ (K - 1) * (p - 1) :=
      hm ▸ Nat.totient_dvd_of_dvd (hcop.mul_dvd_of_dvd_of_dvd d1 d2)
    rw [Nat.totient_mul hcop, Nat.totient_prime h1, Nat.totient_prime h2] at hdvd
    have := (Nat.mul_dvd_mul (two_dvd q₁ h1 h12) (two_dvd q₂ h2 h22)).trans hdvd
    omega
  -- `4` and an odd prime cannot both divide `m`
  have no4 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ m → ¬ 4 ∣ m := by
    intro q hq hq2 hqm h4
    apply h4a
    have hcop : Nat.Coprime 4 q := by
      have : Nat.Coprime 2 q := Nat.coprime_two_left.2 (hq.odd_of_ne_two hq2)
      simpa using Nat.Coprime.pow_left 2 this
    have hdvd : φ (4 * q) ∣ p ^ (K - 1) * (p - 1) :=
      hm ▸ Nat.totient_dvd_of_dvd (hcop.mul_dvd_of_dvd_of_dvd h4 hqm)
    rw [Nat.totient_mul hcop, Nat.totient_prime hq, show φ 4 = 2 by decide] at hdvd
    have := (Nat.mul_dvd_mul_left 2 (two_dvd q hq hq2)).trans hdvd
    omega
  obtain ⟨e, m', hm'odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm'odd
  have hcop2 : Nat.Coprime (2 ^ e) m' := (Nat.coprime_two_left.2 hm'odd).pow_left e
  -- `m'` has an odd prime factor `q`
  have hm'1 : m' ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    have hpa : p ∣ φ (2 ^ e) := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [pow_zero, Nat.totient_one] at hpa
      exact hp.one_lt.ne' (Nat.dvd_one.1 hpa)
    · rw [Nat.totient_prime_pow Nat.prime_two he, show (2 : ℕ) - 1 = 1 from rfl, mul_one] at hpa
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpa)
      omega
  obtain ⟨q, hq, hqm'⟩ := Nat.exists_prime_and_dvd hm'1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hm'odd) (even_iff_two_dvd.2 hqm')
  have hqm : q ∣ 2 ^ e * m' := dvd_mul_of_dvd_right hqm' _
  -- `m' = q ^ f`
  have hm'q : m' = q ^ m'.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hm'0
    intro d hd hdm'
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm'odd) (even_iff_two_dvd.2 hdm')
    exact uniq d q hd hq hd2 hq2 (dvd_mul_of_dvd_right hdm' _) hqm
  set f := m'.primeFactorsList.length with hf
  have hf1 : 1 ≤ f := by
    by_contra h0
    push Not at h0
    rw [show f = 0 by omega, pow_zero] at hm'q
    exact hm'1 hm'q
  -- `e ≤ 1`
  have he1 : e ≤ 1 := by
    by_contra he
    push Not at he
    apply no4 q hq hq2 hqm
    have h4 : 2 ^ 2 ∣ 2 ^ e := pow_dvd_pow 2 he
    exact dvd_mul_of_dvd_left h4 _
  have hφ : φ (2 ^ e * m') = q ^ (f - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop2, hm'q, Nat.totient_prime_pow hq (by omega)]
    interval_cases e <;> simp
  rw [hφ] at hm
  by_cases hqp : q = p
  · -- `q = p` forces `f = K`
    subst hqp
    have hpow : q ^ (f - 1) = q ^ (K - 1) :=
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hm
    have hfK : f = K := by
      have := Nat.pow_right_injective hq.two_le hpow
      omega
    rw [hm'q, hfK]
    interval_cases e <;> simp
  · -- `q ≠ p` is impossible
    exfalso
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (Ne.symm hqp)
    -- `p ∣ q - 1`
    have hpq : p ∣ q - 1 := by
      have h1 : p ^ (K - 1) ∣ q ^ (f - 1) * (q - 1) := hm ▸ dvd_mul_right _ _
      have h2 := (Nat.Coprime.pow (K - 1) (f - 1) hcop).dvd_of_dvd_mul_left h1
      exact (dvd_pow_self p (by omega)).trans h2
    have hpq' : p ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hpq
    -- `f = 1`
    have hf : f = 1 := by
      by_contra hf
      have h1 : q ^ (f - 1) ∣ p ^ (K - 1) * (p - 1) := hm ▸ dvd_mul_right _ _
      have h2 := (Nat.Coprime.pow (f - 1) (K - 1) hcop.symm).dvd_of_dvd_mul_left h1
      have h3 : q ∣ p - 1 := (dvd_pow_self q (by omega)).trans h2
      have := Nat.le_of_dvd (by omega) h3
      omega
    rw [hf, Nat.sub_self, pow_zero, one_mul] at hm
    -- then `3 ∣ q`
    have h3q : 3 ∣ q := by
      have hq' : q = p ^ (K - 1) * (p - 1) + 1 := by have := hq.two_le; omega
      rw [← ZMod.natCast_eq_zero_iff, hq']
      have hp3 : (p : ZMod 3) = -1 := by
        rw [← ZMod.natCast_mod, show p % 3 = 2 by omega]
        decide
      have hodd : Odd (K - 1) := by
        obtain ⟨t, ht⟩ := hK
        exact ⟨t - 1, by omega⟩
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, cast_sub_one hp.one_lt.le, Nat.cast_one, hp3,
        hodd.neg_one_pow]
      decide
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3q
    have : p ^ (K - 1) * (p - 1) ≥ p - 1 :=
      Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    omega

/-- **Rigid prime powers.** For a prime `p ≡ 11 (mod 12)` and even `K ≥ 2`, the preimages of
`φ (p ^ K)` are exactly `p ^ K` and `2 p ^ K`. -/
theorem totient_eq_totient_prime_pow_iff {p K m : ℕ} (hp : p.Prime) (hp12 : p % 12 = 11)
    (hK : Even K) (hK2 : 2 ≤ K) : φ m = φ (p ^ K) ↔ m = p ^ K ∨ m = 2 * p ^ K := by
  constructor
  · exact eq_of_totient_eq_totient_prime_pow hp hp12 hK hK2
  · rintro (rfl | rfl)
    · rfl
    · have hpodd : Odd p := Nat.odd_iff.2 (by omega)
      rw [Nat.totient_mul ((Nat.coprime_two_left.2 hpodd).pow_right K), Nat.totient_two,
        one_mul]

/-- For a prime `p ≡ 11 (mod 12)` and even `K ≥ 2`, the least preimage of `φ (p ^ K)` is
`p ^ K`. -/
theorem leastPre_totient_prime_pow {p K : ℕ} (hp : p.Prime) (hp12 : p % 12 = 11)
    (hK : Even K) (hK2 : 2 ≤ K) : leastPre (φ (p ^ K)) = p ^ K := by
  have hmem : sInf {n : ℕ | φ n = φ (p ^ K)} ∈ {n : ℕ | φ n = φ (p ^ K)} :=
    Nat.sInf_mem ⟨p ^ K, rfl⟩
  have hle : sInf {n : ℕ | φ n = φ (p ^ K)} ≤ p ^ K := Nat.sInf_le rfl
  unfold leastPre
  rcases (totient_eq_totient_prime_pow_iff hp hp12 hK hK2).1 hmem with h | h
  · exact h
  · rw [h] at hle ⊢
    have : 0 < p ^ K := pow_pos hp.pos K
    omega

/-- For a prime `p ≡ 11 (mod 12)` and even `K ≥ 2`, `R (φ (p ^ K)) = p / (p - 1)`. -/
theorem R_totient_prime_pow {p K : ℕ} (hp : p.Prime) (hp12 : p % 12 = 11)
    (hK : Even K) (hK2 : 2 ≤ K) : R (φ (p ^ K)) = (p : ℝ) / ((p : ℝ) - 1) := by
  unfold R
  rw [leastPre_totient_prime_pow hp hp12 hK hK2, Nat.totient_prime_pow hp (by omega)]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpow : (p : ℝ) ^ K = (p : ℝ) ^ (K - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  push_cast [Nat.cast_sub hp.one_lt.le]
  rw [hpow]
  have h1 : (p : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by linarith)
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- **"Remove all large prime powers" is false.** For every `z` there is an odd `n` such that
every preimage `m` of `φ n` is divisible by `q ^ 2` for some prime `q > z`. Take `n = p ^ 2` with
`p > z` a prime `≡ 11 (mod 12)`, which exists by Dirichlet's theorem. -/
theorem exists_odd_forall_preimage_sq_dvd (z : ℕ) :
    ∃ n, Odd n ∧ ∀ m, φ m = φ n → ∃ q, q.Prime ∧ z < q ∧ q ^ 2 ∣ m := by
  obtain ⟨p, hpz, hp, hp12⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime 11 12).2 (by norm_num)) z
  have hp12' : p % 12 = 11 := by
    have := (ZMod.natCast_eq_natCast_iff' p 11 12).1 hp12
    omega
  refine ⟨p ^ 2, (Nat.odd_iff.2 (by omega)).pow, fun m hm => ⟨p, hp, hpz, ?_⟩⟩
  rcases eq_of_totient_eq_totient_prime_pow hp hp12' even_two le_rfl hm with rfl | rfl
  · exact dvd_rfl
  · exact dvd_mul_left _ _

/-! ### Formal fibres -/

/-- **Formal fibre, strict form.** Let `S` be a nonempty finite set of integers `r ≥ 2` with
exponents `e r ≥ 1`. Then `∏_{r ∈ S} r ^ (e r - 1) (r - 1) < ∏_{r ∈ S} r ^ (e r)`. -/
theorem formal_fibre_lt {S : Finset ℕ} {e : ℕ → ℕ} (hS : S.Nonempty) (h2 : ∀ r ∈ S, 2 ≤ r)
    (he : ∀ r ∈ S, 1 ≤ e r) :
    ∏ r ∈ S, r ^ (e r - 1) * (r - 1) < ∏ r ∈ S, r ^ e r := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert r T hrT ih =>
    rw [Finset.prod_insert hrT, Finset.prod_insert hrT]
    have hr2 := h2 r (Finset.mem_insert_self r T)
    have her := he r (Finset.mem_insert_self r T)
    have hlt : r ^ (e r - 1) * (r - 1) < r ^ e r := by
      have : r ^ e r = r ^ (e r - 1) * r := by
        rw [← pow_succ]
        congr 1
        omega
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using hlt
    · exact Nat.mul_lt_mul'' hlt (ih hT (fun s hs => h2 s (Finset.mem_insert_of_mem hs))
        (fun s hs => he s (Finset.mem_insert_of_mem hs)))

/-- **Formal fibre.** Let `S` be a finite set of integers `r ≥ 2` with exponents `e r ≥ 1` and
`∏_{r ∈ S} r ^ (e r - 1) (r - 1) = a ≥ 2`. Then `∏_{r ∈ S} r ^ (e r) ≥ a + 1`. (For `a = 1` the
empty set gives `∏ r ^ (e r) = 1`.) -/
theorem formal_fibre {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} (ha2 : 2 ≤ a) (h2 : ∀ r ∈ S, 2 ≤ r)
    (he : ∀ r ∈ S, 1 ≤ e r) (ha : ∏ r ∈ S, r ^ (e r - 1) * (r - 1) = a) :
    a + 1 ≤ ∏ r ∈ S, r ^ e r := by
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.prod_empty] at ha
    omega
  have := formal_fibre_lt hS h2 he
  omega

/-- **Formal fibre, two or more elements.** If `S` has at least two elements, then
`∏_{r ∈ S} r ^ (e r) ≥ ∏_{r ∈ S} r ^ (e r - 1) (r - 1) + 2`. -/
theorem formal_fibre_add_two {S : Finset ℕ} {e : ℕ → ℕ} (hS : 2 ≤ S.card) (h2 : ∀ r ∈ S, 2 ≤ r)
    (he : ∀ r ∈ S, 1 ≤ e r) :
    ∏ r ∈ S, r ^ (e r - 1) * (r - 1) + 2 ≤ ∏ r ∈ S, r ^ e r := by
  obtain ⟨r, hr⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hT : (S.erase r).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hr]
    omega
  rw [← Finset.mul_prod_erase S _ hr, ← Finset.mul_prod_erase S (fun r => r ^ e r) hr]
  have hr2 := h2 r hr
  have her := he r hr
  have hlt : r ^ (e r - 1) * (r - 1) < r ^ e r := by
    have : r ^ e r = r ^ (e r - 1) * r := by
      rw [← pow_succ]
      congr 1
      omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
  have hpos : 0 < r ^ (e r - 1) * (r - 1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hTlt := formal_fibre_lt hT (fun s hs => h2 s (Finset.mem_of_mem_erase hs))
    (fun s hs => he s (Finset.mem_of_mem_erase hs))
  have hTpos : 0 < ∏ s ∈ S.erase r, s ^ (e s - 1) * (s - 1) :=
    Finset.prod_pos fun s hs => by
      have := h2 s (Finset.mem_of_mem_erase hs)
      exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  nlinarith

/-- **Formal fibre, equality.** Let `S` be a finite set of integers `r ≥ 2` with exponents
`e r ≥ 1` and `∏_{r ∈ S} r ^ (e r - 1) (r - 1) = a`. Then `∏_{r ∈ S} r ^ (e r) = a + 1` if and only
if `S = {a + 1}` and `e (a + 1) = 1`. -/
theorem formal_fibre_eq_iff {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} (h2 : ∀ r ∈ S, 2 ≤ r)
    (he : ∀ r ∈ S, 1 ≤ e r) (ha : ∏ r ∈ S, r ^ (e r - 1) * (r - 1) = a) :
    ∏ r ∈ S, r ^ e r = a + 1 ↔ S = {a + 1} ∧ e (a + 1) = 1 := by
  constructor
  · intro hm
    rcases Nat.lt_or_ge S.card 2 with hc | hc
    · rcases Nat.lt_or_ge S.card 1 with hc0 | hc1
      · -- `S = ∅`
        have : S = ∅ := Finset.card_eq_zero.1 (by omega)
        subst this
        simp at ha hm
        omega
      · -- `S = {r}`
        obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
        simp only [Finset.prod_singleton] at ha hm
        have hr2 := h2 r (Finset.mem_singleton_self r)
        have her := he r (Finset.mem_singleton_self r)
        have hpow : r ^ e r = r ^ (e r - 1) * r := by
          rw [← pow_succ]
          congr 1
          omega
        -- `r ^ (e r - 1) = 1`
        have h1 : r ^ (e r - 1) = 1 := by
          have : r ^ (e r - 1) * r = r ^ (e r - 1) * (r - 1) + r ^ (e r - 1) := by
            rw [← Nat.mul_succ]
            congr 1
            omega
          omega
        have he1 : e r = 1 := by
          have := (Nat.pow_eq_one.1 h1)
          omega
        rw [he1, pow_zero, one_mul] at ha
        have hra : r = a + 1 := by omega
        subst hra
        exact ⟨rfl, he1⟩
    · have := formal_fibre_add_two hc h2 he
      omega
  · rintro ⟨rfl, he1⟩
    simp [he1]

/-- **Formal fibre, real form.** Under the hypotheses of `formal_fibre`,
`∏_{r ∈ S} r / (r - 1) ≥ (a + 1) / a`. -/
theorem formal_fibre_ratio {a : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} (ha2 : 2 ≤ a)
    (h2 : ∀ r ∈ S, 2 ≤ r) (he : ∀ r ∈ S, 1 ≤ e r)
    (ha : ∏ r ∈ S, r ^ (e r - 1) * (r - 1) = a) :
    ((a : ℝ) + 1) / a ≤ ∏ r ∈ S, (r : ℝ) / ((r : ℝ) - 1) := by
  have key : ∀ r ∈ S, (r : ℝ) / ((r : ℝ) - 1) =
      ((r ^ e r : ℕ) : ℝ) / ((r ^ (e r - 1) * (r - 1) : ℕ) : ℝ) := by
    intro r hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast h2 r hr
    have her := he r hr
    have hpow : (r : ℝ) ^ e r = (r : ℝ) ^ (e r - 1) * r := by
      rw [← pow_succ]
      congr 1
      omega
    push_cast [Nat.cast_sub (show 1 ≤ r by have := h2 r hr; omega)]
    rw [hpow]
    have h1 : (r : ℝ) ^ (e r - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    have h3 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [Finset.prod_congr rfl key, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ha]
  have hm : (a : ℝ) + 1 ≤ ((∏ r ∈ S, r ^ e r : ℕ) : ℝ) := by
    exact_mod_cast formal_fibre ha2 h2 he ha
  exact div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)

/-! ### Lemma Q: moduli `≡ 3 (mod 4)` -/

/-- The Jacobi symbol is multiplicative in its upper argument, over a finite product. -/
theorem jacobiSym_prod_left (G : Finset ℕ) (f : ℕ → ℤ) (b : ℕ) :
    jacobiSym (∏ d ∈ G, f d) b = ∏ d ∈ G, jacobiSym (f d) b := by
  induction G using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, jacobiSym.mul_left, ih]

/-- If `ℓ ≡ 3 (mod 4)` divides `1 + N_G`, then the Jacobi symbol `J(d - 1 | ℓ)` is `-1` for an
odd number of `d ∈ G`. For a prime `ℓ` this is the Legendre symbol. -/
theorem odd_card_jacobiSym_eq_neg_one {ℓ : ℕ} (hℓ4 : ℓ % 4 = 3) {G : Finset ℕ}
    (h : ℓ ∣ prodSubOne G + 1) :
    Odd (G.filter fun d => jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = -1).card := by
  -- `J(N_G | ℓ) = J(-1 | ℓ) = -1`
  have hmod : ((prodSubOne G : ℕ) : ℤ) % (ℓ : ℤ) = (-1 : ℤ) % (ℓ : ℤ) := by
    have hd : (ℓ : ℤ) ∣ -1 - ((prodSubOne G : ℕ) : ℤ) := by
      have h' : (ℓ : ℤ) ∣ ((prodSubOne G + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h
      rw [show -1 - ((prodSubOne G : ℕ) : ℤ) = -((prodSubOne G + 1 : ℕ) : ℤ) by push_cast; ring]
      exact (dvd_neg).2 h'
    exact Int.modEq_iff_dvd.2 hd
  have hJ : ∏ d ∈ G, jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = -1 := by
    rw [← jacobiSym_prod_left, ← Nat.cast_prod, ← prodSubOne, jacobiSym.mod_left' hmod,
      jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four hℓ4]
  -- the factors that are not `-1` are `1`
  have hone : ∀ d ∈ G.filter (fun d => ¬ jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = -1),
      jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = 1 := by
    intro d hd
    obtain ⟨hdG, hdn⟩ := Finset.mem_filter.1 hd
    rcases jacobiSym.trichotomy ((d - 1 : ℕ) : ℤ) ℓ with h0 | h1 | hm1
    · rw [Finset.prod_eq_zero hdG h0] at hJ
      exact absurd hJ (by decide)
    · exact h1
    · exact absurd hm1 hdn
  rw [← Finset.prod_filter_mul_prod_filter_not G (fun d => jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = -1),
    Finset.prod_congr rfl (fun d hd => (Finset.mem_filter.1 hd).2), Finset.prod_const,
    Finset.prod_congr rfl hone, Finset.prod_const_one, mul_one] at hJ
  exact (neg_one_pow_eq_neg_one_iff_odd (by decide)).1 hJ

/-- `|A Δ B| + 2 |A ∩ B| = |A| + |B|`. -/
theorem card_symmDiff_add_two_mul (A B : Finset ℕ) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : symmDiff A B = (A ∪ B) \ (A ∩ B) := symmDiff_eq_sup_sdiff_inf A B
  have h3 : (A ∩ B) ∩ (A ∪ B) = A ∩ B := Finset.inter_eq_left.2 Finset.inter_subset_union
  have h4 := Finset.card_le_card (Finset.inter_subset_union : A ∩ B ⊆ A ∪ B)
  rw [h2, Finset.card_sdiff, h3]
  omega

/-- **Lemma Q.** Let `L` be a finite set of integers `ℓ ≡ 3 (mod 4)` and `D` a finite set of
integers. Then at least `2 ^ |D| / 2 ^ |L|` subsets `G ⊆ D` (of all sizes) have `1 + N_G`
divisible by no `ℓ ∈ L`. Namely, every `G` such that, for each `ℓ ∈ L`, the Jacobi symbol
`J(d - 1 | ℓ)` is `-1` for an even number of `d ∈ G` has this property. For a prime `ℓ`, `J` is
the Legendre symbol; primality is not needed. -/
theorem two_pow_card_le_mul_card_filter_not_dvd (D L : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ % 4 = 3) :
    2 ^ D.card ≤
      2 ^ L.card * (D.powerset.filter fun G => ∀ ℓ ∈ L, ¬ ℓ ∣ prodSubOne G + 1).card := by
  -- the parity vector of `G`: the `ℓ ∈ L` for which `J(d - 1 | ℓ) = -1` for an odd number of
  -- `d ∈ G`
  set c : ℕ → Finset ℕ → Finset ℕ :=
    fun ℓ G => G.filter fun d => jacobiSym ((d - 1 : ℕ) : ℤ) ℓ = -1 with hc
  set v : Finset ℕ → Finset ℕ := fun G => L.filter fun ℓ => Odd (c ℓ G).card with hv
  set K := D.powerset.filter fun G => v G = ∅
  -- a set with zero parity vector is not killed
  have hKsub : K ⊆ D.powerset.filter fun G => ∀ ℓ ∈ L, ¬ ℓ ∣ prodSubOne G + 1 := by
    intro G hG
    obtain ⟨hGD, hvG⟩ := Finset.mem_filter.1 hG
    refine Finset.mem_filter.2 ⟨hGD, fun ℓ hℓ hdvd => ?_⟩
    have hmem : ℓ ∈ v G :=
      Finset.mem_filter.2 ⟨hℓ, odd_card_jacobiSym_eq_neg_one (hL ℓ hℓ) hdvd⟩
    rw [hvG] at hmem
    exact Finset.notMem_empty ℓ hmem
  -- the parity vector is additive for symmetric differences
  have hcΔ : ∀ ℓ G H, c ℓ (symmDiff G H) = symmDiff (c ℓ G) (c ℓ H) := by
    intro ℓ G H
    ext d
    simp only [hc, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  -- every fibre of `v` injects into `K`, by `G ↦ G Δ G₀`
  have hfib : ∀ b ∈ D.powerset.image v,
      (D.powerset.filter fun G => v G = b).card ≤ K.card := by
    intro b hb
    obtain ⟨G₀, hG₀, rfl⟩ := Finset.mem_image.1 hb
    apply Finset.card_le_card_of_injOn (fun G => symmDiff G G₀)
    · intro G hG
      rw [Finset.mem_coe] at hG
      show symmDiff G G₀ ∈ K
      obtain ⟨hGD, hvG⟩ := Finset.mem_filter.1 hG
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.symmDiff_subset_union.trans
        (Finset.union_subset (Finset.mem_powerset.1 hGD) (Finset.mem_powerset.1 hG₀))), ?_⟩
      apply Finset.eq_empty_of_forall_notMem
      intro ℓ hℓ
      obtain ⟨hℓL, hodd⟩ := Finset.mem_filter.1 hℓ
      have e := card_symmDiff_add_two_mul (c ℓ G) (c ℓ G₀)
      rw [← hcΔ] at e
      have hiff : Odd (c ℓ G).card ↔ Odd (c ℓ G₀).card := by
        have : ℓ ∈ v G ↔ ℓ ∈ v G₀ := by rw [hvG]
        simpa only [hv, Finset.mem_filter, hℓL, true_and] using this
      simp only [Nat.odd_iff] at hodd hiff
      omega
    · intro G _ H _ h
      exact symmDiff_left_injective G₀ h
  have h1 := Finset.card_le_mul_card_image D.powerset K.card hfib
  have h2 : (D.powerset.image v).card ≤ 2 ^ L.card := by
    rw [← Finset.card_powerset L]
    apply Finset.card_le_card
    intro b hb
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  rw [Finset.card_powerset] at h1
  calc 2 ^ D.card ≤ K.card * (D.powerset.image v).card := h1
    _ ≤ K.card * 2 ^ L.card := Nat.mul_le_mul_left _ h2
    _ = 2 ^ L.card * K.card := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hKsub)

/-- **Lemma Q for primes.** Let `ℓ_1, …, ℓ_r` be primes `≡ 3 (mod 4)` and let `D` be a finite
set of `k` integers. Then at least `2 ^ (k - r)` subsets `G ⊆ D` have `1 + N_G` coprime to
`ℓ_1 ⋯ ℓ_r`. -/
theorem two_pow_sub_card_le_card_filter_coprime (D L : Finset ℕ)
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ % 4 = 3) :
    2 ^ (D.card - L.card) ≤
      (D.powerset.filter fun G => Nat.Coprime (prodSubOne G + 1) (∏ ℓ ∈ L, ℓ)).card := by
  have hsub : (D.powerset.filter fun G => ∀ ℓ ∈ L, ¬ ℓ ∣ prodSubOne G + 1) ⊆
      D.powerset.filter fun G => Nat.Coprime (prodSubOne G + 1) (∏ ℓ ∈ L, ℓ) := by
    intro G hG
    obtain ⟨hGD, hnd⟩ := Finset.mem_filter.1 hG
    refine Finset.mem_filter.2 ⟨hGD, Nat.Coprime.prod_right fun ℓ hℓ => ?_⟩
    exact Nat.coprime_comm.1 (((hL ℓ hℓ).1.coprime_iff_not_dvd).2 (hnd ℓ hℓ))
  have hQ := two_pow_card_le_mul_card_filter_not_dvd D L (fun ℓ hℓ => (hL ℓ hℓ).2)
  have hc := Finset.card_le_card hsub
  rcases Nat.le_total L.card D.card with hle | hle
  · have h2 : 2 ^ D.card = 2 ^ L.card * 2 ^ (D.card - L.card) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2] at hQ
    exact (Nat.le_of_mul_le_mul_left hQ (by positivity)).trans hc
  · -- if `k ≤ r`, the empty set is counted: `1 + N_∅ = 2` is coprime to odd primes
    rw [Nat.sub_eq_zero_of_le hle, pow_zero, Nat.one_le_iff_ne_zero, Ne,
      Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset D, ?_⟩⟩
    refine Nat.Coprime.prod_right fun ℓ hℓ => ?_
    have hodd : Odd ℓ := Nat.odd_iff.2 (by have := (hL ℓ hℓ).2; omega)
    simpa [prodSubOne] using Nat.coprime_two_left.2 hodd

/-! ### Twin primes -/

/-- `(p - 1)(p + 1) + 1 = p ^ 2`: the pair merge of twin primes `p` and `p + 2` is `p ^ 2`. -/
theorem sub_one_mul_add_one_add_one_eq_sq {p : ℕ} (hp : 0 < p) :
    (p - 1) * (p + 1) + 1 = p ^ 2 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hp
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  ring

/-- The pair merge `(p - 1)(p + 2 - 1) + 1` of twin primes `p` and `p + 2` is not prime, since it
is `p ^ 2`. -/
theorem not_prime_twin_merge {p : ℕ} (hp : p.Prime) : ¬ ((p - 1) * (p + 2 - 1) + 1).Prime := by
  rw [show p + 2 - 1 = p + 1 by omega, sub_one_mul_add_one_add_one_eq_sq hp.pos]
  exact Nat.Prime.not_prime_pow le_rfl

/-! ### Pair merges, chains and pair-blocked sets

The pair merge of `a < b` is `(a - 1)(b - 1) + 1`.  A finite set `D` is a *chain* if
`b ≡ 2 (mod a)` for all `a < b` in `D` (`IsChain`), and *pair-blocked* if every pair merge of two
elements of `D` is divisible by an element of `D` (`PairBlocked`).  `IsChain`, `dvd_pair_iff` and
`not_dvd_pair` are copied from `erdos51_sprint2.lean`. -/

/-- `D` is a *chain* if every element is `≡ 2` modulo every smaller element. -/
def IsChain (D : Finset ℕ) : Prop := ∀ a ∈ D, ∀ b ∈ D, a < b → b % a = 2

/-- For `3 ≤ a < b`: `a ∣ (a - 1)(b - 1) + 1` if and only if `b ≡ 2 (mod a)`. -/
theorem dvd_pair_iff {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) :
    a ∣ (a - 1) * (b - 1) + 1 ↔ b % a = 2 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, cast_sub_one (by omega),
    cast_sub_one (by omega), ZMod.natCast_self, Nat.cast_one]
  have h2 : (2 : ℕ) % a = 2 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have hb : (b : ZMod a) = ((2 : ℕ) : ZMod a) := by
      rw [Nat.cast_ofNat]
      linear_combination -h
    rw [ZMod.natCast_eq_natCast_iff', h2] at hb
    exact hb
  · intro h
    have hb : (b : ZMod a) = ((2 : ℕ) : ZMod a) := by
      rw [ZMod.natCast_eq_natCast_iff', h2, h]
    rw [Nat.cast_ofNat] at hb
    rw [hb]
    ring

/-- For `3 ≤ a < b`, `b` does not divide `(a - 1)(b - 1) + 1`. -/
theorem not_dvd_pair {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) : ¬ b ∣ (a - 1) * (b - 1) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, cast_sub_one (by omega),
    cast_sub_one (by omega), ZMod.natCast_self, Nat.cast_one]
  intro h
  have ha2 : (a : ZMod b) = ((2 : ℕ) : ZMod b) := by
    rw [Nat.cast_ofNat]
    linear_combination -h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt (by omega)] at ha2
  omega

/-- If `c ∣ (a - 1)(b - 1) + 1` and `a ≡ 2 (mod c)`, then `c ∣ b`: modulo `c` the pair merge is
`≡ b`. -/
theorem dvd_of_dvd_pair_of_mod_left {a b c : ℕ} (hb : 1 ≤ b) (ha : a % c = 2)
    (h : c ∣ (a - 1) * (b - 1) + 1) : c ∣ b := by
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h
  rw [cast_sub_one ha1, cast_sub_one hb] at h
  have ha2 : (a : ZMod c) = 2 := by
    rw [← ZMod.natCast_mod, ha, Nat.cast_ofNat]
  rw [ha2] at h
  linear_combination h

/-- If `c ∣ (a - 1)(b - 1) + 1` and `b ≡ 2 (mod c)`, then `c ∣ a`: modulo `c` the pair merge is
`≡ a`. -/
theorem dvd_of_dvd_pair_of_mod_right {a b c : ℕ} (ha : 1 ≤ a) (hb : b % c = 2)
    (h : c ∣ (a - 1) * (b - 1) + 1) : c ∣ a := by
  rw [mul_comm] at h
  exact dvd_of_dvd_pair_of_mod_left ha hb h

/-- **Blockers below a pair.** Let `u < v` be primes, and let `c < u` divide
`(u - 1)(v - 1) + 1`. Then `u ≢ 2 (mod c)` and `v ≢ 2 (mod c)`. The integer `c` need not be
prime, and `3 ≤ u` is not needed. -/
theorem not_two_of_dvd_below {u v c : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u < v)
    (hcu : c < u) (h : c ∣ (u - 1) * (v - 1) + 1) : u % c ≠ 2 ∧ v % c ≠ 2 := by
  constructor
  · intro hmod
    rcases (Nat.dvd_prime hv).1 (dvd_of_dvd_pair_of_mod_left hv.one_lt.le hmod h) with rfl | rfl
      <;> omega
  · intro hmod
    rcases (Nat.dvd_prime hu).1 (dvd_of_dvd_pair_of_mod_right hu.one_lt.le hmod h) with rfl | rfl
      <;> omega

/-- **Blockers between the elements of a pair.** Let `0 < u < c` and
`c ∣ (u - 1)(v - 1) + 1`. Then `v ≢ 2 (mod c)`. In the application `3 ≤ u < c < v` are primes;
neither primality nor `c < v` is needed. -/
theorem not_two_of_dvd_between {u v c : ℕ} (hu : 0 < u) (huc : u < c)
    (h : c ∣ (u - 1) * (v - 1) + 1) : v % c ≠ 2 := by
  intro hmod
  have := Nat.le_of_dvd hu (dvd_of_dvd_pair_of_mod_right hu hmod h)
  omega

/-- **Pair-blocked triples are chains.** Let `x < y < w` be odd primes, and let each of the three
pair merges `(x - 1)(y - 1) + 1`, `(x - 1)(w - 1) + 1` and `(y - 1)(w - 1) + 1` be divisible by
`x`, `y` or `w`. Then `y ≡ 2 (mod x)`, `w ≡ 2 (mod x)` and `w ≡ 2 (mod y)`. -/
theorem chain_of_pairBlocked_triple {x y w : ℕ} (hx : x.Prime) (hy : y.Prime) (hw : w.Prime)
    (hx3 : 3 ≤ x) (hxy : x < y) (hyw : y < w)
    (h1 : x ∣ (x - 1) * (y - 1) + 1 ∨ y ∣ (x - 1) * (y - 1) + 1 ∨ w ∣ (x - 1) * (y - 1) + 1)
    (h2 : x ∣ (x - 1) * (w - 1) + 1 ∨ y ∣ (x - 1) * (w - 1) + 1 ∨ w ∣ (x - 1) * (w - 1) + 1)
    (h3 : x ∣ (y - 1) * (w - 1) + 1 ∨ y ∣ (y - 1) * (w - 1) + 1 ∨ w ∣ (y - 1) * (w - 1) + 1) :
    y % x = 2 ∧ w % x = 2 ∧ w % y = 2 := by
  have hy3 : 3 ≤ y := by omega
  have hxw : x < w := hxy.trans hyw
  have n1 := not_dvd_pair hx3 hxy
  have n2 := not_dvd_pair hx3 hxw
  have n3 := not_dvd_pair hy3 hyw
  rcases h3 with h3 | h3 | h3
  · -- `{y, w}` is blocked by `x`: this forces the cyclic triple
    exfalso
    have hxy' : ¬ x ∣ (x - 1) * (y - 1) + 1 := by
      intro hd
      have hmod := (dvd_pair_iff hx3 hxy).1 hd
      rcases (Nat.dvd_prime hw).1 (dvd_of_dvd_pair_of_mod_left (by omega) hmod h3) with h | h
        <;> omega
    have hxw' : ¬ x ∣ (x - 1) * (w - 1) + 1 := by
      intro hd
      have hmod := (dvd_pair_iff hx3 hxw).1 hd
      rcases (Nat.dvd_prime hy).1 (dvd_of_dvd_pair_of_mod_right (by omega) hmod h3) with h | h
        <;> omega
    have e1 : w ∣ (x - 1) * (y - 1) + 1 := by tauto
    have e2 : y ∣ (x - 1) * (w - 1) + 1 := by tauto
    exact false_of_cyclic_triple hx hy hw hx3 hxy hyw e1 e2 h3
  · -- `{y, w}` is blocked by `y`, that is, `w ≡ 2 (mod y)`
    have hwy := (dvd_pair_iff hy3 hyw).1 h3
    have hwx : w % x = 2 := by
      rcases h2 with h2 | h2 | h2
      · exact (dvd_pair_iff hx3 hxw).1 h2
      · exfalso
        have := Nat.le_of_dvd hx.pos (dvd_of_dvd_pair_of_mod_right (by omega) hwy h2)
        omega
      · exact absurd h2 n2
    have hyx : y % x = 2 := by
      rcases h1 with h1 | h1 | h1
      · exact (dvd_pair_iff hx3 hxy).1 h1
      · exact absurd h1 n1
      · exact absurd hwy (not_two_of_dvd_above hx hy hx3 hxy hyw h1)
    exact ⟨hyx, hwx, hwy⟩
  · exact absurd h3 n3

/-- `D` is *pair-blocked* if, for all `a < b` in `D`, some element of `D` divides the pair merge
`(a - 1)(b - 1) + 1`. -/
def PairBlocked (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a < b → ∃ c ∈ D, c ∣ (a - 1) * (b - 1) + 1

/-- **Pair-blocked triples are chains**, set form: a pair-blocked set `{x, y, w}` of odd primes
is a chain. -/
theorem isChain_of_pairBlocked_triple {x y w : ℕ} (hx : x.Prime) (hy : y.Prime) (hw : w.Prime)
    (hx3 : 3 ≤ x) (hxy : x < y) (hyw : y < w) (hB : PairBlocked {x, y, w}) :
    IsChain {x, y, w} := by
  have conv : ∀ n, (∃ c ∈ ({x, y, w} : Finset ℕ), c ∣ n) → x ∣ n ∨ y ∣ n ∨ w ∣ n := by
    rintro n ⟨c, hc, hcn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> simp [hcn]
  obtain ⟨h1, h2, h3⟩ := chain_of_pairBlocked_triple hx hy hw hx3 hxy hyw
    (conv _ (hB x (by simp) y (by simp) hxy))
    (conv _ (hB x (by simp) w (by simp) (hxy.trans hyw)))
    (conv _ (hB y (by simp) w (by simp) hyw))
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | assumption | omega

/-- **Extension lemma.** Let `D` be a pair-blocked finite set of odd primes. If `D \ {x}` is a
chain for some `x ∈ D`, then `D` is a chain. -/
theorem isChain_of_pairBlocked_of_isChain_erase {D : Finset ℕ}
    (hD : ∀ p ∈ D, p.Prime ∧ 3 ≤ p) (hB : PairBlocked D) {x : ℕ} (hx : x ∈ D)
    (hC : IsChain (D.erase x)) : IsChain D := by
  have hxp := (hD x hx).1
  have hx3 := (hD x hx).2
  -- every element above `x` is `≡ 2 (mod x)`
  have above : ∀ e ∈ D, x < e → e % x = 2 := by
    intro e he hxe
    by_contra hne
    have he' : e ∈ D.erase x := Finset.mem_erase.2 ⟨by omega, he⟩
    obtain ⟨c, hcD, hc⟩ := hB x hx e he hxe
    have hcx : c ≠ x := by
      rintro rfl
      exact hne ((dvd_pair_iff hx3 hxe).1 hc)
    have hce : c ≠ e := by
      rintro rfl
      exact not_dvd_pair hx3 hxe hc
    have hc' : c ∈ D.erase x := Finset.mem_erase.2 ⟨hcx, hcD⟩
    have hc3 := (hD c hcD).2
    rcases lt_or_gt_of_ne hce with hlt | hgt
    · -- `c < e`: then `e ≡ 2 (mod c)`, so `c ∣ x`
      have hcx' := dvd_of_dvd_pair_of_mod_right (by omega) (hC c hc' e he' hlt) hc
      rcases (Nat.dvd_prime hxp).1 hcx' with h | h <;> omega
    · -- `c > e`: `not_two_of_dvd_above` contradicts `c ≡ 2 (mod e)`
      exact not_two_of_dvd_above hxp (hD e he).1 hx3 hxe hgt hc (hC e he' c hc' hgt)
  -- `x` is `≡ 2` modulo every element below it
  have below : ∀ e ∈ D, e < x → x % e = 2 := by
    by_contra hcon
    push Not at hcon
    have hWne : (D.filter fun e => e < x ∧ x % e ≠ 2).Nonempty := by
      obtain ⟨e, he, hex, hmod⟩ := hcon
      exact ⟨e, Finset.mem_filter.2 ⟨he, hex, hmod⟩⟩
    obtain ⟨e, heW, hmax⟩ := Finset.exists_max_image _ (fun t => t) hWne
    obtain ⟨he, hex, hmod⟩ := Finset.mem_filter.1 heW
    have hep := (hD e he).1
    have he3 := (hD e he).2
    have he' : e ∈ D.erase x := Finset.mem_erase.2 ⟨by omega, he⟩
    obtain ⟨c, hcD, hc⟩ := hB e he x hx hex
    have hce : c ≠ e := by
      rintro rfl
      exact hmod ((dvd_pair_iff he3 hex).1 hc)
    have hcx : c ≠ x := by
      rintro rfl
      exact not_dvd_pair he3 hex hc
    have hc' : c ∈ D.erase x := Finset.mem_erase.2 ⟨hcx, hcD⟩
    have hc3 := (hD c hcD).2
    rcases lt_or_gt_of_ne hce with hlt | hgt
    · -- `c < e`: then `e ≡ 2 (mod c)`, so `c ∣ x`
      have hcx' := dvd_of_dvd_pair_of_mod_left (by omega) (hC c hc' e he' hlt) hc
      rcases (Nat.dvd_prime hxp).1 hcx' with h | h <;> omega
    · rcases lt_or_gt_of_ne hcx with hcx2 | hcx2
      · -- `e < c < x`: then `c` lies in the filtered set, against the maximality of `e`
        have hxc : x % c ≠ 2 := by
          intro hxc
          have := Nat.le_of_dvd hep.pos (dvd_of_dvd_pair_of_mod_right (by omega) hxc hc)
          omega
        have : c ≤ e := hmax c (Finset.mem_filter.2 ⟨hcD, hcx2, hxc⟩)
        omega
      · -- `c > x`: `c ≡ 2 (mod x)` by the first part, against `not_two_of_dvd_above`
        exact not_two_of_dvd_above hep hxp he3 hex hcx2 hc (above c hcD hcx2)
  intro a ha b hb hab
  by_cases hax : a = x
  · subst hax
    exact above b hb hab
  by_cases hbx : b = x
  · subst hbx
    exact below a ha hab
  exact hC a (Finset.mem_erase.2 ⟨hax, ha⟩) b (Finset.mem_erase.2 ⟨hbx, hb⟩) hab

end Erdos51Theory
