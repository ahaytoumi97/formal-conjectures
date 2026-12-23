import Mathlib

/-!
# Erdős Problem 51: valuation constraints and the forced-`21` criterion

For a totient `a`, [Erdős Problem 51](https://www.erdosproblems.com/51) asks whether the least
`n` with `φ n = a`, divided by `a`, is unbounded.  This file proves two elementary facts about
the fibres of `φ`.

## Valuation balance

Let `S` be a finite set of primes, `e p ≥ 1` for `p ∈ S`, and `N = ∏ p ∈ S, p ^ e p`
(`seed S e`).  Let `φ m = φ N`.  A prime of `m` outside `S` is *new*; a prime of `S` that does
not divide `m` is *deleted*.  For a prime `σ` put
`Δ_σ = ∑ q new, v_σ (q - 1) - ∑ P deleted, v_σ (P - 1)` (`balance S m σ`).

* `factorization_totient`: `v_σ (φ n) = (v_σ n - 1) + ∑ r ∣ n prime, v_σ (r - 1)`, with truncated
  subtraction.
* `balance_eq`: `Δ_σ = (v_σ N - 1) - (v_σ m - 1)`, with truncated subtractions.
* `balance_nonpos_of_not_mem`, `balance_nonpos_of_exp_one`: if `σ ∉ S`, or `σ ∈ S` and `e σ = 1`,
  then `Δ_σ ≤ 0`.
* `balance_of_kept`: if `σ ∈ S` divides `m`, then `Δ_σ = e σ - v_σ m ≤ e σ - 1`.
* `balance_of_deleted`: if `σ ∈ S` does not divide `m`, then `Δ_σ = e σ - 1`.
* `exists_deleted_of_new`: if `σ ∉ S` or `e σ = 1`, and `σ ∣ q - 1` for a new prime `q`, then
  `σ ∣ P - 1` for a deleted prime `P`.
* `exists_new_of_deleted`: a deleted prime `P` with `e P ≥ 2` divides `q - 1` for a new prime `q`.

## The forced-`21` criterion

Let `Y ≥ 3`, `Z ≥ 1`, `a = 4 * 3 ^ Y * 7 ^ Z` (`target Y Z`) and `f v w = 2 * 3 ^ v * 7 ^ w + 1`.

* `forced_21_iff`: every `n` with `φ n = a` is divisible by `21` if and only if the four
  conditions of `Criterion Y Z` hold.
* `fibre_of_criterion`: in that case `φ n = a` exactly for `n = 3 ^ Y * 7 ^ (Z + 1)` and
  `n = 2 * (3 ^ Y * 7 ^ (Z + 1))`.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Finset
open scoped Nat

namespace Erdos51

/-! ## Valuation balance -/

/-- The `σ`-adic valuation of `φ n`:
`v_σ (φ n) = (v_σ n - 1) + ∑ r ∈ n.primeFactors, v_σ (r - 1)`, with truncated subtraction. -/
theorem factorization_totient {n : ℕ} (hn : n ≠ 0) (σ : ℕ) :
    (φ n).factorization σ =
      (n.factorization σ - 1) + ∑ r ∈ n.primeFactors, (r - 1).factorization σ := by
  have hterm : ∀ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)).factorization σ =
      (if p = σ then n.factorization p - 1 else 0) + (p - 1).factorization σ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (Nat.sub_ne_zero_of_lt hpp.one_lt),
      hpp.factorization_pow, Finsupp.add_apply, Finsupp.single_apply]
  have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) ≠ 0 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mul_ne_zero (pow_ne_zero _ hpp.ne_zero) (Nat.sub_ne_zero_of_lt hpp.one_lt)
  rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod, Nat.support_factorization,
    Nat.factorization_prod hne, Finsupp.finsetSum_apply, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  split_ifs with h
  · rfl
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
    rw [h]
    rfl

/-- The seed `N = ∏ p ∈ S, p ^ e p`. -/
def seed (S : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ e p

/-- The balance `Δ_σ`: the sum of `v_σ (q - 1)` over the new primes `q` of `m`, minus the sum of
`v_σ (P - 1)` over the deleted primes `P` of `S`. -/
def balance (S : Finset ℕ) (m σ : ℕ) : ℤ :=
  ∑ q ∈ m.primeFactors \ S, ((q - 1).factorization σ : ℤ) -
    ∑ P ∈ S \ m.primeFactors, ((P - 1).factorization σ : ℤ)

section Balance

variable {S : Finset ℕ} {e : ℕ → ℕ} {m : ℕ}

/-- The seed is not zero. -/
private theorem seed_ne_zero (hS : ∀ p ∈ S, p.Prime) : seed S e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero

/-- The valuation of the seed at `σ` is `e σ` if `σ ∈ S`, and `0` otherwise. -/
private theorem factorization_seed (hS : ∀ p ∈ S, p.Prime) (σ : ℕ) :
    (seed S e).factorization σ = if σ ∈ S then e σ else 0 := by
  rw [seed, Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero,
    Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun p hp ↦ by rw [(hS p hp).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']

/-- The prime factors of the seed are the elements of `S`. -/
private theorem primeFactors_seed (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) :
    (seed S e).primeFactors = S := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_seed hS]
  split_ifs with h
  · simpa [h] using Nat.one_le_iff_ne_zero.1 (he p h)
  · simp [h]

/-- The exact balance: `Δ_σ = (v_σ N - 1) - (v_σ m - 1)`, where both subtractions inside the
brackets are truncated. -/
theorem balance_eq (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) (σ : ℕ) :
    balance S m σ =
      (((seed S e).factorization σ - 1 : ℕ) : ℤ) - ((m.factorization σ - 1 : ℕ) : ℤ) := by
  have h1 := factorization_totient hm σ
  have h2 := factorization_totient (seed_ne_zero (e := e) hS) σ
  rw [primeFactors_seed hS he, ← h, h1] at h2
  rw [← Finset.sum_inter_add_sum_sdiff m.primeFactors S,
    ← Finset.sum_inter_add_sum_sdiff S m.primeFactors, Finset.inter_comm S] at h2
  rw [balance, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

/-- If `σ ∉ S`, then `Δ_σ ≤ 0`. -/
theorem balance_nonpos_of_not_mem (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {σ : ℕ} (hσ : σ ∉ S) : balance S m σ ≤ 0 := by
  rw [balance_eq hS he hm h, factorization_seed hS, ite_eq_right hσ]
  omega

/-- If `σ ∈ S` has exponent `1`, then `Δ_σ ≤ 0`. -/
theorem balance_nonpos_of_exp_one (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {σ : ℕ} (hσ : σ ∈ S) (h1 : e σ = 1) : balance S m σ ≤ 0 := by
  rw [balance_eq hS he hm h, factorization_seed hS, ite_eq_left hσ, h1]
  omega

/-- If `σ ∈ S` is kept (`σ ∣ m`), then `Δ_σ = e σ - v_σ m`, and so `Δ_σ ≤ e σ - 1`. -/
theorem balance_of_kept (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {σ : ℕ} (hσ : σ ∈ S) (hk : σ ∣ m) :
    balance S m σ = (e σ : ℤ) - (m.factorization σ : ℤ) ∧ balance S m σ ≤ (e σ : ℤ) - 1 := by
  have h1 := he σ hσ
  have h2 := (hS σ hσ).factorization_pos_of_dvd hm hk
  rw [balance_eq hS he hm h, factorization_seed hS, ite_eq_left hσ]
  omega

/-- If `σ ∈ S` is deleted (`¬ σ ∣ m`), then `Δ_σ = e σ - 1`. -/
theorem balance_of_deleted (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {σ : ℕ} (hσ : σ ∈ S) (hd : ¬ σ ∣ m) :
    balance S m σ = (e σ : ℤ) - 1 := by
  have h1 := he σ hσ
  rw [balance_eq hS he hm h, factorization_seed hS, ite_eq_left hσ,
    Nat.factorization_eq_zero_of_not_dvd hd]
  omega

/-- Carriers are forced.  Let `σ` be a prime with `σ ∉ S` or `e σ = 1`.  If `σ ∣ q - 1` for a new
prime `q` of `m`, then `σ ∣ P - 1` for a deleted prime `P`. -/
theorem exists_deleted_of_new (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {σ : ℕ} (hσ : σ.Prime) (h1 : σ ∉ S ∨ e σ = 1)
    {q : ℕ} (hq : q ∈ m.primeFactors \ S) (hdvd : σ ∣ q - 1) :
    ∃ P ∈ S \ m.primeFactors, σ ∣ P - 1 := by
  have hΔ : balance S m σ ≤ 0 := by
    by_cases hσS : σ ∈ S
    · exact balance_nonpos_of_exp_one hS he hm h hσS (h1.resolve_left (not_not.2 hσS))
    · exact balance_nonpos_of_not_mem hS he hm h hσS
  by_contra hcon
  push Not at hcon
  have hq1 : q - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1).one_lt
  have hpos : 0 < (q - 1).factorization σ := hσ.factorization_pos_of_dvd hq1 hdvd
  have hle : (q - 1).factorization σ ≤ ∑ r ∈ m.primeFactors \ S, (r - 1).factorization σ :=
    Finset.single_le_sum (f := fun r ↦ (r - 1).factorization σ) (fun _ _ ↦ Nat.zero_le _) hq
  have hzero : ∑ P ∈ S \ m.primeFactors, (P - 1).factorization σ = 0 :=
    Finset.sum_eq_zero fun P hP ↦ Nat.factorization_eq_zero_of_not_dvd (hcon P hP)
  rw [balance, ← Nat.cast_sum, ← Nat.cast_sum, hzero] at hΔ
  omega

/-- A deleted prime with exponent at least `2` starts a regress: it divides `q - 1` for a new
prime `q` of `m`. -/
theorem exists_new_of_deleted (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) (hm : m ≠ 0)
    (h : φ m = φ (seed S e)) {P : ℕ} (hP : P ∈ S) (hd : ¬ P ∣ m) (h2 : 2 ≤ e P) :
    ∃ q ∈ m.primeFactors \ S, P ∣ q - 1 := by
  have hΔ := balance_of_deleted hS he hm h hP hd
  by_contra hcon
  push Not at hcon
  have hzero : ∑ q ∈ m.primeFactors \ S, (q - 1).factorization P = 0 :=
    Finset.sum_eq_zero fun q hq ↦ Nat.factorization_eq_zero_of_not_dvd (hcon q hq)
  rw [balance, ← Nat.cast_sum, ← Nat.cast_sum, hzero] at hΔ
  omega

end Balance

/-! ## The forced-`21` criterion -/

/-- `f v w = 2 * 3 ^ v * 7 ^ w + 1`. -/
def f (v w : ℕ) : ℕ := 2 * 3 ^ v * 7 ^ w + 1

/-- The totient `4 * 3 ^ Y * 7 ^ Z`. -/
def target (Y Z : ℕ) : ℕ := 4 * 3 ^ Y * 7 ^ Z

/-- The four conditions on the primes of the form `f v w`. -/
structure Criterion (Y Z : ℕ) : Prop where
  /-- `a + 1` is not prime. -/
  c0 : ¬ (target Y Z + 1).Prime
  /-- Row `Z`: `f v Z` is not prime for `v ≤ Y`. -/
  c1 : ∀ v ≤ Y, ¬ (f v Z).Prime
  /-- Column `Y - 1`: `f (Y - 1) w` is not prime for `w ≤ Z`. -/
  c2 : ∀ w ≤ Z, ¬ (f (Y - 1) w).Prime
  /-- No complementary pair: there are no two distinct points `x = (v, w)` and
  `x' = (Y - v, Z - w)`, both outside `{(0, 0), (1, 0)}`, with `f x` and `f x'` both prime. -/
  c3 : ∀ v ≤ Y, ∀ w ≤ Z, (v, w) ≠ (0, 0) → (v, w) ≠ (1, 0) → (Y - v, Z - w) ≠ (0, 0) →
    (Y - v, Z - w) ≠ (1, 0) → (v, w) ≠ (Y - v, Z - w) →
    ¬ ((f v w).Prime ∧ (f (Y - v) (Z - w)).Prime)

/-- A product `3 ^ a * 7 ^ b` is odd. -/
private theorem not_two_dvd (a b : ℕ) : ¬ 2 ∣ 3 ^ a * 7 ^ b := by
  have h : Odd (3 ^ a * 7 ^ b) := (Odd.pow (by decide)).mul (Odd.pow (by decide))
  exact fun h2 ↦ Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 h2)

/-- The exponents of `3` and `7` in `3 ^ a * 7 ^ b` are unique. -/
private theorem three_seven_inj {a b c d : ℕ} (h : 3 ^ a * 7 ^ b = 3 ^ c * 7 ^ d) :
    a = c ∧ b = d := by
  have key : ∀ x y : ℕ,
      (3 ^ x * 7 ^ y).factorization = Finsupp.single 3 x + Finsupp.single 7 y := by
    intro x y
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_three.factorization_pow, Nat.prime_seven.factorization_pow]
  have h' := congrArg Nat.factorization h
  rw [key, key] at h'
  exact ⟨by simpa using DFunLike.congr_fun h' 3, by simpa using DFunLike.congr_fun h' 7⟩

/-- The map `f` is injective. -/
private theorem f_inj {v w v' w' : ℕ} (h : f v w = f v' w') : v = v' ∧ w = w' := by
  simp only [f] at h
  exact three_seven_inj (by linarith)

/-- A prime divisor of `4 * 3 ^ Y * 7 ^ Z` is `2`, `3` or `7`. -/
private theorem prime_dvd_target {p Y Z : ℕ} (hp : p.Prime) (h : p ∣ 4 * 3 ^ Y * 7 ^ Z) :
    p = 2 ∨ p = 3 ∨ p = 7 := by
  rcases hp.dvd_mul.1 h with h | h
  · rcases hp.dvd_mul.1 h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
        (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).1 (hp.dvd_of_dvd_pow h)))

/-- A prime other than `2`, `3`, `7` has exponent zero in a divisor of `4 * 3 ^ Y * 7 ^ Z`. -/
private theorem exp_eq_zero {p i Y Z : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h7 : p ≠ 7)
    (h : p ^ i ∣ 4 * 3 ^ Y * 7 ^ Z) : i = 0 := by
  by_contra hi
  rcases prime_dvd_target hp ((dvd_pow_self p hi).trans h) with h | h | h <;> contradiction

/-- An odd prime `q` with `c * (q - 1) = 4 * 3 ^ Y * 7 ^ Z` and `c` even has the form `f v w`. -/
private theorem exists_eq_f {q c Y Z : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hc : 2 ∣ c)
    (h : c * (q - 1) = 4 * 3 ^ Y * 7 ^ Z) : ∃ v w, q = f v w := by
  obtain ⟨c', rfl⟩ := hc
  obtain ⟨t, ht⟩ := (hq.even_sub_one hq2).two_dvd
  have h' : t * c' = 3 ^ Y * 7 ^ Z := by rw [ht] at h; linarith
  obtain ⟨t1, t2, h1, h2, h3⟩ := Nat.dvd_mul.1 (Dvd.intro c' h')
  obtain ⟨v, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 h1
  obtain ⟨w, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_seven).1 h2
  have := hq.one_lt
  exact ⟨v, w, by rw [f, mul_assoc, h3]; omega⟩

/-- Split off the full power of a prime divisor `p` of `n`, and compute `φ n`. -/
private theorem exists_peel {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hpn : p ∣ n) :
    ∃ i r, n = p ^ (i + 1) * r ∧ ¬ p ∣ r ∧ φ n = p ^ i * (p - 1) * φ r := by
  obtain ⟨e, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  cases e with
  | zero => rw [pow_zero, one_mul] at hpn; exact absurd hpn hr
  | succ i =>
    refine ⟨i, r, rfl, hr, ?_⟩
    rw [Nat.totient_mul (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hr)),
      Nat.totient_prime_pow_succ hp]

/-- An odd `n ≠ 1` whose totient is not divisible by `8` is a power of an odd prime, or a product
of powers of two distinct odd primes. -/
private theorem odd_cases {n : ℕ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hodd : ¬ 2 ∣ n) (h8 : ¬ 8 ∣ φ n) :
    (∃ p i, p.Prime ∧ p ≠ 2 ∧ n = p ^ (i + 1) ∧ φ n = p ^ i * (p - 1)) ∨
    ∃ p q i j, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ n = p ^ (i + 1) * q ^ (j + 1) ∧
      φ n = p ^ i * (p - 1) * (q ^ j * (q - 1)) := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  have hp2 : p ≠ 2 := fun h ↦ hodd (h ▸ hpn)
  obtain ⟨i, r, rfl, hr, hφ⟩ := exists_peel hp hn0 hpn
  by_cases hr1 : r = 1
  · exact Or.inl ⟨p, i, hp, hp2, by rw [hr1, mul_one], by rw [hφ, hr1, Nat.totient_one, mul_one]⟩
  · have hr0 : r ≠ 0 := fun h ↦ hn0 (by rw [h, mul_zero])
    obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr1
    have hq2 : q ≠ 2 := fun h ↦ hodd (h ▸ hqr.mul_left _)
    have hpq : p ≠ q := fun h ↦ hr (h ▸ hqr)
    obtain ⟨j, s, rfl, hs, hφr⟩ := exists_peel hq hr0 hqr
    have hs1 : s = 1 := by
      by_contra hs1
      have hs0 : s ≠ 0 := fun h ↦ hr0 (by rw [h, mul_zero])
      have hs2 : s ≠ 2 := fun h ↦ hodd (by rw [h]; exact (dvd_mul_left 2 _).mul_left _)
      obtain ⟨a, ha⟩ := (Nat.totient_even (show 2 < s by omega)).two_dvd
      obtain ⟨b, hb⟩ := (hp.even_sub_one hp2).two_dvd
      obtain ⟨c, hc⟩ := (hq.even_sub_one hq2).two_dvd
      apply h8
      rw [hφ, hφr, ha, hb, hc]
      exact ⟨p ^ i * b * (q ^ j * c * a), by ring⟩
    exact Or.inr ⟨p, q, i, j, hp, hq, hp2, hq2, hpq, by rw [hs1, mul_one],
      by rw [hφ, hφr, hs1, Nat.totient_one, mul_one]⟩

/-- Under the criterion, no power of an odd prime has totient `4 * 3 ^ Y * 7 ^ Z`. -/
private theorem prime_pow_four {Y Z p i : ℕ} (h : Criterion Y Z) (hp : p.Prime) (hp2 : p ≠ 2)
    (heq : p ^ i * (p - 1) = 4 * 3 ^ Y * 7 ^ Z) : False := by
  by_cases hp3 : p = 3
  · subst hp3
    have heq' : 3 ^ i * 2 = 4 * 3 ^ Y * 7 ^ Z := heq
    exact not_two_dvd i 0 ⟨3 ^ Y * 7 ^ Z, by rw [pow_zero, mul_one]; linarith⟩
  by_cases hp7 : p = 7
  · subst hp7
    have heq' : 7 ^ i * 6 = 4 * 3 ^ Y * 7 ^ Z := heq
    exact not_two_dvd 1 i ⟨3 ^ Y * 7 ^ Z, by rw [pow_one]; linarith⟩
  have hi : i = 0 := exp_eq_zero hp hp2 hp3 hp7 (Dvd.intro _ heq)
  subst hi
  rw [pow_zero, one_mul] at heq
  have h1 := hp.one_lt
  have h2 : target Y Z + 1 = p := by rw [target]; omega
  exact h.c0 (h2 ▸ hp)

/-- Under the criterion, no power of an odd prime has totient `2 * 3 ^ Y * 7 ^ Z`. -/
private theorem prime_pow_two {Y Z p i : ℕ} (hY : 3 ≤ Y) (hZ : 1 ≤ Z) (h : Criterion Y Z)
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : p ^ i * (p - 1) = 2 * 3 ^ Y * 7 ^ Z) : False := by
  by_cases hp3 : p = 3
  · subst hp3
    have heq' : 3 ^ i * 2 = 2 * 3 ^ Y * 7 ^ Z := heq
    have := three_seven_inj (a := i) (b := 0) (c := Y) (d := Z)
      (by rw [pow_zero, mul_one]; linarith)
    omega
  by_cases hp7 : p = 7
  · subst hp7
    have heq' : 7 ^ i * 6 = 2 * 3 ^ Y * 7 ^ Z := heq
    have := three_seven_inj (a := 1) (b := i) (c := Y) (d := Z) (by rw [pow_one]; linarith)
    omega
  have hi : i = 0 := exp_eq_zero (Y := Y) (Z := Z) hp hp2 hp3 hp7 ⟨2 * (p - 1), by linarith⟩
  subst hi
  rw [pow_zero, one_mul] at heq
  have h1 := hp.one_lt
  have h2 : f Y Z = p := by rw [f]; omega
  exact h.c1 Y le_rfl (h2 ▸ hp)

/-- Under the criterion, an odd prime paired with `3` is `7`, with exponents `Y` and `Z + 1`. -/
private theorem pair_three {Y Z q i j : ℕ} (h : Criterion Y Z) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q ≠ 3) (heq : 3 ^ i * 2 * (q ^ j * (q - 1)) = 4 * 3 ^ Y * 7 ^ Z) :
    q = 7 ∧ i + 1 = Y ∧ j = Z := by
  by_cases hq7 : q = 7
  · subst hq7
    have heq' : 3 ^ i * 2 * (7 ^ j * 6) = 4 * 3 ^ Y * 7 ^ Z := heq
    exact ⟨rfl, three_seven_inj (by rw [pow_succ]; linarith)⟩
  · exfalso
    have hj : j = 0 := exp_eq_zero hq hq2 hq3 hq7 ⟨3 ^ i * 2 * (q - 1), by rw [← heq]; ring⟩
    subst hj
    rw [pow_zero, one_mul] at heq
    obtain ⟨v, w, rfl⟩ := exists_eq_f hq hq2 (Dvd.intro_left _ rfl) heq
    rw [f, Nat.add_sub_cancel] at heq
    obtain ⟨h1, rfl⟩ := three_seven_inj (a := i + v) (b := w) (c := Y) (d := Z)
      (by rw [pow_add]; linarith)
    exact h.c1 v (by omega) hq

/-- Under the criterion, `7` cannot be paired with an odd prime outside `{3, 7}`. -/
private theorem pair_seven {Y Z q i j : ℕ} (h : Criterion Y Z) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq3 : q ≠ 3) (hq7 : q ≠ 7) (heq : 7 ^ i * 6 * (q ^ j * (q - 1)) = 4 * 3 ^ Y * 7 ^ Z) :
    False := by
  have hj : j = 0 := exp_eq_zero hq hq2 hq3 hq7 ⟨7 ^ i * 6 * (q - 1), by rw [← heq]; ring⟩
  subst hj
  rw [pow_zero, one_mul] at heq
  obtain ⟨v, w, rfl⟩ := exists_eq_f hq hq2 ⟨7 ^ i * 3, by ring⟩ heq
  rw [f, Nat.add_sub_cancel] at heq
  obtain ⟨h1, h2⟩ := three_seven_inj (a := v + 1) (b := i + w) (c := Y) (d := Z)
    (by rw [pow_add, pow_add, pow_one]; linarith)
  have h3 : Y - 1 = v := by omega
  exact h.c2 w (by omega) (h3 ▸ hq)

/-- Under the criterion, two odd primes outside `{3, 7}` cannot have
`(p - 1) * (q - 1) = 4 * 3 ^ Y * 7 ^ Z`. -/
private theorem pair_generic {Y Z p q : ℕ} (h : Criterion Y Z) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq7 : q ≠ 7)
    (hpq : p ≠ q) (heq : (p - 1) * (q - 1) = 4 * 3 ^ Y * 7 ^ Z) : False := by
  obtain ⟨v, w, rfl⟩ := exists_eq_f hp hp2 (hq.even_sub_one hq2).two_dvd
    (by rw [← heq, mul_comm])
  obtain ⟨v', w', rfl⟩ := exists_eq_f hq hq2 (hp.even_sub_one hp2).two_dvd heq
  simp only [f, Nat.add_sub_cancel] at heq
  obtain ⟨h1, h2⟩ := three_seven_inj (a := v + v') (b := w + w') (c := Y) (d := Z)
    (by rw [pow_add, pow_add]; linarith)
  have hv : Y - v = v' := by omega
  have hw : Z - w = w' := by omega
  refine h.c3 v (by omega) w (by omega) ?_ ?_ ?_ ?_ ?_ ⟨hp, by rw [hv, hw]; exact hq⟩
  · intro h0
    rw [Prod.mk.injEq] at h0
    exact hp3 (by rw [h0.1, h0.2]; rfl)
  · intro h0
    rw [Prod.mk.injEq] at h0
    exact hp7 (by rw [h0.1, h0.2]; rfl)
  · intro h0
    rw [hv, hw, Prod.mk.injEq] at h0
    exact hq3 (by rw [h0.1, h0.2]; rfl)
  · intro h0
    rw [hv, hw, Prod.mk.injEq] at h0
    exact hq7 (by rw [h0.1, h0.2]; rfl)
  · intro h0
    rw [hv, hw, Prod.mk.injEq] at h0
    exact hpq (by rw [h0.1, h0.2])

/-- Under the criterion, two powers of distinct odd primes whose totients have product
`4 * 3 ^ Y * 7 ^ Z` are `3 ^ Y` and `7 ^ (Z + 1)`. -/
private theorem pair_cases {Y Z p q i j : ℕ} (h : Criterion Y Z) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (heq : p ^ i * (p - 1) * (q ^ j * (q - 1)) = 4 * 3 ^ Y * 7 ^ Z) :
    (p = 3 ∧ q = 7 ∧ i + 1 = Y ∧ j = Z) ∨ (p = 7 ∧ q = 3 ∧ i = Z ∧ j + 1 = Y) := by
  by_cases hp3 : p = 3
  · subst hp3
    exact Or.inl ⟨rfl, pair_three h hq hq2 (Ne.symm hpq) heq⟩
  by_cases hq3 : q = 3
  · subst hq3
    have heq' : p ^ i * (p - 1) * (3 ^ j * 2) = 4 * 3 ^ Y * 7 ^ Z := heq
    obtain ⟨h1, h2, h3⟩ := pair_three (i := j) (j := i) h hp hp2 hp3 (by rw [← heq']; ring)
    exact Or.inr ⟨h1, rfl, h3, h2⟩
  by_cases hp7 : p = 7
  · subst hp7
    exact (pair_seven h hq hq2 hq3 (Ne.symm hpq) heq).elim
  by_cases hq7 : q = 7
  · subst hq7
    have heq' : p ^ i * (p - 1) * (7 ^ j * 6) = 4 * 3 ^ Y * 7 ^ Z := heq
    exact (pair_seven (i := j) (j := i) h hp hp2 hp3 hp7 (by rw [← heq']; ring)).elim
  have hi : i = 0 := exp_eq_zero hp hp2 hp3 hp7 ⟨(p - 1) * (q ^ j * (q - 1)), by rw [← heq]; ring⟩
  have hj : j = 0 := exp_eq_zero hq hq2 hq3 hq7 ⟨p ^ i * (p - 1) * (q - 1), by rw [← heq]; ring⟩
  subst hi hj
  exact (pair_generic h hp hq hp2 hp3 hp7 hq2 hq3 hq7 hpq (by rw [← heq]; ring)).elim

/-- Under the criterion, the only odd `n` with `φ n = 4 * 3 ^ Y * 7 ^ Z` is
`3 ^ Y * 7 ^ (Z + 1)`. -/
private theorem odd_fibre_four {Y Z n : ℕ} (h : Criterion Y Z) (hodd : ¬ 2 ∣ n)
    (hφ : φ n = 4 * 3 ^ Y * 7 ^ Z) : n = 3 ^ Y * 7 ^ (Z + 1) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hodd (dvd_zero 2)
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [Nat.totient_one] at hφ
    exact not_two_dvd Y Z ⟨0, by linarith⟩
  have h8 : ¬ 8 ∣ φ n := by
    rw [hφ]
    rintro ⟨c, hc⟩
    exact not_two_dvd Y Z ⟨c, by linarith⟩
  rcases odd_cases hn0 hn1 hodd h8 with
    ⟨p, i, hp, hp2, rfl, hpi⟩ | ⟨p, q, i, j, hp, hq, hp2, hq2, hpq, rfl, hpq'⟩
  · exact (prime_pow_four h hp hp2 (hpi.symm.trans hφ)).elim
  · rcases pair_cases h hp hq hp2 hq2 hpq (hpq'.symm.trans hφ) with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · exact mul_comm _ _

/-- Under the criterion, no odd `n` has `φ n = 2 * 3 ^ Y * 7 ^ Z`. -/
private theorem odd_fibre_two {Y Z n : ℕ} (hY : 3 ≤ Y) (hZ : 1 ≤ Z) (h : Criterion Y Z)
    (hodd : ¬ 2 ∣ n) (hφ : φ n = 2 * 3 ^ Y * 7 ^ Z) : False := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hodd (dvd_zero 2)
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [Nat.totient_one] at hφ
    exact not_two_dvd Y Z ⟨0, by linarith⟩
  have h4 : ¬ 4 ∣ φ n := by
    rw [hφ]
    rintro ⟨c, hc⟩
    exact not_two_dvd Y Z ⟨c, by linarith⟩
  have h8 : ¬ 8 ∣ φ n := fun h ↦ h4 (dvd_trans (by norm_num) h)
  rcases odd_cases hn0 hn1 hodd h8 with
    ⟨p, i, hp, hp2, rfl, hpi⟩ | ⟨p, q, i, j, hp, hq, hp2, hq2, hpq, rfl, hpq'⟩
  · exact prime_pow_two hY hZ h hp hp2 (hpi.symm.trans hφ)
  · obtain ⟨b, hb⟩ := (hp.even_sub_one hp2).two_dvd
    obtain ⟨c, hc⟩ := (hq.even_sub_one hq2).two_dvd
    apply h4
    rw [hpq', hb, hc]
    exact ⟨p ^ i * b * (q ^ j * c), by ring⟩

/-- The fibre under the criterion: `φ n = 4 * 3 ^ Y * 7 ^ Z` exactly for
`n = 3 ^ Y * 7 ^ (Z + 1)` and `n = 2 * (3 ^ Y * 7 ^ (Z + 1))`. -/
theorem fibre_of_criterion {Y Z : ℕ} (hY : 3 ≤ Y) (hZ : 1 ≤ Z) (h : Criterion Y Z) (n : ℕ) :
    φ n = target Y Z ↔ n = 3 ^ Y * 7 ^ (Z + 1) ∨ n = 2 * (3 ^ Y * 7 ^ (Z + 1)) := by
  constructor
  · intro hφ
    rw [target] at hφ
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Nat.totient_zero] at hφ
      exact not_two_dvd Y Z ⟨0, by linarith⟩
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, r, rfl, hr, hφr⟩ := exists_peel Nat.prime_two hn0 h2
      rw [hφr, Nat.add_one_sub_one, mul_one] at hφ
      match k, hφ with
      | 0, hφ =>
        rw [pow_zero, one_mul] at hφ
        rw [odd_fibre_four h hr hφ, zero_add, pow_one]
        exact Or.inr rfl
      | 1, hφ =>
        exact (odd_fibre_two hY hZ h hr (by rw [pow_one] at hφ; linarith)).elim
      | k + 2, hφ =>
        exfalso
        have hk : 2 ^ k * φ r = 3 ^ Y * 7 ^ Z := by rw [pow_add] at hφ; linarith
        have hr0 : r ≠ 0 := fun h0 ↦ hn0 (by rw [h0, mul_zero])
        have hr2 : ¬ 2 < r := fun hlt ↦ by
          obtain ⟨a, ha⟩ := (Nat.totient_even hlt).two_dvd
          exact not_two_dvd Y Z ⟨2 ^ k * a, by rw [← hk, ha]; ring⟩
        have hr1 : r = 1 := by omega
        rw [hr1, Nat.totient_one, mul_one] at hk
        have h3 : 3 ∣ 2 ^ k := hk ▸ (dvd_pow_self 3 (by omega)).mul_right _
        have := Nat.prime_three.dvd_of_dvd_pow h3
        omega
    · exact Or.inl (odd_fibre_four h h2 hφ)
  · obtain ⟨Y, rfl⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
    have hcop : Nat.Coprime (3 ^ (Y + 1)) (7 ^ (Z + 1)) := Nat.Coprime.pow _ _ (by decide)
    have hφ : φ (3 ^ (Y + 1) * 7 ^ (Z + 1)) = target (Y + 1) Z := by
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_three,
        Nat.totient_prime_pow_succ Nat.prime_seven, target]
      ring
    rintro (rfl | rfl)
    · exact hφ
    · rw [Nat.totient_mul (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by decide))
        (Nat.Coprime.pow_right _ (by decide))), Nat.totient_two, one_mul, hφ]

/-- The exact criterion: every `n` with `φ n = 4 * 3 ^ Y * 7 ^ Z` is divisible by `21` if and only
if the four conditions hold. -/
theorem forced_21_iff {Y Z : ℕ} (hY : 3 ≤ Y) (hZ : 1 ≤ Z) :
    (∀ n, φ n = target Y Z → 21 ∣ n) ↔ Criterion Y Z := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hprime
      have h21 := H _ (by rw [Nat.totient_prime hprime, Nat.add_sub_cancel])
      have h3 : 3 ∣ target Y Z := ((dvd_pow_self 3 (by omega)).mul_left 4).mul_right _
      omega
    · intro v hv hprime
      obtain ⟨Z, rfl⟩ : ∃ Z', Z = Z' + 1 := ⟨Z - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, Y = v + d := ⟨Y - v, by omega⟩
      have hf : f v (Z + 1) = 14 * (3 ^ v * 7 ^ Z) + 1 := by rw [f]; ring
      have hne : 3 ≠ f v (Z + 1) := by omega
      have hcop : Nat.Coprime (3 ^ (d + 1)) (f v (Z + 1)) :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_three hprime).2 hne)
      have h21 := H (3 ^ (d + 1) * f v (Z + 1)) (by
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_three,
          Nat.totient_prime hprime, f, target, Nat.add_sub_cancel]
        ring)
      rcases Nat.prime_seven.dvd_mul.1 (dvd_trans (by norm_num) h21) with h7 | h7
      · have := Nat.prime_seven.dvd_of_dvd_pow h7
        omega
      · omega
    · intro w hw hprime
      obtain ⟨Y, rfl⟩ : ∃ Y', Y = Y' + 3 := ⟨Y - 3, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, Z = w + d := ⟨Z - w, by omega⟩
      rw [show Y + 3 - 1 = Y + 2 from rfl] at hprime
      have hf : f (Y + 2) w = 18 * (3 ^ Y * 7 ^ w) + 1 := by rw [f]; ring
      have hne : 7 ≠ f (Y + 2) w := by omega
      have hcop : Nat.Coprime (7 ^ (d + 1)) (f (Y + 2) w) :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_seven hprime).2 hne)
      have h21 := H (7 ^ (d + 1) * f (Y + 2) w) (by
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_seven,
          Nat.totient_prime hprime, f, target, Nat.add_sub_cancel]
        ring)
      rcases Nat.prime_three.dvd_mul.1 (dvd_trans (by norm_num) h21) with h3 | h3
      · have := Nat.prime_three.dvd_of_dvd_pow h3
        omega
      · omega
    · rintro v hv w hw h00 - h00' - hne ⟨hq, hq'⟩
      have hqq : f v w ≠ f (Y - v) (Z - w) := fun heq ↦
        hne (by rw [Prod.mk.injEq]; exact f_inj heq)
      have h21 := H (f v w * f (Y - v) (Z - w)) (by
        rw [Nat.totient_mul ((Nat.coprime_primes hq hq').2 hqq), Nat.totient_prime hq,
          Nat.totient_prime hq', f, f, target, Nat.add_sub_cancel, Nat.add_sub_cancel]
        obtain ⟨d, rfl⟩ : ∃ d, Y = v + d := ⟨Y - v, by omega⟩
        obtain ⟨e, rfl⟩ : ∃ e, Z = w + e := ⟨Z - w, by omega⟩
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        ring)
      rcases Nat.prime_three.dvd_mul.1 (dvd_trans (by norm_num) h21) with h3 | h3
      · have h3' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3
        exact h00 (by rw [Prod.mk.injEq]; exact f_inj (h3'.symm.trans (rfl : 3 = f 0 0)))
      · have h3' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq').1 h3
        exact h00' (by rw [Prod.mk.injEq]; exact f_inj (h3'.symm.trans (rfl : 3 = f 0 0)))
  · intro h n hn
    rcases (fibre_of_criterion hY hZ h n).1 hn with rfl | rfl
    · exact Nat.mul_dvd_mul (dvd_pow_self 3 (by omega)) (dvd_pow_self 7 (by omega))
    · exact (Nat.mul_dvd_mul (dvd_pow_self 3 (by omega)) (dvd_pow_self 7 (by omega))).mul_left 2

end Erdos51
