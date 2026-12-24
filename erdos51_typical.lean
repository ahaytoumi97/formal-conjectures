import Mathlib

/-!
# Erdős Problem 51: the deterministic steps behind the typical behaviour of `R(a)`

For a totient `a` let `n_a` be the least `n` with `φ n = a` (`leastPre a`) and put
`R a = n_a / a`.  [Erdős Problem 51](https://www.erdosproblems.com/51) asks whether `R` is
unbounded.  The note `erdos51_typical.tex` studies `R a` for almost all totients `a`.  Its
density statements combine K. Ford's construction (*The distribution of totients*,
Ramanujan J. 2 (1998), §5) with the deterministic facts proved here.

Write `ratio n = n / φ n`, so `R a = ratio n_a` for a totient `a`.

## The three requested statements

* `R_le_two_mul_ratio_of_odd`: if `m` is odd and `φ m = a`, then `R a ≤ 2 · ratio m`.
  (`R_le_ratio` gives the stronger `R a ≤ ratio m` for every preimage `m`.)
* `two_le_R_of_even_least`: if the least preimage of `a ≠ 0` is even, then `2 ≤ R a`.
* `ratio_le_of_large_primes`: if every odd prime factor of `m ≠ 0` exceeds `Y > 1` and `m` has at
  most `K` prime factors, then `ratio m ≤ 2 (Y / (Y - 1)) ^ K`.

## Parity and the `2`-adic valuation

* `four_dvd_least_of_even`: an even least preimage is divisible by `4`.
* `odd_least_of_R_lt_two`: `R a < 2` forces an odd least preimage.
* `card_primeFactors_le_of_odd`: an odd preimage `n` of `a` has `ω(n) ≤ v₂(a)`.
* `half_of_no_odd_preimage`: a nonzero totient with no odd preimage is twice a totient.

## The multiplier step

* `le_R_of_forall_dvd`: if every preimage of `a` is divisible by a preimage of `d`, then
  `R d ≤ R a`.
* `R_mul_le_R_mul_ratio`: if `n` is coprime to `n_d`, then `R (d φ n) ≤ R d · ratio n`.
* `coprime_of_large_primes`: if every prime factor of `n` exceeds `d + 1`, then `n` is coprime to
  every preimage of `d`.
* `R_multiplier`: if moreover every preimage of `d φ n` is `e n` with `φ e = d`, then
  `R (d φ n) = R d · ratio n`; `le_R_multiplier`, `R_multiplier_le` give the two bounds used with
  Ford's construction.

## Witnesses

* `totient_witness_514`, `ratio_witness_514`: `φ (2^9 · 257^2) = 2^16 · 257` and its ratio is
  `257/128`.
* `totient_witness_record`: `φ (3 · 5 · 17 · 47 · 347) = 2^9 · 23 · 173`, with ratio
  `4158795 / 2037248 > 2.0413`.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.  Check it with `lake env lean erdos51_typical.lean`.
-/

open Finset
open scoped Nat

namespace Erdos51Typical

/-! ## Definitions and basic facts -/

/-- `a` is a value of Euler's function. -/
def IsTotient (a : ℕ) : Prop := ∃ n, φ n = a

/-- The least preimage `n_a = min {n : φ n = a}` (it is `0` when `a` is not a totient). -/
noncomputable def leastPre (a : ℕ) : ℕ := sInf {n : ℕ | φ n = a}

/-- `R a = n_a / a`. -/
noncomputable def R (a : ℕ) : ℝ := (leastPre a : ℝ) / (a : ℝ)

/-- The ratio `n / φ n`. -/
noncomputable def ratio (n : ℕ) : ℝ := (n : ℝ) / (φ n : ℝ)

theorem totient_leastPre {a : ℕ} (ha : IsTotient a) : φ (leastPre a) = a :=
  Nat.sInf_mem (s := {n : ℕ | φ n = a}) ha

theorem leastPre_le {a m : ℕ} (h : φ m = a) : leastPre a ≤ m :=
  Nat.sInf_le (show m ∈ {n : ℕ | φ n = a} from h)

theorem leastPre_ne_zero {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) : leastPre a ≠ 0 := by
  intro h
  have := totient_leastPre ha
  rw [h, Nat.totient_zero] at this
  exact ha0 this.symm

/-- For a totient, `R a` is the ratio of its least preimage. -/
theorem R_eq_ratio {a : ℕ} (ha : IsTotient a) : R a = ratio (leastPre a) := by
  unfold R ratio
  rw [totient_leastPre ha]

/-- Every preimage bounds `R` from above. -/
theorem R_le_ratio {a m : ℕ} (h : φ m = a) : R a ≤ ratio m := by
  unfold R ratio
  subst h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast leastPre_le rfl

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem one_le_ratio {n : ℕ} (hn : n ≠ 0) : 1 ≤ ratio n := by
  unfold ratio
  have hpos : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
  rw [le_div_iff₀ hpos, one_mul]
  exact_mod_cast Nat.totient_le n

theorem R_nonneg (a : ℕ) : 0 ≤ R a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The ratio is multiplicative on coprime factors. -/
theorem ratio_mul {a b : ℕ} (h : Nat.Coprime a b) : ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [Nat.totient_mul h]
  push_cast
  rw [div_mul_div_comm]

theorem ratio_two_mul_of_odd {m : ℕ} (hm : Odd m) : ratio (2 * m) = 2 * ratio m := by
  unfold ratio
  rw [Nat.totient_two_mul_of_odd hm]
  push_cast
  ring

/-- Euler's product: `ratio m = ∏_{p ∣ m} p / (p - 1)`. -/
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

/-- Each Euler factor is at least `1`. -/
theorem one_le_factor {p : ℕ} (hp : p.Prime) : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The ratio is monotone along divisibility. -/
theorem ratio_le_ratio_of_dvd {e n : ℕ} (h : e ∣ n) (hn : n ≠ 0) : ratio e ≤ ratio n := by
  have he : e ≠ 0 := by
    rintro rfl
    exact hn (Nat.eq_zero_of_zero_dvd h)
  rw [ratio_eq_prod he, ratio_eq_prod hn]
  have hsub : e.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono h hn
  rw [← Finset.prod_sdiff hsub]
  have hge : 1 ≤ ∏ p ∈ n.primeFactors \ e.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.one_le_prod₀ fun p hp =>
      one_le_factor (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1)
  have hnn : 0 ≤ ∏ p ∈ e.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => le_trans zero_le_one (one_le_factor (Nat.prime_of_mem_primeFactors hp))
  nlinarith

/-! ## The three requested statements -/

/-- For odd `m` with `φ m = a`, the even preimage `2 m` gives `R a ≤ 2 · ratio m`. -/
theorem R_le_two_mul_ratio_of_odd {a m : ℕ} (hm : Odd m) (h : φ m = a) :
    R a ≤ 2 * ratio m := by
  rw [← ratio_two_mul_of_odd hm]
  apply R_le_ratio
  rw [Nat.totient_two_mul_of_odd hm, h]

/-- An even `n ≠ 0` has `n / φ n ≥ 2`. -/
theorem two_le_ratio_of_even {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) : 2 ≤ ratio n := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hm
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hn
    exact (Nat.not_even_iff_odd.2 hm) hn
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 hm).pow_left k
  rw [ratio_mul hcop]
  have h2 : ratio (2 ^ k) = 2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    unfold ratio
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos j)]
    simp only [Nat.succ_sub_one, mul_one]
    push_cast
    rw [pow_succ]
    field_simp
  rw [h2]
  have := one_le_ratio hm0
  linarith

/-- If the least preimage of a nonzero totient is even, then `R a ≥ 2`. -/
theorem two_le_R_of_even_least {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (h : Even (leastPre a)) : 2 ≤ R a := by
  rw [R_eq_ratio ha]
  exact two_le_ratio_of_even h (leastPre_ne_zero ha ha0)

/-- A large-prime tail has a small ratio: if every odd prime factor of `m` exceeds `Y > 1` and `m`
has at most `K` prime factors, then `m / φ m ≤ 2 (Y / (Y - 1)) ^ K`. -/
theorem ratio_le_of_large_primes {m K : ℕ} {Y : ℝ} (hm : m ≠ 0) (hY : 1 < Y)
    (hlarge : ∀ p ∈ m.primeFactors, p ≠ 2 → Y < p) (hK : m.primeFactors.card ≤ K) :
    ratio m ≤ 2 * (Y / (Y - 1)) ^ K := by
  rw [ratio_eq_prod hm, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· = 2)]
  have hY1 : (0 : ℝ) < Y - 1 := by linarith
  have hfac_nonneg : ∀ p ∈ m.primeFactors, (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := fun p hp =>
    le_trans zero_le_one (one_le_factor (Nat.prime_of_mem_primeFactors hp))
  have h1 : ∏ p ∈ m.primeFactors.filter (· = 2), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
    rw [Finset.filter_eq']
    split_ifs
    · norm_num
    · norm_num
  have hq : (1 : ℝ) ≤ Y / (Y - 1) := by
    rw [le_div_iff₀ hY1]
    linarith
  have h2 : ∏ p ∈ m.primeFactors.filter (fun p => ¬ p = 2), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (Y / (Y - 1)) ^ K := by
    calc ∏ p ∈ m.primeFactors.filter (fun p => ¬ p = 2), ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ m.primeFactors.filter (fun p => ¬ p = 2), (Y / (Y - 1)) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            exact hfac_nonneg p (Finset.mem_filter.1 hp).1
          · intro p hp
            obtain ⟨hpm, hp2⟩ := Finset.mem_filter.1 hp
            have hYp := hlarge p hpm hp2
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [div_le_div_iff₀ hp1 hY1]
            nlinarith
      _ = (Y / (Y - 1)) ^ (m.primeFactors.filter (fun p => ¬ p = 2)).card := Finset.prod_const _
      _ ≤ (Y / (Y - 1)) ^ K := pow_le_pow_right₀ hq ((Finset.card_filter_le _ _).trans hK)
  have hnn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => ¬ p = 2), ((p : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_nonneg fun p hp => hfac_nonneg p (Finset.mem_filter.1 hp).1
  calc _ ≤ 2 * ∏ p ∈ m.primeFactors.filter (fun p => ¬ p = 2), ((p : ℝ) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ ≤ 2 * (Y / (Y - 1)) ^ K := by linarith

/-! ## Parity and the `2`-adic valuation -/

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

/-- `R a < 2` forces an odd least preimage. -/
theorem odd_least_of_R_lt_two {a : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0) (h : R a < 2) :
    Odd (leastPre a) := by
  rcases Nat.even_or_odd (leastPre a) with he | ho
  · exact absurd (two_le_R_of_even_least ha ha0 he) (not_le.2 h)
  · exact ho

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

/-- An odd preimage `n` of `a` has at most `v₂(a)` distinct prime factors. -/
theorem card_primeFactors_le_of_odd {n : ℕ} (hn : Odd n) :
    n.primeFactors.card ≤ (φ n).factorization 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.not_odd_zero hn
  have hφ : φ n ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn0)).ne'
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hφ).1 (two_pow_card_dvd_totient hn)

/-- A nonzero totient none of whose preimages is odd is twice a totient: its preimages are
`2 ^ k u` with `u` odd and `k ≥ 2`, and `φ (2 ^ k u) = 2 φ (2 ^ (k - 1) u)`. -/
theorem half_of_no_odd_preimage {a n : ℕ} (hn : φ n = a) (ha0 : a ≠ 0)
    (hno : ∀ m, φ m = a → Even m) : ∃ m, a = 2 * φ m := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hn
    exact ha0 hn.symm
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcop : ∀ j, Nat.Coprime (2 ^ j) u := fun j => (Nat.coprime_two_left.2 hu).pow_left j
  match k, hn with
  | 0, hn =>
    rw [pow_zero, one_mul] at hn
    exact absurd (hno u hn) (Nat.not_even_iff_odd.2 hu)
  | 1, hn =>
    rw [pow_one, Nat.totient_two_mul_of_odd hu] at hn
    exact absurd (hno u hn) (Nat.not_even_iff_odd.2 hu)
  | j + 2, hn =>
    refine ⟨2 ^ (j + 1) * u, ?_⟩
    rw [← hn, Nat.totient_mul (hcop _), Nat.totient_mul (hcop _),
      Nat.totient_prime_pow Nat.prime_two (by omega), Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp only [Nat.add_one_sub_one]
    ring

/-! ## The multiplier step -/

/-- If every preimage of `a` is divisible by some preimage of `d`, then `R d ≤ R a`. -/
theorem le_R_of_forall_dvd {a d : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (h : ∀ n, φ n = a → ∃ e, φ e = d ∧ e ∣ n) : R d ≤ R a := by
  obtain ⟨e, he, hdvd⟩ := h _ (totient_leastPre ha)
  calc R d ≤ ratio e := R_le_ratio he
    _ ≤ ratio (leastPre a) := ratio_le_ratio_of_dvd hdvd (leastPre_ne_zero ha ha0)
    _ = R a := (R_eq_ratio ha).symm

/-- If all preimages of `a` are divisible by `k`, then `R a ≥ ratio k`. -/
theorem ratio_le_R_of_forall_dvd {a k : ℕ} (ha : IsTotient a) (ha0 : a ≠ 0)
    (h : ∀ n, φ n = a → k ∣ n) : ratio k ≤ R a := by
  rw [R_eq_ratio ha]
  exact ratio_le_ratio_of_dvd (h _ (totient_leastPre ha)) (leastPre_ne_zero ha ha0)

/-- A preimage `e` of `d` and an `n` coprime to it give `R (d φ n) ≤ ratio e · ratio n`. -/
theorem R_mul_le {d n e : ℕ} (he : φ e = d) (hcop : Nat.Coprime e n) :
    R (d * φ n) ≤ ratio e * ratio n := by
  rw [← ratio_mul hcop]
  apply R_le_ratio
  rw [Nat.totient_mul hcop, he]

/-- If `n` is coprime to the least preimage of `d`, then `R (d φ n) ≤ R d · ratio n`. -/
theorem R_mul_le_R_mul_ratio {d n : ℕ} (hd : IsTotient d) (hcop : Nat.Coprime (leastPre d) n) :
    R (d * φ n) ≤ R d * ratio n := by
  rw [R_eq_ratio hd]
  exact R_mul_le (totient_leastPre hd) hcop

/-- A prime factor `q` of a preimage of `d ≠ 0` satisfies `q ≤ d + 1`, since `q - 1 ∣ d`. -/
theorem prime_le_of_dvd_preimage {e d q : ℕ} (he : φ e = d) (hd : d ≠ 0) (hq : q.Prime)
    (hqe : q ∣ e) : q ≤ d + 1 := by
  have h1 : φ q ∣ φ e := Nat.totient_dvd_of_dvd hqe
  rw [Nat.totient_prime hq, he] at h1
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h1
  omega

/-- If every prime factor of `n ≠ 0` exceeds `d + 1`, then `n` is coprime to every preimage
of `d ≠ 0`. -/
theorem coprime_of_large_primes {d n e : ℕ} (hd : d ≠ 0) (he : φ e = d) (hn : n ≠ 0)
    (hlarge : ∀ q ∈ n.primeFactors, d + 1 < q) : Nat.Coprime e n := by
  apply Nat.coprime_of_dvd
  intro q hq hqe hqn
  have h1 := prime_le_of_dvd_preimage he hd hq hqe
  have h2 := hlarge q (Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩)
  omega

/-- The fibre identity: if `n` is coprime to every preimage of `d` and every preimage of `d φ n`
has the form `e n` with `φ e = d`, then `R (d φ n) = R d · ratio n`. -/
theorem R_mul_eq {d n : ℕ} (hd : IsTotient d)
    (hcop : ∀ e, φ e = d → Nat.Coprime e n)
    (hfib : ∀ m, φ m = d * φ n → ∃ e, φ e = d ∧ m = e * n) :
    R (d * φ n) = R d * ratio n := by
  apply le_antisymm (R_mul_le_R_mul_ratio hd (hcop _ (totient_leastPre hd)))
  have hT : IsTotient (d * φ n) :=
    ⟨leastPre d * n, by rw [Nat.totient_mul (hcop _ (totient_leastPre hd)), totient_leastPre hd]⟩
  obtain ⟨e, he, heq⟩ := hfib _ (totient_leastPre hT)
  rw [R_eq_ratio hT, heq, ratio_mul (hcop e he)]
  exact mul_le_mul_of_nonneg_right (R_le_ratio he) (ratio_nonneg n)

/-- The deterministic core of the multiplier step in Ford's construction: if every prime factor
of `n` exceeds `d + 1` and every preimage of `d φ n` is `e n` with `φ e = d`, then
`R (d φ n) = R d · (n / φ n)`. -/
theorem R_multiplier {d n : ℕ} (hd : IsTotient d) (hd0 : d ≠ 0) (hn : n ≠ 0)
    (hlarge : ∀ q ∈ n.primeFactors, d + 1 < q)
    (hfib : ∀ m, φ m = d * φ n → ∃ e, φ e = d ∧ m = e * n) :
    R (d * φ n) = R d * ratio n :=
  R_mul_eq hd (fun _ he => coprime_of_large_primes hd0 he hn hlarge) hfib

/-- Lower bound of the multiplier step: `R d ≤ R (d φ n)`. -/
theorem le_R_multiplier {d n : ℕ} (hd : IsTotient d) (hd0 : d ≠ 0) (hn : n ≠ 0)
    (hlarge : ∀ q ∈ n.primeFactors, d + 1 < q)
    (hfib : ∀ m, φ m = d * φ n → ∃ e, φ e = d ∧ m = e * n) :
    R d ≤ R (d * φ n) := by
  rw [R_multiplier hd hd0 hn hlarge hfib]
  have h1 := one_le_ratio hn
  have h2 := R_nonneg d
  nlinarith

/-- Upper bound of the multiplier step: `R (d φ n) ≤ R d · C` whenever `n / φ n ≤ C`. -/
theorem R_multiplier_le {d n : ℕ} {C : ℝ} (hd : IsTotient d) (hd0 : d ≠ 0) (hn : n ≠ 0)
    (hlarge : ∀ q ∈ n.primeFactors, d + 1 < q)
    (hfib : ∀ m, φ m = d * φ n → ∃ e, φ e = d ∧ m = e * n) (hC : ratio n ≤ C) :
    R (d * φ n) ≤ R d * C := by
  rw [R_multiplier hd hd0 hn hlarge hfib]
  exact mul_le_mul_of_nonneg_left hC (R_nonneg d)

/-! ## Witnesses -/

theorem totient_witness_514 : φ (2 ^ 9 * 257 ^ 2) = 2 ^ 16 * 257 := by
  have h257 : Nat.Prime 257 := by norm_num
  rw [Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num),
    Nat.totient_prime_pow h257 (by norm_num)]
  norm_num

theorem ratio_witness_514 : ratio (2 ^ 9 * 257 ^ 2) = 257 / 128 := by
  unfold ratio
  rw [totient_witness_514]
  norm_num

/-- `2^16 · 257 = 16842752` is the first totient without an odd preimage (computed in
`test_erdos51_typical.py`); every preimage is divisible by `514`, so `R ≥ ratio 514 = 257/128`. -/
theorem ratio_514 : ratio 514 = 257 / 128 := by
  have h : φ 514 = 256 := by
    rw [show (514 : ℕ) = 2 * 257 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime (by norm_num)]
  unfold ratio
  rw [h]
  norm_num

theorem totient_witness_record : φ (3 * 5 * 17 * 47 * 347) = 2 ^ 9 * 23 * 173 := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p47 : Nat.Prime 47 := by norm_num
  have p347 : Nat.Prime 347 := by norm_num
  rw [Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_prime p3, Nat.totient_prime p5,
    Nat.totient_prime p17, Nat.totient_prime p47, Nat.totient_prime p347]
  norm_num

theorem ratio_witness_record : (2.0413 : ℝ) < ratio (3 * 5 * 17 * 47 * 347) := by
  unfold ratio
  rw [totient_witness_record]
  norm_num

end Erdos51Typical
