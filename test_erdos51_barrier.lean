import Mathlib

/-!
# Erdős Problem 51: the barrier theorem and its converse-with-a-gap for a general prime set

For a totient `a`, let `n_a` be the least `n` with `φ n = a`, and `R a = n_a / a`.
[Erdős Problem 51](https://www.erdosproblems.com/51) asks whether `R` is unbounded.

Let `S` be a finite set of primes such that `p - 1` is `S`-smooth for every `p ∈ S`
(`PhiClosed S`).  Put `a_K = φ (∏ p ∈ S, p ^ K)` (`target S K`),
`ρ(S) = ∏ p ∈ S, p / (p - 1)` (`rho S`), and let `Q_S` be the set of primes `q ∉ S` with
`q - 1` `S`-smooth (`Q S`).

## Main results

* `barrier`: if `K - 1 > ∑ q ∈ Q_S(K), v_p (q - 1)` for every `p ∈ S`, where `Q_S(K)` is the
  finite set of `q ∈ Q_S` with `q - 1 ∣ a_K` (`QK S K`), then every preimage of `a_K` is
  divisible by every prime of `S`, the least preimage of `a_K` is `∏ p ∈ S, p ^ K`, and
  `R a_K = ρ(S)`.  No hypothesis on `Q_S` is needed.
* `barrier_of_finite`, `barrier_eventually`: the same conclusion when `Q_S` is finite and
  `K - 1 > ∑ q ∈ Q_S, v_p (q - 1)`; in particular for all large `K`.
* `converse_gap`: if `Q_S` is infinite, then
  `R a_K ≤ ρ(S) * (1 - 1 / max S) * (1 + 2 ^ (1 - K))` for infinitely many `K`.
* `finite_iff_eventually_gt`, `infinite_iff_frequently_le`, `finite_iff_eventually_eq`: for `c`
  strictly between `ρ(S) * (1 - 1 / max S)` and `ρ(S)`, `Q_S` is finite exactly when `R a_K > c`
  for all large `K`, and exactly when `R a_K = ρ(S)` for all large `K`.
* `infinite_Q_2357_iff`: the instance `S = {2, 3, 5, 7}`, `c = 4`.
* `barrier_two_33`: a case where the hypothesis of `barrier` holds.  For `S = {2}` and `K = 33`,
  the least `n` with `φ n = 2 ^ 32` is `2 ^ 33`, so `R (2 ^ 32) = 2`.

## References

* The barrier theorem is due to the note "A no answer needs smooth shifted primes"
  (Erdős Problem a Day, 21 October 2026).  For `S = {2}` it is an observation of Carmichael.
* R. Leshner, *The least integer with a prescribed totient* (28 November 2026),
  <https://github.com/rleshner/erdos-51>, proves the instance `S = {2, 3, 5, 7}`, `c = 4` in Lean.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Finset Filter
open scoped Nat

namespace Erdos51

/-! ## Definitions -/

/-- `S` is a set of primes such that every prime factor of `p - 1` lies in `S`, for each `p ∈ S`.
Equivalently, `p - 1` is `S`-smooth for every `p ∈ S`. -/
structure PhiClosed (S : Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  closed : ∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S

/-- The seed `∏ p ∈ S, p ^ K`. -/
def seed (S : Finset ℕ) (K : ℕ) : ℕ := ∏ p ∈ S, p ^ K

/-- The target `a_K = φ (∏ p ∈ S, p ^ K)`. -/
def target (S : Finset ℕ) (K : ℕ) : ℕ := φ (seed S K)

/-- `Q_S`: the primes `q ∉ S` such that `q - 1` is `S`-smooth. -/
def Q (S : Finset ℕ) : Set ℕ :=
  {q | q.Prime ∧ q ∉ S ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → r ∈ S}

/-- `Q_S(K)`: the primes `q ∉ S` with `q - 1 ∣ a_K`.  This set is finite. -/
def QK (S : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (range (target S K + 2)).filter fun q => q.Prime ∧ q ∉ S ∧ q - 1 ∣ target S K

/-- `ρ(S) = ∏ p ∈ S, p / (p - 1)`. -/
def rho (S : Finset ℕ) : ℚ := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)

/-- `R a = n_a / a`, where `n_a` is the least `n` with `φ n = a`.
If `a` is not a totient, then `R a = 0`. -/
noncomputable def R (a : ℕ) : ℚ := ((sInf {n : ℕ | φ n = a} : ℕ) : ℚ) / (a : ℚ)

/-- The competitor preimage of `a_K`, `K = v_p (q - 1) + 1`, that omits the prime `p`:
`q * ∏ r ∈ S \ {p}, r ^ (K - v_r (q - 1) + v_r (p - 1))`. -/
def competitor (S : Finset ℕ) (q p : ℕ) : ℕ :=
  q * ∏ r ∈ S.erase p,
    r ^ (padicValNat p (q - 1) + 1 - padicValNat r (q - 1) + padicValNat r (p - 1))

/-! ## Foundations -/

/-- The totient of a product of prime powers over a finite set of primes. -/
theorem totient_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ)
    (he : ∀ p ∈ S, 0 < e p) :
    φ (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, (p ^ (e p - 1) * (p - 1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp : p.Prime := hS p (mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have heT : ∀ q ∈ T, 0 < e q := fun q hq => he q (mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ T, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hT q hq)).2 ?_)
      rintro rfl
      exact hpT hq
    rw [prod_insert hpT, prod_insert hpT, Nat.totient_mul hcop,
      Nat.totient_prime_pow hp (he p (mem_insert_self p T)), ih hT heT]

/-- `a_K = ∏ p ∈ S, p ^ (K - 1) * (p - 1)` for `K ≥ 1`. -/
theorem target_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K : ℕ} (hK : 0 < K) :
    target S K = ∏ p ∈ S, (p ^ (K - 1) * (p - 1)) :=
  totient_prod_pow hS (fun _ => K) fun _ _ => hK

/-- `a_K` is positive. -/
theorem target_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (K : ℕ) : 0 < target S K := by
  rw [target, Nat.totient_pos, seed]
  exact prod_pos fun p hp => pow_pos (hS p hp).pos K

/-- `a_K` is `S`-smooth. -/
theorem prime_dvd_target {S : Finset ℕ} (hS : PhiClosed S) {K r : ℕ} (hr : r.Prime)
    (h : r ∣ target S K) : r ∈ S := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : target S 0 = 1 := by simp [target, seed]
    rw [h1] at h
    exact absurd (Nat.dvd_one.1 h) hr.ne_one
  · rw [target_eq hS.prime hK] at h
    obtain ⟨p, hp, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).1 h
    rcases (Nat.Prime.dvd_mul hr).1 hrp with h1 | h1
    · have h2 : r = p :=
        (Nat.prime_dvd_prime_iff_eq hr (hS.prime p hp)).1 (hr.dvd_of_dvd_pow h1)
      exact h2 ▸ hp
    · exact hS.closed p hp r hr h1

/-- The seed has ratio `ρ(S)`: `(∏ p ∈ S, p ^ K) / a_K = ρ(S)` for `K ≥ 1`. -/
theorem seed_div_target {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K : ℕ} (hK : 0 < K) :
    (seed S K : ℚ) / (target S K : ℚ) = rho S := by
  rw [target_eq hS hK, seed, rho, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := hS p hp
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp'.ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := by exact_mod_cast hp'.one_lt
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pred hp'.pos,
    pow_succ]
  field_simp

/-- `n / φ n = ∏ r ∣ n, r / (r - 1)`. -/
theorem cast_div_totient {n : ℕ} (hn : n ≠ 0) :
    (n : ℚ) / (φ n : ℚ) = ∏ r ∈ n.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := by
  have h : (φ n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) =
      (n : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) := by
    have h0 := congrArg (Nat.cast : ℕ → ℚ) (Nat.totient_mul_prod_primeFactors n)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at h0
    rw [h0]
    congr 1
    exact prod_congr rfl fun p hp => Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)
  have hφ : (φ n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'
  have hprod : ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun p hp => ?_
    have : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hφ hprod]
  linarith

/-- Any preimage bounds `R` from above. -/
theorem R_le_of_totient_eq {a n : ℕ} (h : φ n = a) : R a ≤ (n : ℚ) / (a : ℚ) := by
  have hle : sInf {n : ℕ | φ n = a} ≤ n := Nat.sInf_le h
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hle) (Nat.cast_nonneg a)

/-! ## Valuations -/

/-- `v_p (a_K) = (K - 1) + ∑ s ∈ S, v_p (s - 1)` for `p ∈ S` and `K ≥ 1`. -/
theorem factorization_target {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K : ℕ} (hK : 0 < K)
    {p : ℕ} (hp : p ∈ S) :
    (target S K).factorization p = (K - 1) + ∑ s ∈ S, (s - 1).factorization p := by
  have hne : ∀ s ∈ S, s ^ (K - 1) * (s - 1) ≠ 0 := fun s hs =>
    mul_ne_zero (pow_ne_zero _ (hS s hs).ne_zero) (Nat.sub_ne_zero_of_lt (hS s hs).one_lt)
  have h : ∀ s ∈ S, (s ^ (K - 1) * (s - 1)).factorization p =
      (if s = p then K - 1 else 0) + (s - 1).factorization p := by
    intro s hs
    have hs' := hS s hs
    rw [Nat.factorization_mul (pow_ne_zero _ hs'.ne_zero) (Nat.sub_ne_zero_of_lt hs'.one_lt),
      Nat.factorization_pow, hs'.factorization]
    rcases eq_or_ne s p with hsp | hsp <;> simp [hsp]
  rw [target_eq hS hK, Nat.factorization_prod_apply hne, Finset.sum_congr rfl h,
    Finset.sum_add_distrib, Finset.sum_ite_eq' S p]
  simp [hp]

/-- If `p ∤ n`, the power of `p` in `φ n` comes only from the factors `r - 1`. -/
theorem factorization_totient_of_not_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : ¬ p ∣ n) :
    (φ n).factorization p = ∑ r ∈ n.primeFactors, (r - 1).factorization p := by
  have hne : ∀ r ∈ n.primeFactors, r ^ (n.factorization r - 1) * (r - 1) ≠ 0 := fun r hr =>
    mul_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)
      (Nat.sub_ne_zero_of_lt (Nat.prime_of_mem_primeFactors hr).one_lt)
  rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors,
    Nat.factorization_prod_apply hne]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Nat.prime_of_mem_primeFactors hr
  have hrp : r ≠ p := by
    rintro rfl
    exact hpn (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.factorization_mul (pow_ne_zero _ hr'.ne_zero) (Nat.sub_ne_zero_of_lt hr'.one_lt),
    Nat.factorization_pow, hr'.factorization]
  simp [hrp]

/-! ## The barrier theorem -/

/-- Every prime of a preimage of `a_K` lies in `S` or in `Q_S(K)`. -/
theorem primeFactors_subset {S : Finset ℕ} (hS : PhiClosed S) {K n : ℕ}
    (hn : φ n = target S K) : n.primeFactors ⊆ S ∪ QK S K := by
  intro r hr
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hdvd : r - 1 ∣ target S K := by
    rw [← hn, ← Nat.totient_prime hrp]
    exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  by_cases hrS : r ∈ S
  · exact Finset.mem_union_left _ hrS
  · refine Finset.mem_union_right _ ?_
    have hle : r - 1 ≤ target S K := Nat.le_of_dvd (target_pos hS.prime K) hdvd
    simp only [QK, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hrp, hrS, hdvd⟩

/-- Under the barrier inequality, every prime of `S` divides every preimage of `a_K`. -/
theorem forced {S : Finset ℕ} (hS : PhiClosed S) {K : ℕ}
    (hK : ∀ p ∈ S, (∑ q ∈ QK S K, padicValNat p (q - 1)) + 1 < K) {n : ℕ}
    (hn : φ n = target S K) : ∀ p ∈ S, p ∣ n := by
  intro p hp
  by_contra hpn
  have hpp : p.Prime := hS.prime p hp
  have hpos := target_pos hS.prime K
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hn
    omega
  have hKp := hK p hp
  have hK0 : 0 < K := by omega
  have h1 := factorization_target hS.prime hK0 hp
  have h2 := factorization_totient_of_not_dvd hn0 hpp hpn
  rw [hn] at h2
  have hdisj : Disjoint S (QK S K) := by
    rw [Finset.disjoint_left]
    intro q hqS hqQ
    simp only [QK, Finset.mem_filter] at hqQ
    exact hqQ.2.2.1 hqS
  have h3 : ∑ r ∈ n.primeFactors, (r - 1).factorization p ≤
      ∑ r ∈ S ∪ QK S K, (r - 1).factorization p :=
    Finset.sum_le_sum_of_subset (primeFactors_subset hS hn)
  rw [Finset.sum_union hdisj] at h3
  have h4 : ∑ q ∈ QK S K, (q - 1).factorization p =
      ∑ q ∈ QK S K, padicValNat p (q - 1) :=
    Finset.sum_congr rfl fun q _ => (Nat.factorization_def _ hpp).trans Nat.padicValNat_def.symm
  omega

/-- The prime factors of the seed are the elements of `S`. -/
private theorem forcing_aux_primeFactors_seed {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K : ℕ}
    (hK : 0 < K) : (seed S K).primeFactors = S := by
  have hne : seed S K ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp (hS s hs)).mp (hp.dvd_of_dvd_pow hps)
    exact this ▸ hs
  · intro hp
    exact ⟨hS p hp, (dvd_pow_self p hK.ne').trans (Finset.dvd_prod_of_mem _ hp), hne⟩

/-- A preimage of `a_K` divisible by every prime of `S` is at least the seed. -/
theorem seed_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {K n : ℕ} (hn : φ n = target S K)
    (hdiv : ∀ p ∈ S, p ∣ n) : seed S K ≤ n := by
  have hpos := target_pos hS K
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hn
    omega
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · have : seed S 0 = 1 := by simp [seed]
    omega
  have hsub : S ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hS p hp, hdiv p hp, hn0⟩
  have e1 := Nat.totient_mul_prod_primeFactors n
  have e2 := Nat.totient_mul_prod_primeFactors (seed S K)
  rw [forcing_aux_primeFactors_seed hS hK0] at e2
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff (f := fun p => p - 1) hsub, hn] at e1
  change target S K * _ = _ at e2
  have hS' : 0 < ∏ p ∈ S, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (hS p hp).one_lt
  have hT' : 0 < ∏ r ∈ n.primeFactors \ S, (r - 1) :=
    Finset.prod_pos fun r hr =>
      Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).one_lt
  have hTle : ∏ r ∈ n.primeFactors \ S, (r - 1) ≤ ∏ r ∈ n.primeFactors \ S, r :=
    Finset.prod_le_prod fun r _ => Nat.sub_le r 1
  have e3 : n * ∏ r ∈ n.primeFactors \ S, (r - 1) = seed S K * ∏ r ∈ n.primeFactors \ S, r := by
    apply Nat.eq_of_mul_eq_mul_right hS'
    calc n * (∏ r ∈ n.primeFactors \ S, (r - 1)) * ∏ p ∈ S, (p - 1)
        = target S K * ((∏ r ∈ n.primeFactors \ S, r) * ∏ p ∈ S, p) := by rw [e1]; ring
      _ = (target S K * ∏ p ∈ S, p) * ∏ r ∈ n.primeFactors \ S, r := by ring
      _ = seed S K * (∏ r ∈ n.primeFactors \ S, r) * ∏ p ∈ S, (p - 1) := by rw [e2]; ring
  apply Nat.le_of_mul_le_mul_right _ hT'
  calc seed S K * ∏ r ∈ n.primeFactors \ S, (r - 1)
      ≤ seed S K * ∏ r ∈ n.primeFactors \ S, r := Nat.mul_le_mul_left _ hTle
    _ = n * ∏ r ∈ n.primeFactors \ S, (r - 1) := e3.symm

/-- **Barrier theorem**, unconditional form.  If `K - 1` exceeds `∑ q ∈ Q_S(K), v_p (q - 1)` for
every `p ∈ S`, then every preimage of `a_K` is divisible by every prime of `S`, the least
preimage of `a_K` is `∏ p ∈ S, p ^ K`, and `R a_K = ρ(S)`. -/
theorem barrier {S : Finset ℕ} (hS : PhiClosed S) {K : ℕ}
    (hK : ∀ p ∈ S, (∑ q ∈ QK S K, padicValNat p (q - 1)) + 1 < K) :
    (∀ n, φ n = target S K → ∀ p ∈ S, p ∣ n) ∧
      IsLeast {n | φ n = target S K} (seed S K) ∧ R (target S K) = rho S := by
  have hforced : ∀ n, φ n = target S K → ∀ p ∈ S, p ∣ n := fun n hn => forced hS hK hn
  have hleast : IsLeast {n | φ n = target S K} (seed S K) :=
    ⟨rfl, fun n hn => seed_le hS.prime hn (hforced n hn)⟩
  refine ⟨hforced, hleast, ?_⟩
  have hR : R (target S K) = (seed S K : ℚ) / (target S K : ℚ) := by
    unfold R
    rw [hleast.csInf_eq]
  rw [hR]
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp [seed, target, rho]
  · have hpK := hK p hp
    exact seed_div_target hS.prime (by omega)

/-- `Q_S(K)` is contained in `Q_S`. -/
private theorem barrier_aux_QK_subset {S : Finset ℕ} (hS : PhiClosed S) (hQ : (Q S).Finite)
    (K : ℕ) : QK S K ⊆ hQ.toFinset := by
  intro q hq
  rw [QK, Finset.mem_filter] at hq
  obtain ⟨-, hqp, hqS, hdvd⟩ := hq
  rw [Set.Finite.mem_toFinset]
  exact ⟨hqp, hqS, fun r hr hrq => prime_dvd_target hS hr (hrq.trans hdvd)⟩

/-- **Barrier theorem**, for finite `Q_S`. -/
theorem barrier_of_finite {S : Finset ℕ} (hS : PhiClosed S) (hQ : (Q S).Finite) {K : ℕ}
    (hK : ∀ p ∈ S, (∑ q ∈ hQ.toFinset, padicValNat p (q - 1)) + 1 < K) :
    (∀ n, φ n = target S K → ∀ p ∈ S, p ∣ n) ∧
      IsLeast {n | φ n = target S K} (seed S K) ∧ R (target S K) = rho S := by
  refine barrier hS fun p hp => lt_of_le_of_lt ?_ (hK p hp)
  exact Nat.add_le_add_right
    (Finset.sum_le_sum_of_subset (barrier_aux_QK_subset hS hQ K)) 1

/-- If `Q_S` is finite, the conclusion of the barrier theorem holds for all large `K`. -/
theorem barrier_eventually {S : Finset ℕ} (hS : PhiClosed S) (hQ : (Q S).Finite) :
    ∀ᶠ K in atTop, (∀ n, φ n = target S K → ∀ p ∈ S, p ∣ n) ∧
      IsLeast {n | φ n = target S K} (seed S K) ∧ R (target S K) = rho S := by
  rw [Filter.eventually_atTop]
  refine ⟨(∑ p ∈ S, ∑ q ∈ hQ.toFinset, padicValNat p (q - 1)) + 2, fun K hKge => ?_⟩
  refine barrier_of_finite hS hQ fun p hp => ?_
  have hle := Finset.single_le_sum
    (f := fun p => ∑ q ∈ hQ.toFinset, padicValNat p (q - 1)) (fun _ _ => Nat.zero_le _) hp
  omega

/-! ## The converse, with a gap -/

/-- A positive integer whose prime factors all lie in `T` is the product over `T` of its prime
powers. -/
private theorem competitor_aux_prod_pow {T : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hT : ∀ r : ℕ, r.Prime → r ∣ n → r ∈ T) (hTp : ∀ r ∈ T, r.Prime) :
    n = ∏ r ∈ T, r ^ padicValNat r n := by
  have hsub : n.factorization.support ⊆ T := by
    intro r hr
    rw [Nat.support_factorization] at hr
    exact hT r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun r _ => pow_zero r)]
  exact Finset.prod_congr rfl fun r hr => by
    rw [Nat.factorization_def n (hTp r hr), Nat.padicValNat_def]

/-- The exponent bookkeeping behind `totient_competitor`, for abstract exponents `c` and `v`. -/
private theorem competitor_aux_combine {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (c v : ℕ → ℕ)
    (hc : ∀ r ∈ S, c r ≤ c p) {A B : ℕ} (hA : A = ∏ r ∈ S, r ^ c r)
    (hB : B = ∏ r ∈ S.erase p, r ^ v r) :
    A * ∏ r ∈ S.erase p, (r ^ (c p + 1 - c r + v r - 1) * (r - 1)) =
      p ^ (c p + 1 - 1) * B * ∏ r ∈ S.erase p, (r ^ (c p + 1 - 1) * (r - 1)) := by
  subst hA hB
  rw [← Finset.mul_prod_erase S _ hp, Nat.add_sub_cancel, mul_assoc, mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hle := hc r (Finset.mem_of_mem_erase hr)
  have h₁ : c r + (c p + 1 - c r + v r - 1) = v r + c p := by omega
  rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add, h₁]

/-- The competitor is a preimage of `a_K` for `K = v_p (q - 1) + 1`. -/
theorem totient_competitor {S : Finset ℕ} (hS : PhiClosed S) {q p : ℕ} (hq : q ∈ Q S)
    (hp : p ∈ S) (hmax : ∀ r ∈ S, padicValNat r (q - 1) ≤ padicValNat p (q - 1)) :
    φ (competitor S q p) = target S (padicValNat p (q - 1) + 1) := by
  obtain ⟨hqp, hqS, hqsm⟩ := hq
  have hpp := hS.prime p hp
  have hq1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
  have hp1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
  have hE : ∀ r ∈ S.erase p, r.Prime := fun r hr => hS.prime r (Finset.mem_of_mem_erase hr)
  have h1 : q - 1 = ∏ r ∈ S, r ^ padicValNat r (q - 1) :=
    competitor_aux_prod_pow hq1 hqsm hS.prime
  have h2 : p - 1 = ∏ r ∈ S.erase p, r ^ padicValNat r (p - 1) := by
    refine competitor_aux_prod_pow hp1 (fun r hr hrd => ?_) hE
    refine Finset.mem_erase.2 ⟨?_, hS.closed p hp r hr hrd⟩
    rintro rfl
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp1) hrd
    omega
  have hcop : q.Coprime (∏ r ∈ S.erase p,
      r ^ (padicValNat p (q - 1) + 1 - padicValNat r (q - 1) + padicValNat r (p - 1))) := by
    refine Nat.Coprime.prod_right fun r hr => Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_primes hqp (hE r hr)]
    rintro rfl
    exact hqS (Finset.mem_of_mem_erase hr)
  have hpos : ∀ r ∈ S.erase p,
      0 < padicValNat p (q - 1) + 1 - padicValNat r (q - 1) + padicValNat r (p - 1) := by
    intro r hr
    have := hmax r (Finset.mem_of_mem_erase hr)
    omega
  rw [competitor, Nat.totient_mul hcop, Nat.totient_prime hqp, totient_prod_pow hE _ hpos,
    target_eq hS.prime (Nat.succ_pos _), ← Finset.mul_prod_erase S _ hp]
  exact competitor_aux_combine hp (fun r => padicValNat r (q - 1))
    (fun r => padicValNat r (p - 1)) hmax h1 h2

/-- The exponents of the competitor are positive. -/
private theorem ratio_aux_exp_ne_zero {S : Finset ℕ} {q p : ℕ}
    (hmax : ∀ r ∈ S, padicValNat r (q - 1) ≤ padicValNat p (q - 1)) {r : ℕ} (hr : r ∈ S) :
    padicValNat p (q - 1) + 1 - padicValNat r (q - 1) + padicValNat r (p - 1) ≠ 0 := by
  have := hmax r hr
  omega

/-- The prime factors of the competitor are `q` and the primes of `S` other than `p`. -/
theorem primeFactors_competitor {S : Finset ℕ} (hS : PhiClosed S) {q p : ℕ} (hq : q ∈ Q S)
    (hmax : ∀ r ∈ S, padicValNat r (q - 1) ≤ padicValNat p (q - 1)) :
    (competitor S q p).primeFactors = insert q (S.erase p) := by
  have hqp : q.Prime := hq.1
  have hprod : ∏ r ∈ S.erase p,
      r ^ (padicValNat p (q - 1) + 1 - padicValNat r (q - 1) + padicValNat r (p - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r hr =>
      pow_ne_zero _ (hS.prime r (Finset.mem_of_mem_erase hr)).ne_zero
  ext r
  unfold competitor
  rw [Nat.mem_primeFactors, Finset.mem_insert]
  constructor
  · rintro ⟨hr, hdvd, -⟩
    rcases hr.dvd_mul.1 hdvd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hqp).1 h)
    · obtain ⟨s, hs, hrs⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h
      have hsp : s.Prime := hS.prime s (Finset.mem_of_mem_erase hs)
      have hrs' : r = s := (Nat.prime_dvd_prime_iff_eq hr hsp).1 (hr.dvd_of_dvd_pow hrs)
      exact Or.inr (hrs' ▸ hs)
  · rintro (rfl | hr)
    · exact ⟨hqp, dvd_mul_right _ _, mul_ne_zero hqp.ne_zero hprod⟩
    · have hrS : r ∈ S := Finset.mem_of_mem_erase hr
      refine ⟨hS.prime r hrS, ?_, mul_ne_zero hqp.ne_zero hprod⟩
      have hdvd : r ^ (padicValNat p (q - 1) + 1 - padicValNat r (q - 1) +
          padicValNat r (p - 1)) ∣ ∏ s ∈ S.erase p,
          s ^ (padicValNat p (q - 1) + 1 - padicValNat s (q - 1) + padicValNat s (p - 1)) :=
        Finset.dvd_prod_of_mem (fun s => s ^ (padicValNat p (q - 1) + 1 -
          padicValNat s (q - 1) + padicValNat s (p - 1))) hr
      exact ((dvd_pow_self r (ratio_aux_exp_ne_zero hmax hrS)).trans hdvd).mul_left q

/-- The ratio of the competitor is at most `ρ(S) * (1 - 1 / max S) * (1 + 2 ^ (1 - K))`. -/
theorem competitor_ratio_le {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty) {q p : ℕ}
    (hq : q ∈ Q S) (hp : p ∈ S)
    (hmax : ∀ r ∈ S, padicValNat r (q - 1) ≤ padicValNat p (q - 1)) :
    (competitor S q p : ℚ) / (target S (padicValNat p (q - 1) + 1) : ℚ) ≤
      rho S * (1 - 1 / (S.max' hne : ℚ)) * (1 + 2 / 2 ^ (padicValNat p (q - 1) + 1)) := by
  have hqp : q.Prime := hq.1
  have hpp : p.Prime := hS.prime p hp
  have hfac := primeFactors_competitor hS hq hmax
  have hn0 : competitor S q p ≠ 0 := by
    intro h
    rw [h, Nat.primeFactors_zero] at hfac
    exact Finset.insert_ne_empty _ _ hfac.symm
  have hqS : q ∉ S.erase p := fun h => hq.2.1 (Finset.mem_of_mem_erase h)
  rw [← totient_competitor hS hq hp hmax, cast_div_totient hn0, hfac, Finset.prod_insert hqS]
  have hrho : rho S = (p : ℚ) / ((p : ℚ) - 1) * ∏ r ∈ S.erase p, (r : ℚ) / ((r : ℚ) - 1) :=
    (Finset.mul_prod_erase S (fun r : ℕ => (r : ℚ) / ((r : ℚ) - 1)) hp).symm
  have hP0 : 0 ≤ ∏ r ∈ S.erase p, (r : ℚ) / ((r : ℚ) - 1) := Finset.prod_nonneg fun r hr => by
    have hr1 : (1 : ℚ) ≤ r := by
      exact_mod_cast (hS.prime r (Finset.mem_of_mem_erase hr)).one_le
    exact div_nonneg (by linarith) (by linarith)
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hpp.one_lt
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hqp.one_lt
  have hrho0 : 0 ≤ rho S := by
    rw [hrho]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hP0
  have hPeq : rho S * (1 - 1 / (p : ℚ)) = ∏ r ∈ S.erase p, (r : ℚ) / ((r : ℚ) - 1) := by
    have h1 : (p : ℚ) ≠ 0 := by linarith
    have h2 : (p : ℚ) - 1 ≠ 0 := by linarith
    rw [hrho]
    field_simp
  have hmaxle : (p : ℚ) ≤ (S.max' hne : ℚ) := by exact_mod_cast Finset.le_max' S p hp
  have h1 : ∏ r ∈ S.erase p, (r : ℚ) / ((r : ℚ) - 1) ≤
      rho S * (1 - 1 / (S.max' hne : ℚ)) := by
    rw [← hPeq]
    refine mul_le_mul_of_nonneg_left ?_ hrho0
    have : 1 / (S.max' hne : ℚ) ≤ 1 / (p : ℚ) :=
      one_div_le_one_div_of_le (by linarith) hmaxle
    linarith
  have hpow : (2 : ℚ) ^ padicValNat p (q - 1) ≤ (q : ℚ) - 1 := by
    have hdvd : p ^ padicValNat p (q - 1) ∣ q - 1 := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (q - 1)
    have hle : p ^ padicValNat p (q - 1) ≤ q - 1 :=
      Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hdvd
    have h2 : 2 ^ padicValNat p (q - 1) ≤ p ^ padicValNat p (q - 1) :=
      Nat.pow_le_pow_left hpp.two_le _
    have h3 : ((2 ^ padicValNat p (q - 1) : ℕ) : ℚ) ≤ ((q - 1 : ℕ) : ℚ) := by
      exact_mod_cast h2.trans hle
    rw [Nat.cast_sub hqp.one_le] at h3
    simpa using h3
  have h2 : (q : ℚ) / ((q : ℚ) - 1) ≤ 1 + 2 / 2 ^ (padicValNat p (q - 1) + 1) := by
    have hpos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have h2pos : (0 : ℚ) < 2 ^ padicValNat p (q - 1) := by positivity
    have h2eq : (2 : ℚ) / 2 ^ (padicValNat p (q - 1) + 1) = 1 / 2 ^ padicValNat p (q - 1) := by
      rw [pow_succ]
      field_simp
    have h3 : 1 ≤ ((q : ℚ) - 1) / 2 ^ padicValNat p (q - 1) := by
      rw [le_div_iff₀ h2pos]
      linarith
    rw [div_le_iff₀ hpos, h2eq]
    calc (q : ℚ) = ((q : ℚ) - 1) + 1 := by ring
      _ ≤ ((q : ℚ) - 1) + ((q : ℚ) - 1) / 2 ^ padicValNat p (q - 1) := by linarith
      _ = (1 + 1 / 2 ^ padicValNat p (q - 1)) * ((q : ℚ) - 1) := by ring
  calc (q : ℚ) / ((q : ℚ) - 1) * ∏ r ∈ S.erase p, (r : ℚ) / ((r : ℚ) - 1)
      ≤ (1 + 2 / 2 ^ (padicValNat p (q - 1) + 1)) * (rho S * (1 - 1 / (S.max' hne : ℚ))) :=
        mul_le_mul h2 h1 hP0 (by positivity)
    _ = rho S * (1 - 1 / (S.max' hne : ℚ)) * (1 + 2 / 2 ^ (padicValNat p (q - 1) + 1)) := by
        ring

/-- If `Q_S` is infinite, the largest exponent in `q - 1` is unbounded over `q ∈ Q_S`. -/
theorem exists_large_valuation {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty)
    (hQ : (Q S).Infinite) (M : ℕ) :
    ∃ q ∈ Q S, ∃ p ∈ S, (∀ r ∈ S, padicValNat r (q - 1) ≤ padicValNat p (q - 1)) ∧
      M ≤ padicValNat p (q - 1) := by
  obtain ⟨q, hq, hqgt⟩ := hQ.exists_gt ((∏ r ∈ S, r) ^ M + 1)
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun r => padicValNat r (q - 1)) hne
  refine ⟨q, hq, p, hp, hmax, ?_⟩
  by_contra hlt
  have hq1 : q - 1 ≠ 0 := by omega
  have hfac : (∏ r ∈ S, r ^ padicValNat r (q - 1)) = q - 1 := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hq1]
    rw [Finsupp.prod_of_support_subset (s := S)]
    · exact Finset.prod_congr rfl fun r hr => by
        rw [Nat.factorization_def _ (hS.prime r hr), Nat.padicValNat_def]
    · intro r hr
      rw [Nat.support_factorization] at hr
      exact hq.2.2 r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    · intro r _
      exact pow_zero r
  have hle : (∏ r ∈ S, r ^ padicValNat r (q - 1)) ≤ (∏ r ∈ S, r) ^ M := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr => ?_
    exact Nat.pow_le_pow_right (hS.prime r hr).pos (by have := hmax r hr; omega)
  omega

/-- **Converse, with a gap.**  If `Q_S` is infinite, then for infinitely many `K`,
`R a_K ≤ ρ(S) * (1 - 1 / max S) * (1 + 2 ^ (1 - K))`. -/
theorem converse_gap {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty)
    (hQ : (Q S).Infinite) :
    ∃ᶠ K in atTop,
      R (target S K) ≤ rho S * (1 - 1 / (S.max' hne : ℚ)) * (1 + 2 / 2 ^ K) := by
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨q, hq, p, hp, hmax, hM⟩ := exists_large_valuation hS hne hQ M
  exact ⟨padicValNat p (q - 1) + 1, by omega,
    (R_le_of_totient_eq (totient_competitor hS hq hp hmax)).trans
      (competitor_ratio_le hS hne hq hp hmax)⟩

/-! ## The dichotomy -/

/-- `ρ(S)` is positive. -/
private theorem dichotomy_aux_rho_pos {S : Finset ℕ} (hS : PhiClosed S) : 0 < rho S := by
  unfold rho
  refine Finset.prod_pos fun p hp => ?_
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (hS.prime p hp).two_le
  exact div_pos (by linarith) (by linarith)

/-- If `A < c`, then `A * (1 + 2 ^ (1 - K)) < c` for all large `K`. -/
private theorem dichotomy_aux_eventually_lt {A c : ℚ} (hc : A < c) :
    ∀ᶠ K : ℕ in atTop, A * (1 + 2 / 2 ^ K) < c := by
  have h0 : Tendsto (fun K : ℕ => (2 : ℚ) / 2 ^ K) atTop (nhds 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℚ) < 2)).const_div_atTop 2
  have h1 : Tendsto (fun K : ℕ => A * (1 + 2 / (2 : ℚ) ^ K)) atTop (nhds (A * (1 + 0))) :=
    (h0.const_add 1).const_mul A
  rw [add_zero, mul_one] at h1
  exact h1.eventually_lt_const hc

/-- For `c` strictly between `ρ(S) * (1 - 1 / max S)` and `ρ(S)`: `Q_S` is finite exactly when
`R a_K > c` for all large `K`. -/
theorem finite_iff_eventually_gt {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty) {c : ℚ}
    (hc₁ : rho S * (1 - 1 / (S.max' hne : ℚ)) < c) (hc₂ : c < rho S) :
    (Q S).Finite ↔ ∀ᶠ K in atTop, c < R (target S K) := by
  constructor
  · intro hQ
    filter_upwards [barrier_eventually hS hQ] with K hK
    rw [hK.2.2]
    exact hc₂
  · intro h
    by_contra hQ
    have hf := (converse_gap hS hne hQ).and_eventually (dichotomy_aux_eventually_lt hc₁)
    have hf' : ∃ᶠ K in atTop, R (target S K) < c := hf.mono fun K hK => hK.1.trans_lt hK.2
    exact hf' (h.mono fun K hK => not_lt.mpr hK.le)

/-- `Q_S` is infinite exactly when `R a_K ≤ c` for infinitely many `K`. -/
theorem infinite_iff_frequently_le {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty) {c : ℚ}
    (hc₁ : rho S * (1 - 1 / (S.max' hne : ℚ)) < c) (hc₂ : c < rho S) :
    (Q S).Infinite ↔ ∃ᶠ K in atTop, R (target S K) ≤ c := by
  rw [Set.Infinite, finite_iff_eventually_gt hS hne hc₁ hc₂, Filter.not_eventually]
  simp only [not_lt]

/-- `Q_S` is finite exactly when `R a_K = ρ(S)` for all large `K`. -/
theorem finite_iff_eventually_eq {S : Finset ℕ} (hS : PhiClosed S) (hne : S.Nonempty) :
    (Q S).Finite ↔ ∀ᶠ K in atTop, R (target S K) = rho S := by
  constructor
  · intro hQ
    exact (barrier_eventually hS hQ).mono fun K hK => hK.2.2
  · intro h
    have hrho := dichotomy_aux_rho_pos hS
    have hmax : (2 : ℚ) ≤ (S.max' hne : ℚ) := by
      exact_mod_cast (hS.prime _ (S.max'_mem hne)).two_le
    have hinv : (0 : ℚ) < 1 / (S.max' hne : ℚ) := one_div_pos.mpr (by linarith)
    have hA : rho S * (1 - 1 / (S.max' hne : ℚ)) < rho S := by nlinarith
    obtain ⟨c, hc₁, hc₂⟩ := exists_between hA
    exact (finite_iff_eventually_gt hS hne hc₁ hc₂).mpr (h.mono fun K hK => hK ▸ hc₂)

/-! ## The instance `S = {2, 3, 5, 7}` -/

/-- For `p ∈ {2, 3, 5, 7}`, every prime factor of `p - 1` lies in `{2, 3, 5, 7}`. -/
theorem phiClosed_2357 : PhiClosed {2, 3, 5, 7} := by
  constructor
  · intro p hp
    have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by simpa using hp
    rcases hp' with rfl | rfl | rfl | rfl <;> norm_num
  · intro p hp r hr hd
    have hp' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by simpa using hp
    have hr6 : r ≤ 6 := by
      rcases hp' with rfl | rfl | rfl | rfl <;>
        exact (Nat.le_of_dvd (by norm_num) hd).trans (by norm_num)
    interval_cases r
    · norm_num at hr
    · norm_num at hr
    · simp
    · simp
    · norm_num at hr
    · rcases hp' with rfl | rfl | rfl | rfl <;> omega
    · norm_num at hr

/-- The instance `S = {2, 3, 5, 7}` with threshold `4`: infinitely many primes `q` have `q - 1`
`7`-smooth exactly when `R (φ (210 ^ K)) ≤ 4` for infinitely many `K`. -/
theorem infinite_Q_2357_iff :
    (Q {2, 3, 5, 7}).Infinite ↔ ∃ᶠ K in atTop, R (φ (210 ^ K)) ≤ 4 := by
  have hne : ({2, 3, 5, 7} : Finset ℕ).Nonempty := ⟨2, by simp⟩
  have hmax : ({2, 3, 5, 7} : Finset ℕ).max' hne = 7 := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_) (Finset.le_max' _ _ (by simp))
    have hy' : y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 7 := by simpa using hy
    omega
  have hrho : rho {2, 3, 5, 7} = 35 / 8 := by
    simp [rho]
    norm_num
  have htarget : ∀ K, target {2, 3, 5, 7} K = φ (210 ^ K) := by
    intro K
    have hprod : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p = 210 := by decide
    rw [target, seed, Finset.prod_pow, hprod]
  have h := infinite_iff_frequently_le phiClosed_2357 hne (c := 4)
    (by rw [hrho, hmax]; norm_num) (by rw [hrho]; norm_num)
  simpa only [htarget] using h

/-! ## The instance `S = {2}`, `K = 33`: a case where the barrier hypothesis holds -/

/-- `{2}` is `φ`-closed. -/
theorem phiClosed_two : PhiClosed {2} := by
  constructor
  · intro p hp
    obtain rfl : p = 2 := by simpa using hp
    exact Nat.prime_two
  · intro p hp r hr hd
    obtain rfl : p = 2 := by simpa using hp
    have h1 : r = 1 := by simpa using hd
    exact absurd h1 hr.ne_one

private theorem instance_aux_target_two : target {2} 33 = 2 ^ 32 := by
  rw [target, seed, Finset.prod_singleton, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
  norm_num

/-- The primes `q ≠ 2` with `q - 1 ∣ 2 ^ 32` are among the five Fermat primes
`3, 5, 17, 257, 65537`. -/
theorem QK_two_subset : QK {2} 33 ⊆ {3, 5, 17, 257, 65537} := by
  intro q hq
  rw [QK, mem_filter, instance_aux_target_two] at hq
  obtain ⟨-, hprime, hne, hdvd⟩ := hq
  obtain ⟨j, hj, hqj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hq' : q = 2 ^ j + 1 := (Nat.sub_eq_iff_eq_add hprime.pos).1 hqj
  subst hq'
  interval_cases j <;> first
    | (norm_num at hprime; done)
    | (simp; done)
    | (simp at hne)

/-- The hypothesis of `barrier` holds for `S = {2}` and `K = 33`, because
`1 + 2 + 4 + 8 + 16 = 31 < 32`. -/
theorem barrier_hyp_two :
    ∀ p ∈ ({2} : Finset ℕ), (∑ q ∈ QK {2} 33, padicValNat p (q - 1)) + 1 < 33 := by
  intro p hp
  obtain rfl : p = 2 := by simpa using hp
  have e1 : (3 : ℕ) - 1 = 2 ^ 1 := by norm_num
  have e2 : (5 : ℕ) - 1 = 2 ^ 2 := by norm_num
  have e4 : (17 : ℕ) - 1 = 2 ^ 4 := by norm_num
  have e8 : (257 : ℕ) - 1 = 2 ^ 8 := by norm_num
  have e16 : (65537 : ℕ) - 1 = 2 ^ 16 := by norm_num
  have hsum : ∑ q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), padicValNat 2 (q - 1) = 31 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      e1, e2, e4, e8, e16]
    simp only [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
    norm_num
  calc (∑ q ∈ QK {2} 33, padicValNat 2 (q - 1)) + 1
      ≤ (∑ q ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), padicValNat 2 (q - 1)) + 1 :=
        Nat.add_le_add_right (Finset.sum_le_sum_of_subset QK_two_subset) 1
    _ < 33 := by rw [hsum]; norm_num

/-- A case where `barrier` applies.  Every `n` with `φ n = 2 ^ 32` is even, the least such `n` is
`2 ^ 33`, and `R (2 ^ 32) = 2 = ρ({2})`. -/
theorem barrier_two_33 :
    (∀ n, φ n = 2 ^ 32 → 2 ∣ n) ∧ IsLeast {n | φ n = 2 ^ 32} (2 ^ 33) ∧ R (2 ^ 32) = 2 := by
  have h := barrier phiClosed_two barrier_hyp_two
  have hseed : seed {2} 33 = 2 ^ 33 := by rw [seed, Finset.prod_singleton]
  have hrho : rho {2} = 2 := by rw [rho, Finset.prod_singleton]; norm_num
  rw [instance_aux_target_two, hseed, hrho] at h
  exact ⟨fun n hn => h.1 n hn 2 (by simp), h.2.1, h.2.2⟩

end Erdos51
