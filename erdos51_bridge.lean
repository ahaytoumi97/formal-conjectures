import Mathlib

/-!
# Erdős Problem 51: merges and merge-free numbers

For a totient `a`, let `n_a` be the least `n` with `φ n = a`, and `R a = n_a / a`.
[Erdős Problem 51](https://www.erdosproblems.com/51) asks whether `R` is unbounded.

Write `n = u * ∏ g ∈ B, g` with pairwise coprime factors. A *merge* deletes each block `g` and
inserts the prime `q = φ g * s g + 1`. The factor `s g` is taken out of the kept part
(*absorption*): the kept part becomes `v` with `v * ∏ s g = u` and the same prime factors as
`u`. Then the totient does not change. A block may be prime only if it absorbs a factor
`s g ≥ 2`. With `s = 1` and `v = u` this is the *pure* merge `q = φ g + 1`. A number is
*merge-free* if no merge with at least one block applies to it.

## Main results

* `totient_merge`, `ratio_merge`: a merge preserves the totient, and the ratio of the merged
  number is `ratio u * ∏ g ∈ B, (1 + 1 / (φ g * s g))`.
* `IsMerge.lt`: a merge with at least one block makes the number smaller.
* `IsMerge.pure_of_squarefree`: for squarefree `n` every merge is pure.
* `ratio_merge_le`: for odd blocks that are not prime, the new primes cost at most a factor
  `5 / 3`.
* `IsMerge.exists_single`, `mergeFree_iff_single`, `mergeFree_iff`: for odd `n`, one block
  suffices, and `n` is merge-free exactly when every candidate `φ g * t + 1` is composite or
  divides `n`.
* `not_mergeFree_5145`: a prime block can be merged if it absorbs a factor.
* `exists_mergeFree`: repeated merging turns every odd `n` into a merge-free odd `m ≤ n`
  with `φ m = φ n`.
* `mergeFree_of_isLeast`: the odd part of a least preimage is merge-free.
* `bridge`, `bridge_odd`, `bridge_squarefree`: if every odd merge-free number has ratio at
  most `C` (`MergeFreeHyp C`), then `R a ≤ 2 * C` for every totient `a`, and `R (φ n) ≤ C`
  when `n` is odd. The squarefree form needs the hypothesis only for squarefree numbers.
* `not_erdos51_of_mergeFreeHyp`: under `MergeFreeHyp C`, the statement `erdos_51` of Formal
  Conjectures is false.
* `infinite_smooth_shifted_primes`: under `MergeFreeHyp C`, every finite set `P` of odd primes
  with `ratio (∏ P) > C` gives infinitely many primes `q` such that each prime factor of
  `q - 1` is at most an element of `P`.
* `no_merge_of_card_le_four`: for two, three or four primes `d ≡ 88 (mod 595)`, the number
  `1 + ∏ (d - 1)` is composite.
* `compositeCert`, `not_prime_of_compositeCert`: a certificate of compositeness is a factor
  or the Fermat witness `2`.
* `mergeFree_prod_of_strongly`: if `1 + ∏ d ∈ G, (d - 1)` is composite for every `G ⊆ D` with
  at least two elements, then `∏ D` is merge-free.
* `mergeFree_prod_recordSet`, `ratio_recordSet_le`, `lt_of_mergeFreeHypSquarefree`: for the set
  `D*` of ten primes, `∏ D*` is merge-free, so `MergeFreeHypSquarefree C` needs
  `C ≥ ratio (∏ D*) > 2.0449755`.
* `not_prime_totient_add_one_of_unitary`, `no_pure_merge_pow300`: for
  `n = ∏ p ∈ {3, 5, …, 19}, p ^ 300`, every `φ g + 1` with `g > 1` a unitary divisor of `n` is
  composite, so `n` has no pure merge.
* `ratio_lt_of_totient_eq`: a prime `d ≥ 3` has a smaller ratio than every other number with
  totient `d - 1`.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. The kernel checks the `1140` compositeness certificates by `decide +kernel`, which
adds no axiom.
-/

open Finset Filter
open scoped Nat

namespace Erdos51Bridge

/-! ## Definitions -/

/-- `R a = n_a / a`, where `n_a` is the least `n` with `φ n = a`. If `a` is not a totient,
then `R a = 0`. -/
noncomputable def R (a : ℕ) : ℝ := ((sInf {n : ℕ | φ n = a} : ℕ) : ℝ) / (a : ℝ)

/-- The ratio `n / φ n`. -/
noncomputable def ratio (n : ℕ) : ℝ := (n : ℝ) / (φ n : ℝ)

/-- Any preimage bounds `R` from above. -/
theorem R_totient_le_ratio (n : ℕ) : R (φ n) ≤ ratio n := by
  unfold R ratio
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.sInf_le (show n ∈ {m : ℕ | φ m = φ n} from rfl)

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The ratio is multiplicative on coprime factors. -/
theorem ratio_mul {a b : ℕ} (h : Nat.Coprime a b) : ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [Nat.totient_mul h]
  push_cast
  rw [div_mul_div_comm]

/-- The totient of a product of pairwise coprime factors. -/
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

/-- The ratio of a product of pairwise coprime factors. -/
theorem ratio_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j)) :
    ratio (∏ i ∈ s, f i) = ∏ i ∈ s, ratio (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ratio]
  | insert a s has ih =>
    have h' : (s : Set ι).Pairwise fun i j => Nat.Coprime (f i) (f j) :=
      Set.Pairwise.mono (Finset.coe_subset.2 (Finset.subset_insert a s)) h
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun j hj =>
        h (by simp) (by simp [hj]) (by rintro rfl; exact has hj)
    rw [prod_insert has, prod_insert has, ratio_mul hcop, ih h']

/-- Two numbers with the same prime factors satisfy `v * φ u = u * φ v`. -/
theorem totient_cross {u v : ℕ} (h : v.primeFactors = u.primeFactors) :
    v * φ u = u * φ v := by
  have hP : 0 < ∏ p ∈ u.primeFactors, p := prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  apply Nat.eq_of_mul_eq_mul_right hP
  have hu := Nat.totient_mul_prod_primeFactors u
  have hv := Nat.totient_mul_prod_primeFactors v
  rw [h] at hv
  calc v * φ u * ∏ p ∈ u.primeFactors, p = v * (u * ∏ p ∈ u.primeFactors, (p - 1)) := by
        rw [mul_assoc, hu]
    _ = u * (v * ∏ p ∈ u.primeFactors, (p - 1)) := by ring
    _ = u * φ v * ∏ p ∈ u.primeFactors, p := by rw [← hv, mul_assoc]

/-- The ratio of a positive number depends only on its prime factors. -/
theorem ratio_eq_of_primeFactors_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : v.primeFactors = u.primeFactors) : ratio v = ratio u := by
  have hφu : (0 : ℝ) < φ u := by exact_mod_cast Nat.totient_pos.2 hu
  have hφv : (0 : ℝ) < φ v := by exact_mod_cast Nat.totient_pos.2 hv
  have hc : (v : ℝ) * φ u = u * φ v := by exact_mod_cast totient_cross h
  unfold ratio
  rw [div_eq_div_iff hφv.ne' hφu.ne']
  exact hc

/-- A prime factor `r` of `φ m` is at most some prime factor of `m`. -/
theorem exists_le_of_prime_dvd_totient {r m : ℕ} (hr : r.Prime) (hm : m ≠ 0) (h : r ∣ φ m) :
    ∃ p ∈ m.primeFactors, r ≤ p := by
  have h1 : r ∣ m * ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact Dvd.dvd.mul_right h _
  rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | h2
  · exact ⟨r, Nat.mem_primeFactors.2 ⟨hr, h2, hm⟩, le_rfl⟩
  · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h2
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact ⟨p, hp, (Nat.le_of_dvd (by omega) hrp).trans (Nat.sub_le p 1)⟩

/-! ## Merge systems -/

/-- A merge system. The number `u * ∏ g ∈ B, g` becomes `v * ∏ g ∈ B, (φ g * s g + 1)`.
The kept part `u` and the blocks `g ∈ B` are pairwise coprime. Each `φ g * s g + 1` is a prime
that does not divide `v`, and these primes are distinct. The factors `s g` are absorbed from the
kept part: `v * ∏ s g = u`, and `v` has the same prime factors as `u`. Blocks are greater than
`1`, and a prime block absorbs a factor `s g ≥ 2`, so that a merge never replaces a prime by
itself. -/
structure IsMerge (u v : ℕ) (B : Finset ℕ) (s : ℕ → ℕ) : Prop where
  pos : 0 < u
  one_lt : ∀ g ∈ B, 1 < g
  prime_block : ∀ g ∈ B, g.Prime → 2 ≤ s g
  coprime_u : ∀ g ∈ B, Nat.Coprime u g
  pairwise : (B : Set ℕ).Pairwise Nat.Coprime
  prime_q : ∀ g ∈ B, (φ g * s g + 1).Prime
  injOn_q : Set.InjOn (fun g => φ g * s g + 1) B
  q_not_dvd : ∀ g ∈ B, ¬ (φ g * s g + 1) ∣ v
  absorb : v * ∏ g ∈ B, s g = u
  support : v.primeFactors = u.primeFactors

namespace IsMerge

variable {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ}

theorem v_pos (hM : IsMerge u v B s) : 0 < v := by
  rcases Nat.eq_zero_or_pos v with h | h
  · have := hM.absorb
    rw [h, zero_mul] at this
    exact absurd this.symm hM.pos.ne'
  · exact h

theorem s_pos (hM : IsMerge u v B s) {g : ℕ} (hg : g ∈ B) : 0 < s g := by
  rcases Nat.eq_zero_or_pos (s g) with h | h
  · have := hM.prime_q g hg
    rw [h, mul_zero, zero_add] at this
    exact absurd this Nat.not_prime_one
  · exact h

theorem totient_pos (hM : IsMerge u v B s) {g : ℕ} (hg : g ∈ B) : 0 < φ g :=
  Nat.totient_pos.2 (by have := hM.one_lt g hg; omega)

theorem coprime_q_v (hM : IsMerge u v B s) {g : ℕ} (hg : g ∈ B) :
    Nat.Coprime (φ g * s g + 1) v :=
  (Nat.Prime.coprime_iff_not_dvd (hM.prime_q g hg)).2 (hM.q_not_dvd g hg)

theorem pairwise_q (hM : IsMerge u v B s) :
    (B : Set ℕ).Pairwise fun g g' => Nat.Coprime (φ g * s g + 1) (φ g' * s g' + 1) := by
  intro g hg g' hg' hne
  refine (Nat.coprime_primes (hM.prime_q g hg) (hM.prime_q g' hg')).2 ?_
  exact fun h => hne (hM.injOn_q hg hg' h)

/-- Absorption scales the totient of the kept part: `φ u = φ v * ∏ s g`. -/
theorem totient_eq (hM : IsMerge u v B s) : φ u = φ v * ∏ g ∈ B, s g := by
  have hc : v * φ u = u * φ v := totient_cross hM.support
  have : v * φ u = v * (φ v * ∏ g ∈ B, s g) := by
    calc v * φ u = u * φ v := hc
      _ = v * (∏ g ∈ B, s g) * φ v := by rw [hM.absorb]
      _ = v * (φ v * ∏ g ∈ B, s g) := by ring
  exact Nat.eq_of_mul_eq_mul_left hM.v_pos this

/-- **For squarefree `u` every merge is pure:** nothing can be absorbed, so `v = u` and
`s g = 1` for every block. -/
theorem pure_of_squarefree (hM : IsMerge u v B s) (hu : Squarefree u) :
    v = u ∧ ∀ g ∈ B, s g = 1 := by
  have hS : ∏ g ∈ B, s g = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hpS
    have hpu : p ∣ u := hpS.trans (Dvd.intro_left _ hM.absorb)
    have hpv : p ∣ v := by
      have : p ∈ v.primeFactors := by
        rw [hM.support]
        exact Nat.mem_primeFactors.2 ⟨hp, hpu, hM.pos.ne'⟩
      exact Nat.dvd_of_mem_primeFactors this
    have h2 : p * p ∣ u := by
      rw [← hM.absorb]
      exact Nat.mul_dvd_mul hpv hpS
    exact (Nat.squarefree_iff_prime_squarefree.1 hu) p hp h2
  refine ⟨by simpa [hS] using hM.absorb, fun g hg => Nat.dvd_one.1 ?_⟩
  rw [← hS]
  exact Finset.dvd_prod_of_mem s hg

/-- **A merge with at least one block makes the number smaller.** For a block `g`,
`φ g * s g + 1 < g * s g`: if `g` is not prime then `φ g + 2 ≤ g`, and if `g` is prime then
`φ g = g - 1` and `s g ≥ 2`. -/
theorem lt (hM : IsMerge u v B s) (hB : B.Nonempty) :
    v * ∏ g ∈ B, (φ g * s g + 1) < u * ∏ g ∈ B, g := by
  have hlt : ∏ g ∈ B, (φ g * s g + 1) < ∏ g ∈ B, (s g * g) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun g _ => Nat.succ_pos _) (fun g hg => ?_) hB
    have hs := hM.s_pos hg
    by_cases hgp : g.Prime
    · have h2 := hM.prime_block g hg hgp
      have hg2 := hgp.two_le
      rw [Nat.totient_prime hgp]
      have h3 : (g - 1) * s g + s g = s g * g := by
        rw [mul_comm (s g) g]
        calc (g - 1) * s g + s g = (g - 1 + 1) * s g := by ring
          _ = g * s g := by rw [Nat.sub_add_cancel (by omega)]
      omega
    · have h1 : φ g < g := Nat.totient_lt g (hM.one_lt g hg)
      have h2 : φ g ≠ g - 1 := fun h =>
        hgp ((Nat.totient_eq_iff_prime (by have := hM.one_lt g hg; omega)).1 h)
      have h3 : φ g + 2 ≤ g := by omega
      nlinarith
  calc v * ∏ g ∈ B, (φ g * s g + 1) < v * ∏ g ∈ B, (s g * g) :=
        Nat.mul_lt_mul_of_pos_left hlt hM.v_pos
    _ = u * ∏ g ∈ B, g := by rw [Finset.prod_mul_distrib, ← mul_assoc, hM.absorb]

/-- Merging an odd number gives an odd number. -/
theorem odd_merged (hM : IsMerge u v B s) (hn : Odd (u * ∏ g ∈ B, g)) :
    Odd (v * ∏ g ∈ B, (φ g * s g + 1)) := by
  have hgodd : ∀ g ∈ B, Odd g := fun g hg =>
    hn.of_dvd_nat (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hg) u)
  have huodd : Odd u := hn.of_dvd_nat (Dvd.intro _ rfl)
  have hvodd : Odd v := huodd.of_dvd_nat (Dvd.intro _ hM.absorb)
  rw [← Nat.coprime_two_left]
  refine Nat.Coprime.mul_right (Nat.coprime_two_left.2 hvodd) ?_
  refine Nat.Coprime.prod_right fun g hg => Nat.coprime_two_left.2 ?_
  have h3 : 2 < g := by
    have := hM.one_lt g hg
    obtain ⟨j, hj⟩ := hgodd g hg
    omega
  exact ((Nat.totient_even h3).mul_right _).add_one

/-- Merging a squarefree number gives a squarefree number. -/
theorem squarefree_merged (hM : IsMerge u v B s) (hn : Squarefree (u * ∏ g ∈ B, g)) :
    Squarefree (v * ∏ g ∈ B, (φ g * s g + 1)) := by
  have hv : Squarefree v :=
    hn.squarefree_of_dvd ((Dvd.intro _ hM.absorb).trans (Dvd.intro _ rfl))
  have hq : Squarefree (∏ g ∈ B, (φ g * s g + 1)) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun g hg g' hg' hne => Nat.coprime_iff_isRelPrime.1 (hM.pairwise_q hg hg' hne))
      (fun g hg => (hM.prime_q g hg).prime.squarefree)
  exact Nat.squarefree_mul_iff.2
    ⟨Nat.Coprime.prod_right fun g hg => (hM.coprime_q_v hg).symm, hv, hq⟩

/-- A prime divides `v` exactly when it divides `u`. -/
theorem prime_dvd_v_iff (hM : IsMerge u v B s) {p : ℕ} (hp : p.Prime) : p ∣ v ↔ p ∣ u := by
  constructor
  · intro h
    have : p ∈ u.primeFactors := by
      rw [← hM.support]
      exact Nat.mem_primeFactors.2 ⟨hp, h, hM.v_pos.ne'⟩
    exact Nat.dvd_of_mem_primeFactors this
  · intro h
    have : p ∈ v.primeFactors := by
      rw [hM.support]
      exact Nat.mem_primeFactors.2 ⟨hp, h, hM.pos.ne'⟩
    exact Nat.dvd_of_mem_primeFactors this

/-- Each absorbed factor divides the kept part. -/
theorem s_dvd (hM : IsMerge u v B s) {g : ℕ} (hg : g ∈ B) : s g ∣ u :=
  (Finset.dvd_prod_of_mem s hg).trans (Dvd.intro_left _ hM.absorb)

end IsMerge

/-- **Merges preserve the totient.** -/
theorem totient_merge {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s) :
    φ (v * ∏ g ∈ B, (φ g * s g + 1)) = φ (u * ∏ g ∈ B, g) := by
  have h1 : Nat.Coprime v (∏ g ∈ B, (φ g * s g + 1)) :=
    Nat.Coprime.prod_right fun g hg => (hM.coprime_q_v hg).symm
  have h2 : Nat.Coprime u (∏ g ∈ B, g) := Nat.Coprime.prod_right fun g hg => hM.coprime_u g hg
  rw [Nat.totient_mul h1, Nat.totient_mul h2,
    totient_prod B (fun g => φ g * s g + 1) hM.pairwise_q,
    totient_prod B (fun g => g) hM.pairwise, hM.totient_eq]
  have : ∏ g ∈ B, φ (φ g * s g + 1) = ∏ g ∈ B, (φ g * s g) :=
    Finset.prod_congr rfl fun g hg => by
      rw [Nat.totient_prime (hM.prime_q g hg), Nat.add_sub_cancel]
  rw [this, Finset.prod_mul_distrib]
  ring

/-- **The ratio of a merged number.** -/
theorem ratio_merge {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s) :
    ratio (v * ∏ g ∈ B, (φ g * s g + 1)) =
      ratio u * ∏ g ∈ B, (1 + 1 / ((φ g * s g : ℕ) : ℝ)) := by
  have h1 : Nat.Coprime v (∏ g ∈ B, (φ g * s g + 1)) :=
    Nat.Coprime.prod_right fun g hg => (hM.coprime_q_v hg).symm
  rw [ratio_mul h1, ratio_prod B (fun g => φ g * s g + 1) hM.pairwise_q,
    ratio_eq_of_primeFactors_eq hM.pos hM.v_pos hM.support]
  congr 1
  refine Finset.prod_congr rfl fun g hg => ?_
  have hx : (0 : ℝ) < ((φ g * s g : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (hM.totient_pos hg) (hM.s_pos hg)
  unfold ratio
  rw [Nat.totient_prime (hM.prime_q g hg), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    add_div, div_self hx.ne']

/-! ## The new primes cost at most `exp (1 / 2)` -/

/-- A number `g > 1` that is not prime has `φ g ≥ (p - 1) ^ 2`, where `p` is its least prime
factor. -/
theorem sq_minFac_sub_one_le_totient {g : ℕ} (hg : 1 < g) (hnp : ¬ g.Prime) :
    (g.minFac - 1) ^ 2 ≤ φ g := by
  have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : g.minFac ∣ g := Nat.minFac_dvd g
  set g' := g / g.minFac with hg'
  have hgg : g = g.minFac * g' := (Nat.mul_div_cancel' hpd).symm
  have hg'1 : 1 < g' := by
    rcases Nat.lt_or_ge 1 g' with h | h
    · exact h
    · interval_cases g'
      · rw [hgg, mul_zero] at hg; omega
      · rw [hgg, mul_one] at hnp; exact absurd hp hnp
  have hr : g'.minFac.Prime := Nat.minFac_prime (by omega)
  have hrd : g'.minFac ∣ g := (Nat.minFac_dvd g').trans (Dvd.intro_left _ hgg.symm)
  have hpr : g.minFac ≤ g'.minFac := Nat.minFac_le_of_dvd hr.two_le hrd
  have h1 : φ g.minFac * φ g' ≤ φ g := by
    have := Nat.totient_super_multiplicative g.minFac g'
    rwa [← hgg] at this
  have h2 : φ g'.minFac ≤ φ g' :=
    Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (Nat.totient_dvd_of_dvd (Nat.minFac_dvd g'))
  rw [Nat.totient_prime hp] at h1
  rw [Nat.totient_prime hr] at h2
  calc (g.minFac - 1) ^ 2 = (g.minFac - 1) * (g.minFac - 1) := sq _
    _ ≤ (g.minFac - 1) * φ g' := Nat.mul_le_mul_left _ (by omega)
    _ ≤ φ g := h1

/-- The least prime factor of an odd `g > 1` is `2 k + 1` with `k ≥ 1`. -/
theorem minFac_eq_of_odd {g : ℕ} (hg : 1 < g) (hodd : Odd g) :
    g.minFac = 2 * ((g.minFac - 1) / 2) + 1 ∧ 1 ≤ (g.minFac - 1) / 2 := by
  have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hpo : Odd g.minFac := hodd.of_dvd_nat (Nat.minFac_dvd g)
  obtain ⟨k, hk⟩ := hpo
  have h2 := hp.two_le
  omega

/-- Pairwise coprime numbers greater than `1` have distinct least prime factors. -/
theorem minFac_injOn {B : Finset ℕ} (h1 : ∀ g ∈ B, 1 < g) (hpw : (B : Set ℕ).Pairwise Nat.Coprime) :
    Set.InjOn Nat.minFac B := by
  intro g hg g' hg' h
  by_contra hne
  have hp : g.minFac.Prime := Nat.minFac_prime (by have := h1 g hg; omega)
  have hd : g.minFac ∣ g' := h ▸ Nat.minFac_dvd g'
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd g) hd (hpw hg hg' hne)

/-- **The reciprocal totients of pairwise coprime odd composite numbers sum to at most
`1 / 2`.** -/
theorem sum_inv_totient_le (B : Finset ℕ) (h1 : ∀ g ∈ B, 1 < g) (hnp : ∀ g ∈ B, ¬ g.Prime)
    (hodd : ∀ g ∈ B, Odd g) (hpw : (B : Set ℕ).Pairwise Nat.Coprime) :
    ∑ g ∈ B, 1 / (φ g : ℝ) ≤ 1 / 2 := by
  set k : ℕ → ℕ := fun g => (g.minFac - 1) / 2 with hk
  have hkinj : Set.InjOn k B := by
    intro g hg g' hg' h
    apply minFac_injOn h1 hpw hg hg'
    have e1 := (minFac_eq_of_odd (h1 g hg) (hodd g hg)).1
    have e2 := (minFac_eq_of_odd (h1 g' hg') (hodd g' hg')).1
    simp only [hk] at h
    omega
  have hterm : ∀ g ∈ B, 1 / (φ g : ℝ) ≤ (1 / 4) * ((k g : ℝ) ^ 2)⁻¹ := by
    intro g hg
    obtain ⟨e, hk1⟩ := minFac_eq_of_odd (h1 g hg) (hodd g hg)
    have hsq := sq_minFac_sub_one_le_totient (h1 g hg) (hnp g hg)
    have hm : g.minFac - 1 = 2 * k g := by simp only [hk]; omega
    rw [hm] at hsq
    have hk0 : (0 : ℝ) < k g := by exact_mod_cast hk1
    have hle : (4 : ℝ) * (k g : ℝ) ^ 2 ≤ φ g := by
      have : ((2 * k g) ^ 2 : ℕ) = 4 * k g ^ 2 := by ring
      rw [this] at hsq
      exact_mod_cast hsq
    have e4 : (1 / 4 : ℝ) * ((k g : ℝ) ^ 2)⁻¹ = (4 * (k g : ℝ) ^ 2)⁻¹ := by
      rw [mul_inv, one_div]
    rw [e4, one_div]
    exact inv_anti₀ (by positivity) hle
  set N := (B.image k).sup id + 1 with hN
  have hsub : B.image k ⊆ Ioo 0 N := by
    intro j hj
    rw [Finset.mem_Ioo]
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hj
    refine ⟨(minFac_eq_of_odd (h1 g hg) (hodd g hg)).2, ?_⟩
    have := Finset.le_sup (f := id) hj
    simp only [id] at this
    omega
  calc ∑ g ∈ B, 1 / (φ g : ℝ) ≤ ∑ g ∈ B, (1 / 4) * ((k g : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (1 / 4) * ∑ j ∈ B.image k, ((j : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum, Finset.sum_image (fun g hg g' hg' h => hkinj hg hg' h)]
    _ ≤ (1 / 4) * ∑ j ∈ Ioo 0 N, ((j : ℝ) ^ 2)⁻¹ := by
        gcongr ?_ * ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (1 / 4) * (2 / ((0 : ℕ) + 1 : ℝ)) := by
        gcongr
        exact_mod_cast sum_Ioo_inv_sq_le (α := ℝ) 0 N
    _ = 1 / 2 := by norm_num

/-- **The ratio of a merged number is at most `5 / 3` times the ratio of the kept part**, if
the blocks are odd and not prime. -/
theorem ratio_merge_le {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s)
    (hodd : ∀ g ∈ B, Odd g) (hnp : ∀ g ∈ B, ¬ g.Prime) :
    ratio (v * ∏ g ∈ B, (φ g * s g + 1)) ≤ 5 / 3 * ratio u := by
  rw [ratio_merge hM]
  have h1 : ∏ g ∈ B, (1 + 1 / ((φ g * s g : ℕ) : ℝ)) ≤
      Real.exp (∑ g ∈ B, 1 / ((φ g * s g : ℕ) : ℝ)) :=
    Real.prod_one_add_le_exp_sum B fun g => by positivity
  have h2 : ∑ g ∈ B, 1 / ((φ g * s g : ℕ) : ℝ) ≤ ∑ g ∈ B, 1 / (φ g : ℝ) := by
    refine Finset.sum_le_sum fun g hg => ?_
    have hφ : (0 : ℝ) < φ g := by exact_mod_cast hM.totient_pos hg
    apply one_div_le_one_div_of_le hφ
    have : φ g ≤ φ g * s g := Nat.le_mul_of_pos_right _ (hM.s_pos hg)
    exact_mod_cast this
  have h3 : Real.exp (∑ g ∈ B, 1 / ((φ g * s g : ℕ) : ℝ)) ≤ Real.exp (1 / 2) :=
    Real.exp_le_exp.2 (h2.trans (sum_inv_totient_le B hM.one_lt hnp hodd hM.pairwise))
  have h4 : Real.exp (1 / 2) ≤ 5 / 3 := by
    have := Real.exp_le_two_add_div_two_sub (x := 1 / 2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  have h0 := ratio_nonneg u
  nlinarith [h1.trans (h3.trans h4)]

/-! ## One block suffices -/

/-- Every prime factor `p` of an odd `g > 1` that is not prime satisfies `p ≤ φ g`. -/
theorem prime_le_totient {g p : ℕ} (hg : 1 < g) (hnp : ¬ g.Prime) (hodd : Odd g)
    (hp : p.Prime) (hpg : p ∣ g) : p ≤ φ g := by
  obtain ⟨g', rfl⟩ := hpg
  have hg'1 : 1 < g' := by
    rcases Nat.lt_or_ge 1 g' with h | h
    · exact h
    · interval_cases g'
      · simp at hg
      · rw [mul_one] at hnp
        exact absurd hp hnp
  have hg'odd : Odd g' := hodd.of_dvd_nat (Dvd.intro_left _ rfl)
  have hg'3 : 2 < g' := by
    obtain ⟨j, hj⟩ := hg'odd
    omega
  have h2 : 2 ≤ φ g' := by
    have hpos : 0 < φ g' := Nat.totient_pos.2 (by omega)
    obtain ⟨j, hj⟩ := Nat.totient_even hg'3
    omega
  have h1 : φ p * φ g' ≤ φ (p * g') := Nat.totient_super_multiplicative p g'
  rw [Nat.totient_prime hp] at h1
  have := hp.two_le
  have h3 : p ≤ (p - 1) * φ g' := by
    calc p ≤ (p - 1) * 2 := by omega
      _ ≤ (p - 1) * φ g' := Nat.mul_le_mul_left _ h2
  exact h3.trans h1

/-- Every prime factor of an odd block is smaller than the new prime of the block. -/
theorem IsMerge.prime_lt_q {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s)
    {g p : ℕ} (hg : g ∈ B) (hodd : Odd g) (hp : p.Prime) (hpg : p ∣ g) : p < φ g * s g + 1 := by
  by_cases hgp : g.Prime
  · have hpeq : p = g := (Nat.prime_dvd_prime_iff_eq hp hgp).1 hpg
    have h2 := hM.prime_block g hg hgp
    have hg2 := hgp.two_le
    rw [Nat.totient_prime hgp]
    have h3 : (g - 1) * 2 ≤ (g - 1) * s g := Nat.mul_le_mul_left _ h2
    omega
  · have hle := prime_le_totient (hM.one_lt g hg) hgp hodd hp hpg
    have : φ g ≤ φ g * s g := Nat.le_mul_of_pos_right _ (hM.s_pos hg)
    omega

/-- **One block suffices.** If a merge system with at least one block merges an odd number,
then so does a merge system with exactly one block: the block `g` whose new prime is largest,
with kept part `u * ∏ g' ∈ B.erase g, g'`. -/
theorem IsMerge.exists_single {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s)
    (hB : B.Nonempty) (hodd : Odd (u * ∏ g ∈ B, g)) :
    ∃ g ∈ B, (∀ g' ∈ B, φ g' * s g' + 1 ≤ φ g * s g + 1) ∧
      IsMerge (u * ∏ g' ∈ B.erase g, g') (v * ∏ g' ∈ B.erase g, (s g' * g')) {g} s ∧
      u * ∏ g' ∈ B, g' = (u * ∏ g' ∈ B.erase g, g') * ∏ g' ∈ {g}, g' := by
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image B (fun g => φ g * s g + 1) hB
  have hgodd : ∀ g ∈ B, Odd g := fun g hg =>
    hodd.of_dvd_nat (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hg) u)
  have hpos : 0 < ∏ g' ∈ B.erase g, g' :=
    Finset.prod_pos fun g' hg' => by have := hM.one_lt g' (Finset.mem_of_mem_erase hg'); omega
  have hposv : 0 < ∏ g' ∈ B.erase g, (s g' * g') :=
    Finset.prod_pos fun g' hg' => by
      have := hM.one_lt g' (Finset.mem_of_mem_erase hg')
      have := hM.s_pos (Finset.mem_of_mem_erase hg')
      positivity
  have hq := hM.prime_q g hg
  refine ⟨g, hg, hmax, ⟨Nat.mul_pos hM.pos hpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g' hg'
    rw [Finset.mem_singleton] at hg'
    exact hg' ▸ hM.one_lt g hg
  · intro g' hg' hp
    rw [Finset.mem_singleton] at hg'
    subst hg'
    exact hM.prime_block g' hg hp
  · intro g' hg'
    rw [Finset.mem_singleton] at hg'
    subst hg'
    exact Nat.Coprime.mul_left (hM.coprime_u g' hg) (Nat.Coprime.prod_left fun g'' hg'' =>
      hM.pairwise (Finset.mem_of_mem_erase hg'') hg (Finset.ne_of_mem_erase hg''))
  · simp
  · intro g' hg'
    rw [Finset.mem_singleton] at hg'
    exact hg' ▸ hq
  · simp
  · intro g' hg' hdvd
    rw [Finset.mem_singleton] at hg'
    subst hg'
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
    · exact hM.q_not_dvd g' hg h
    · obtain ⟨g'', hg'', h''⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
      have hg''B := Finset.mem_of_mem_erase hg''
      rcases (Nat.Prime.dvd_mul hq).1 h'' with h1 | h1
      · exact hM.q_not_dvd g' hg ((hM.prime_dvd_v_iff hq).2 (h1.trans (hM.s_dvd hg''B)))
      · have hlt := hM.prime_lt_q hg''B (hgodd g'' hg''B) hq h1
        have hmx := hmax g'' hg''B
        omega
  · rw [Finset.prod_singleton]
    calc (v * ∏ g' ∈ B.erase g, (s g' * g')) * s g
        = v * (s g * ∏ g' ∈ B.erase g, s g') * ∏ g' ∈ B.erase g, g' := by
          rw [Finset.prod_mul_distrib]; ring
      _ = v * (∏ g' ∈ B, s g') * ∏ g' ∈ B.erase g, g' := by rw [Finset.mul_prod_erase B s hg]
      _ = u * ∏ g' ∈ B.erase g, g' := by rw [hM.absorb]
  · ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      refine ⟨hp, ?_, (Nat.mul_pos hM.pos hpos).ne'⟩
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
      · exact Dvd.dvd.mul_right ((hM.prime_dvd_v_iff hp).1 h) _
      · obtain ⟨g', hg', h'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
        rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
        · exact Dvd.dvd.mul_right (h1.trans (hM.s_dvd (Finset.mem_of_mem_erase hg'))) _
        · exact Dvd.dvd.mul_left (h1.trans (Finset.dvd_prod_of_mem _ hg')) _
    · rintro ⟨hp, hdvd, -⟩
      refine ⟨hp, ?_, (Nat.mul_pos hM.v_pos hposv).ne'⟩
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
      · exact Dvd.dvd.mul_right ((hM.prime_dvd_v_iff hp).2 h) _
      · obtain ⟨g', hg', h'⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
        exact Dvd.dvd.mul_left
          (h'.trans ((Dvd.intro_left _ rfl).trans
            (Finset.dvd_prod_of_mem (fun g' => s g' * g') hg'))) _
  · rw [Finset.prod_singleton, mul_assoc, Finset.prod_erase_mul B (fun g' => g') hg]

/-! ## Merge-free numbers and descent -/

/-- A number is *merge-free* if no merge system with at least one block merges it. -/
def MergeFree (n : ℕ) : Prop :=
  ∀ u v : ℕ, ∀ B : Finset ℕ, ∀ s : ℕ → ℕ, IsMerge u v B s → n = u * ∏ g ∈ B, g → B = ∅

theorem not_mergeFree_iff {n : ℕ} : ¬ MergeFree n ↔ ∃ u v : ℕ, ∃ B : Finset ℕ, ∃ s : ℕ → ℕ,
    IsMerge u v B s ∧ n = u * ∏ g ∈ B, g ∧ B.Nonempty := by
  simp only [MergeFree, not_forall, Finset.nonempty_iff_ne_empty, exists_prop]

/-- **An odd number is merge-free if and only if no single block can be merged.** -/
theorem mergeFree_iff_single {n : ℕ} (hn : Odd n) :
    MergeFree n ↔ ∀ u v g : ℕ, ∀ s : ℕ → ℕ, IsMerge u v {g} s → n ≠ u * g := by
  constructor
  · intro h u v g s hM hn'
    have := h u v {g} s hM (by rw [Finset.prod_singleton]; exact hn')
    exact Finset.singleton_ne_empty g this
  · intro h
    by_contra hmf
    obtain ⟨u, v, B, s, hM, rfl, hB⟩ := not_mergeFree_iff.1 hmf
    obtain ⟨g, -, -, hM', heq⟩ := hM.exists_single hB hn
    exact h _ _ g s hM' (by rw [heq, Finset.prod_singleton])

/-- **The merge-free criterion.** An odd `n` is merge-free if and only if the following holds.
Whenever `n = u * g` with `u` and `g` coprime and `g > 1`, and `v * t = u` with `v` having the
same prime factors as `u` and with `t ≥ 2` if `g` is prime, the number `φ g * t + 1` is
composite or divides `n`. -/
theorem mergeFree_iff {n : ℕ} (hn : Odd n) :
    MergeFree n ↔ ∀ u g v t : ℕ, n = u * g → Nat.Coprime u g → 1 < g → (g.Prime → 2 ≤ t) →
      v * t = u → v.primeFactors = u.primeFactors → (φ g * t + 1).Prime → φ g * t + 1 ∣ n := by
  rw [mergeFree_iff_single hn]
  constructor
  · intro h u g v t hn' hcop hg hnp hvt hsupp hq
    by_contra hdvd
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · rw [zero_mul] at hn'
        subst hn'
        exact absurd hn (by decide)
      · exact h
    have hM : IsMerge u v {g} (fun _ => t) :=
      { pos := hu
        one_lt := fun g' hg' => by rw [Finset.mem_singleton] at hg'; exact hg' ▸ hg
        prime_block := fun g' hg' hp => by
          rw [Finset.mem_singleton] at hg'
          subst hg'
          exact hnp hp
        coprime_u := fun g' hg' => by rw [Finset.mem_singleton] at hg'; exact hg' ▸ hcop
        pairwise := by simp
        prime_q := fun g' hg' => by rw [Finset.mem_singleton] at hg'; exact hg' ▸ hq
        injOn_q := by simp
        q_not_dvd := fun g' hg' hqv => by
          rw [Finset.mem_singleton] at hg'
          subst hg'
          exact hdvd (hqv.trans ((Dvd.intro _ hvt).trans (Dvd.intro _ hn'.symm)))
        absorb := by rw [Finset.prod_singleton]; exact hvt
        support := hsupp }
    exact h u v g (fun _ => t) hM hn'
  · intro h u v g s hM hn'
    have hg := Finset.mem_singleton_self g
    have hq := hM.prime_q g hg
    have hdvd := h u g v (s g) hn' (hM.coprime_u g hg) (hM.one_lt g hg) (hM.prime_block g hg)
      (by simpa using hM.absorb) hM.support hq
    rw [hn'] at hdvd
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h1 | h1
    · exact hM.q_not_dvd g hg ((hM.prime_dvd_v_iff hq).2 h1)
    · have hgodd : Odd g := hn.of_dvd_nat (hn' ▸ Dvd.intro_left _ rfl)
      have hlt := hM.prime_lt_q hg hgodd hq h1
      omega

/-- `1` is merge-free. -/
theorem mergeFree_one : MergeFree 1 := by
  intro u v B s hM h1
  by_contra hB
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hB
  have hgd : g ∣ 1 := h1 ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hg) u
  have h1g := hM.one_lt g hg
  have := Nat.le_of_dvd one_pos hgd
  omega

/-- **A prime block.** In `5145 = 3 * 5 * 7 ^ 3` the prime block `5` absorbs a factor `7`, so
`5145` merges into `3 * 7 ^ 2 * 29 = 4263`. -/
theorem not_mergeFree_5145 : ¬ MergeFree 5145 := by
  have hφ : φ 5 = 4 := by rw [Nat.totient_prime (by norm_num)]
  rw [not_mergeFree_iff]
  refine ⟨1029, 147, {5}, fun _ => 7, ⟨by norm_num, ?_, ?_, ?_, by simp, ?_, by simp, ?_, ?_, ?_⟩,
    by simp, Finset.singleton_nonempty 5⟩
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    norm_num
  · intro g _ _
    show 2 ≤ 7
    norm_num
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    norm_num
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    rw [hφ]
    norm_num
  · intro g hg
    rw [Finset.mem_singleton] at hg
    subst hg
    rw [hφ]
    norm_num
  · simp
  · rw [show (147 : ℕ) = 3 * 7 ^ 2 by norm_num, show (1029 : ℕ) = 3 * 7 ^ 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow _ (by norm_num), Nat.primeFactors_pow _ (by norm_num)]

/-- **Descent.** Repeated merging turns every odd `n` into a merge-free odd `m ≤ n` with the
same totient. If `n` is squarefree, so is `m`. -/
theorem exists_mergeFree (n : ℕ) (hn : Odd n) :
    ∃ m, Odd m ∧ m ≤ n ∧ φ m = φ n ∧ MergeFree m ∧ (Squarefree n → Squarefree m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hmf : MergeFree n
    · exact ⟨n, hn, le_rfl, rfl, hmf, id⟩
    · obtain ⟨u, v, B, s, hM, rfl, hB⟩ := not_mergeFree_iff.1 hmf
      obtain ⟨m, hmo, hmle, hφ, hmf', hsq⟩ := ih _ (hM.lt hB) (hM.odd_merged hn)
      exact ⟨m, hmo, hmle.trans (hM.lt hB).le, hφ.trans (totient_merge hM), hmf',
        fun h => hsq (hM.squarefree_merged h)⟩

/-- **The odd part of a least preimage is merge-free.** If `2 ^ e * n` is the least
preimage of `a` and `n` is odd, then `n` is merge-free. -/
theorem mergeFree_of_isLeast {a e n : ℕ} (hn : Odd n) (hl : IsLeast (φ ⁻¹' {a}) (2 ^ e * n)) :
    MergeFree n := by
  by_contra hmf
  obtain ⟨u, v, B, s, hM, rfl, hB⟩ := not_mergeFree_iff.1 hmf
  have hmodd := hM.odd_merged hn
  have hcop : Nat.Coprime (2 ^ e) (v * ∏ g ∈ B, (φ g * s g + 1)) :=
    Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hmodd)
  have hcop' : Nat.Coprime (2 ^ e) (u * ∏ g ∈ B, g) :=
    Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hn)
  have hφ : φ (2 ^ e * (v * ∏ g ∈ B, (φ g * s g + 1))) = a := by
    rw [Nat.totient_mul hcop, totient_merge hM, ← Nat.totient_mul hcop']
    exact hl.1
  have hle := hl.2 (show 2 ^ e * (v * ∏ g ∈ B, (φ g * s g + 1)) ∈ φ ⁻¹' {a} from hφ)
  have hlt := Nat.mul_lt_mul_of_pos_left (hM.lt hB) (pow_pos two_pos e)
  exact absurd hle (not_le.2 hlt)

/-! ## The hypothesis and the bridge -/

/-- **The merge-free hypothesis** with constant `C`: every odd merge-free number has ratio at
most `C`. -/
def MergeFreeHyp (C : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → MergeFree n → ratio n ≤ C

/-- **The squarefree merge-free hypothesis**: `MergeFreeHyp C` for odd squarefree numbers
only. By `IsMerge.pure_of_squarefree`, it involves only pure merges `q = φ g + 1`. -/
def MergeFreeHypSquarefree (C : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → MergeFree n → ratio n ≤ C

theorem MergeFreeHyp.squarefree {C : ℝ} (H : MergeFreeHyp C) : MergeFreeHypSquarefree C :=
  fun n hn _ hmf => H n hn hmf

theorem one_le_of_mergeFreeHypSquarefree {C : ℝ} (H : MergeFreeHypSquarefree C) : 1 ≤ C := by
  have := H 1 odd_one squarefree_one mergeFree_one
  simpa [ratio] using this

/-- `ratio (2 ^ k) ≤ 2`. -/
theorem ratio_two_pow_le (k : ℕ) : ratio (2 ^ k) ≤ 2 := by
  unfold ratio
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    push_cast
    rw [pow_succ]
    have : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_le_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- **Odd preimages.** Under `MergeFreeHyp C`, every odd `n` satisfies `R (φ n) ≤ C`. -/
theorem bridge_odd {C : ℝ} (H : MergeFreeHyp C) {n : ℕ} (hn : Odd n) : R (φ n) ≤ C := by
  obtain ⟨m, hmo, -, hφ, hmf, -⟩ := exists_mergeFree n hn
  rw [← hφ]
  exact (R_totient_le_ratio m).trans (H m hmo hmf)

/-- **The bridge.** Under `MergeFreeHyp C`, every totient `a` satisfies `R a ≤ 2 * C`. -/
theorem bridge {C : ℝ} (H : MergeFreeHyp C) {a : ℕ} (ha : ∃ n, φ n = a) : R a ≤ 2 * C := by
  have hC : 1 ≤ C := one_le_of_mergeFreeHypSquarefree H.squarefree
  obtain ⟨n, rfl⟩ := ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.totient_zero, R, Nat.cast_zero, div_zero]
    linarith
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨m, hmo, -, hφ, hmf, -⟩ := exists_mergeFree n' hn'
  have hcop : Nat.Coprime (2 ^ e) m := Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hmo)
  have hcop' : Nat.Coprime (2 ^ e) n' := Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hn')
  have hφ' : φ (2 ^ e * m) = φ (2 ^ e * n') := by
    rw [Nat.totient_mul hcop, Nat.totient_mul hcop', hφ]
  rw [← hφ']
  calc R (φ (2 ^ e * m)) ≤ ratio (2 ^ e * m) := R_totient_le_ratio _
    _ = ratio (2 ^ e) * ratio m := ratio_mul hcop
    _ ≤ 2 * C := mul_le_mul (ratio_two_pow_le e) (H m hmo hmf) (ratio_nonneg _) (by norm_num)

/-- **The squarefree bridge.** Under `MergeFreeHypSquarefree C`, every squarefree `n`
satisfies `R (φ n) ≤ C`. -/
theorem bridge_squarefree {C : ℝ} (H : MergeFreeHypSquarefree C) {n : ℕ} (hn : Squarefree n) :
    R (φ n) ≤ C := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne_zero
  have he : e ≤ 1 := by
    by_contra he
    have h4 : 2 ^ 2 ∣ 2 ^ e * n' := (pow_dvd_pow 2 (by omega)).mul_right n'
    have := hn 2 (by simpa [pow_two] using h4)
    exact absurd (Nat.isUnit_iff.1 this) (by norm_num)
  have hsq : Squarefree n' := Squarefree.squarefree_of_dvd (Dvd.intro_left _ rfl) hn
  obtain ⟨m, hmo, -, hφ, hmf, hmsq⟩ := exists_mergeFree n' hn'
  have hφ2 : φ (2 ^ e * n') = φ n' := by
    rw [Nat.totient_mul (Nat.Coprime.pow_left e (Nat.coprime_two_left.2 hn'))]
    interval_cases e <;> simp [Nat.totient_two]
  rw [hφ2, ← hφ]
  exact (R_totient_le_ratio m).trans (H m hmo (hmsq hsq) hmf)

/-! ## Consequences for Erdős Problem 51 -/

/-- The statement `erdos_51` of Erdős Problem 51 in Formal Conjectures
(`FormalConjectures/ErdosProblems/51.lean`). -/
def Erdos51Statement : Prop :=
  ∃ A : Set ℕ, ∃ n : A → ℕ,
    A.Infinite ∧
    (∀ a : A, IsLeast (φ ⁻¹' {(a : ℕ)}) (n a)) ∧
    Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop

/-- A uniform bound on `R` refutes `Erdos51Statement`. -/
theorem not_erdos51_of_bound {K : ℝ} (hK : ∀ a : ℕ, (∃ n, φ n = a) → R a ≤ K) :
    ¬ Erdos51Statement := by
  rintro ⟨A, n, hA, hleast, htend⟩
  have : Nonempty A := hA.nonempty.to_subtype
  obtain ⟨a, ha⟩ := (htend.eventually_gt_atTop K).exists
  have ha' : K < (n a : ℝ) / (a : ℝ) := ha
  have hinf : sInf {m : ℕ | φ m = (a : ℕ)} = n a := (hleast a).csInf_eq
  have hR : R a = (n a : ℝ) / (a : ℝ) := by
    unfold R
    rw [hinf]
  have := hK a ⟨n a, (hleast a).1⟩
  linarith

/-- **Under the merge-free hypothesis, Erdős Problem 51 has a negative answer.** -/
theorem not_erdos51_of_mergeFreeHyp {C : ℝ} (H : MergeFreeHyp C) : ¬ Erdos51Statement :=
  not_erdos51_of_bound fun _ ha => bridge H ha

/-- **The merge-free hypothesis needs smooth shifted primes.** Let `P` be a finite set of odd
primes with `ratio (∏ P) > C`. Under `MergeFreeHyp C` there are infinitely many primes `q` such
that every prime factor of `q - 1` is at most some element of `P`. -/
theorem infinite_smooth_shifted_primes {C : ℝ} (H : MergeFreeHyp C) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hC : C < ratio (∏ p ∈ P, p)) :
    {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  set M := ∏ p ∈ P, p with hM
  have hMpos : 0 < M := prod_pos fun p hp => (hP p hp).1.pos
  have hModd : Odd M := by
    rw [← Nat.coprime_two_left]
    exact Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2 (hP p hp).2
  set K := N + 2 with hK
  have hnodd : Odd (M ^ K) := hModd.pow
  -- a prime dividing `M ^ K` lies in `P`
  have hmem : ∀ r : ℕ, r.Prime → r ∣ M ^ K → r ∈ P := by
    intro r hr hrM
    obtain ⟨p, hp, hrp⟩ :=
      (Prime.dvd_finsetProd_iff hr.prime _).1 (hr.dvd_of_dvd_pow hrM)
    rw [(Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).1 hrp]
    exact hp
  have hratio : ratio (M ^ K) = ratio M :=
    ratio_eq_of_primeFactors_eq hMpos (pow_pos hMpos K) (Nat.primeFactors_pow M (by omega))
  -- `M ^ K` is not merge-free, so some block is merged
  have hnmf : ¬ MergeFree (M ^ K) := fun hmf => by
    have := H (M ^ K) hnodd hmf
    rw [hratio] at this
    linarith
  obtain ⟨u, v, B, s, hMg, hn, ⟨g, hg⟩⟩ := not_mergeFree_iff.1 hnmf
  have hg1 := hMg.one_lt g hg
  have hgdvd : g ∣ M ^ K := hn ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hg) u
  -- the new prime is in the set
  have hq : φ g * s g + 1 ∈
      {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p} := by
    refine ⟨hMg.prime_q g hg, fun r hr hrq => ?_⟩
    rw [Nat.add_sub_cancel] at hrq
    rcases (Nat.Prime.dvd_mul hr).1 hrq with h | h
    · obtain ⟨p, hp, hrp⟩ := exists_le_of_prime_dvd_totient hr (by omega) h
      exact ⟨p, hmem p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.dvd_of_mem_primeFactors hp).trans hgdvd), hrp⟩
    · have hru : r ∣ M ^ K := (h.trans (hMg.s_dvd hg)).trans (hn ▸ Dvd.intro _ rfl)
      exact ⟨r, hmem r hr hru, le_rfl⟩
  have hqN := hN hq
  -- but the new prime is larger than `N`: a prime `p ∣ g` has `p ^ K ∣ g`
  set p := g.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpP : p ∈ P := hmem p hp (hpg.trans hgdvd)
  have hcop : Nat.Coprime g (u * ∏ g' ∈ B.erase g, g') :=
    Nat.Coprime.mul_right (hMg.coprime_u g hg).symm
      (Nat.Coprime.prod_right fun g' hg' =>
        hMg.pairwise hg (Finset.mem_of_mem_erase hg') (Finset.ne_of_mem_erase hg').symm)
  have hsplit : M ^ K = g * (u * ∏ g' ∈ B.erase g, g') := by
    rw [hn, ← Finset.mul_prod_erase B (fun g => g) hg]
    ring
  have hpK : p ^ K ∣ g := by
    have h1 : p ^ K ∣ g * (u * ∏ g' ∈ B.erase g, g') :=
      hsplit ▸ pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hpP) K
    exact (Nat.Coprime.pow_left K (Nat.Coprime.coprime_dvd_left hpg hcop)).dvd_of_dvd_mul_right h1
  have hφle : φ (p ^ K) ≤ φ g :=
    Nat.le_of_dvd (hMg.totient_pos hg) (Nat.totient_dvd_of_dvd hpK)
  have hφpK : φ (p ^ K) = p ^ (N + 1) * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), show K - 1 = N + 1 by omega]
  have hbig : N + 1 < p ^ (N + 1) :=
    (Nat.lt_two_pow_self (n := N + 1)).trans_le (Nat.pow_le_pow_left hp.two_le _)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hle : p ^ (N + 1) ≤ φ g * s g := by
    calc p ^ (N + 1) ≤ p ^ (N + 1) * (p - 1) := Nat.le_mul_of_pos_right _ hp1
      _ = φ (p ^ K) := hφpK.symm
      _ ≤ φ g := hφle
      _ ≤ φ g * s g := Nat.le_mul_of_pos_right _ (hMg.s_pos hg)
  omega

/-! ## Groups of bounded size do not suffice -/

/-- **Groups of two, three or four primes `≡ 88 (mod 595)` give composite numbers.** For such
`d`, `d - 1 ≡ 2 (mod 5)`, `≡ 3 (mod 7)` and `≡ 2 (mod 17)`. So `1 + ∏ (d - 1)` is divisible by
`5`, `7` or `17` when the group has two, three or four elements, and it exceeds `17`. -/
theorem no_merge_of_card_le_four {G : Finset ℕ} (hG : ∀ d ∈ G, d % 595 = 88)
    (h2 : 2 ≤ G.card) (h4 : G.card ≤ 4) : ¬ (∏ d ∈ G, (d - 1) + 1).Prime := by
  intro hp
  have hbig : 87 ^ G.card ≤ ∏ d ∈ G, (d - 1) :=
    Finset.pow_card_le_prod _ _ _ fun d hd => by have := hG d hd; omega
  have h872 : 87 ^ 2 ≤ 87 ^ G.card := Nat.pow_le_pow_right (by norm_num) h2
  have hmod : ∀ r ∈ ({5, 7, 17} : Finset ℕ),
      (∏ d ∈ G, (d - 1)) % r = (87 % r) ^ G.card % r := by
    intro r hr
    have hr' : r = 5 ∨ r = 7 ∨ r = 17 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl (g := fun _ => 87 % r), Finset.prod_const]
    intro d hd
    have := hG d hd
    have h595 : d % 595 = 88 := this
    have : (d - 1) % 595 = 87 := by omega
    rw [← Nat.mod_mod_of_dvd (d - 1) (show r ∣ 595 by
      rcases hr' with rfl | rfl | rfl <;> norm_num), this]
  set P := ∏ d ∈ G, (d - 1) with hP
  have hdvd : ∃ r ∈ ({5, 7, 17} : Finset ℕ), r ∣ P + 1 := by
    interval_cases hc : G.card
    · exact ⟨5, by simp, by have := hmod 5 (by simp); norm_num at this; omega⟩
    · exact ⟨7, by simp, by have := hmod 7 (by simp); norm_num at this; omega⟩
    · exact ⟨17, by simp, by have := hmod 17 (by simp); norm_num at this; omega⟩
  obtain ⟨r, hr, hrd⟩ := hdvd
  have hr' : r = 5 ∨ r = 7 ∨ r = 17 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
  have := (Nat.prime_dvd_prime_iff_eq (by rcases hr' with rfl | rfl | rfl <;> norm_num) hp).1 hrd
  omega

/-! ## Certified compositeness -/

/-- Binary powering modulo `m` with fuel `k`: `powModAux m k b e r = r * b ^ e % m`
(`powModAux_eq`). If `e < 2 ^ k`, it uses about `2 * log₂ e` multiplications. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, e, r => r * b ^ e % m
  | k + 1, b, e, r =>
    if e = 0 then r % m
    else powModAux m k (b * b % m) (e / 2) (if e % 2 = 1 then r * b % m else r)

/-- `powMod b e m = b ^ e % m` (`powMod_eq`), computed by binary powering. The fuel `e` is
enough, since `e < 2 ^ e`. -/
def powMod (b e m : ℕ) : ℕ := powModAux m e b e 1

theorem powModAux_eq (m : ℕ) : ∀ k b e r, powModAux m k b e r = r * b ^ e % m
  | 0, _, _, _ => rfl
  | k + 1, b, e, r => by
    have key : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [powModAux]
    split_ifs with he ho
    · simp [he]
    · rw [powModAux_eq m k, key, ho, pow_one, ← mul_assoc]
      exact (Nat.mod_modEq (r * b) m).mul ((Nat.mod_modEq (b * b) m).pow (e / 2))
    · rw [powModAux_eq m k, key, show e % 2 = 0 by omega, pow_zero, one_mul]
      exact (Nat.ModEq.refl r).mul ((Nat.mod_modEq (b * b) m).pow (e / 2))

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  rw [powMod, powModAux_eq, one_mul]

/-- A compositeness certificate for `x`: a divisor `p` of `x` in the list `ps` with
`1 < p < x`, or the Fermat witness `2`, that is, `x > 2` and `2 ^ (x - 1) % x ≠ 1`. -/
def compositeCert (ps : List ℕ) (x : ℕ) : Bool :=
  ps.any (fun p => decide (1 < p) && decide (p < x) && x % p == 0) ||
    (decide (2 < x) && powMod 2 (x - 1) x != 1)

/-- **A certified number is not prime.** The second case is Fermat's little theorem. -/
theorem not_prime_of_compositeCert {ps : List ℕ} {x : ℕ} (h : compositeCert ps x = true) :
    ¬ x.Prime := by
  simp only [compositeCert, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨p, -, ⟨h1, h2⟩, h3⟩ | ⟨h2, h3⟩
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h3) h1 h2
  · intro hx
    have hf := Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hx).2 (by omega))
    rw [Nat.totient_prime hx] at hf
    unfold Nat.ModEq at hf
    rw [powMod_eq, hf, Nat.mod_eq_of_lt (by omega : 1 < x)] at h3
    exact h3 rfl

/-- The product of a finite set of primes is squarefree. -/
theorem squarefree_prod_primes {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime) :
    Squarefree (∏ d ∈ D, d) := by
  have := Nat.squarefree_prod_primeFactors (∏ d ∈ D, d)
  rwa [Nat.primeFactors_prod hD] at this

/-- **Strongly merge-free sets.** Let `D` be a finite set of primes such that
`1 + ∏ d ∈ G, (d - 1)` is composite for every `G ⊆ D` with at least two elements. Then `∏ D`
is merge-free. -/
theorem mergeFree_prod_of_strongly {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime)
    (h : ∀ G ⊆ D, 2 ≤ G.card → ¬ (∏ d ∈ G, (d - 1) + 1).Prime) : MergeFree (∏ d ∈ D, d) := by
  intro u v B s hM hn
  by_contra hB
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hB
  have hsq := squarefree_prod_primes hD
  have hgn : g ∣ ∏ d ∈ D, d := by
    rw [hn]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hg) u
  have hun : u ∣ ∏ d ∈ D, d := by
    rw [hn]
    exact Dvd.intro _ rfl
  have hgsq : Squarefree g := hsq.squarefree_of_dvd hgn
  have hs : s g = 1 := (hM.pure_of_squarefree (hsq.squarefree_of_dvd hun)).2 g hg
  have hg1 := hM.one_lt g hg
  have hgnp : ¬ g.Prime := fun hp => by have := hM.prime_block g hg hp; omega
  have hprod : ∏ p ∈ g.primeFactors, p = g := Nat.prod_primeFactors_of_squarefree hgsq
  have hφ : φ g = ∏ p ∈ g.primeFactors, (p - 1) := by
    have := Nat.totient_mul_prod_primeFactors g
    rw [hprod, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hsub : g.primeFactors ⊆ D := by
    have := Nat.primeFactors_mono hgn (Finset.prod_ne_zero_iff.2 fun d hd => (hD d hd).ne_zero)
    rwa [Nat.primeFactors_prod hD] at this
  have hcard : 2 ≤ g.primeFactors.card := by
    by_contra hc
    have hc' := not_le.1 hc
    interval_cases hk : g.primeFactors.card
    · rw [Finset.card_eq_zero.1 hk, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hk
      rw [hp, Finset.prod_singleton] at hprod
      have : p ∈ g.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      exact hgnp (hprod ▸ Nat.prime_of_mem_primeFactors this)
  have hq := hM.prime_q g hg
  rw [hs, mul_one, hφ] at hq
  exact h _ hsub hcard hq

/-! ### The constant -/

/-- The set `D*`. Its product is merge-free (`mergeFree_prod_recordSet`), with ratio
`2.0449755486…`. -/
def recordSet : Finset ℕ := {3, 5, 17, 47, 347, 1187, 1367, 5387, 12658967, 687830867}

set_option maxRecDepth 4000 in
theorem recordSet_prime : ∀ d ∈ recordSet, d.Prime := by
  simp only [recordSet, Finset.mem_insert, Finset.mem_singleton]
  rintro d (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Prime factors for the certificates of `recordSet_cert`. -/
def recordFactors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 73, 79, 83, 89, 97, 101, 109,
   113, 127, 131, 137, 139, 157, 163, 179, 191, 193, 199, 229, 241, 263, 271, 277, 313, 389, 397,
   401, 443, 727, 761, 769, 919, 1061, 1223, 1373, 1741, 1861, 2029, 2621, 2833, 3767, 3889, 4787,
   4957, 5351, 6173, 7193, 7369, 8263, 8363, 10433, 11443, 12907, 18089, 18919, 22877, 25931, 32573,
   34871, 47857, 64217, 99431, 108769, 150193, 194569, 207269, 223667, 241511, 326881, 407401,
   560293, 847157]

/-- Each number `1 + ∏ d ∈ G, (d - 1)` with `G ⊆ D*` and `|G| ≥ 2` has a certificate: a factor
in `recordFactors` or the Fermat witness `2`. The kernel checks all `1013` of them. -/
theorem recordSet_cert : ∀ G ∈ recordSet.powerset, 2 ≤ G.card →
    compositeCert recordFactors (∏ d ∈ G, (d - 1) + 1) = true := by
  decide +kernel

/-- **`D*` is strongly merge-free.** For every `G ⊆ D*` with at least two elements, the number
`1 + ∏ d ∈ G, (d - 1)` is composite. -/
theorem recordSet_strongly {G : Finset ℕ} (hG : G ⊆ recordSet) (h2 : 2 ≤ G.card) :
    ¬ (∏ d ∈ G, (d - 1) + 1).Prime :=
  not_prime_of_compositeCert (recordSet_cert G (Finset.mem_powerset.2 hG) h2)

/-- **`∏ D*` is merge-free.** -/
theorem mergeFree_prod_recordSet : MergeFree (∏ d ∈ recordSet, d) :=
  mergeFree_prod_of_strongly recordSet_prime fun _ hG h2 => recordSet_strongly hG h2

/-- `ratio (∏ D*) > 2.0449755`. Its value is `2.0449755486…`. -/
theorem lt_ratio_recordSet : (2.0449755 : ℝ) < ratio (∏ d ∈ recordSet, d) := by
  have hφ : φ (∏ d ∈ recordSet, d) = ∏ d ∈ recordSet, (d - 1) := by
    rw [totient_prod _ _ fun d hd d' hd' hne =>
      (Nat.coprime_primes (recordSet_prime d hd) (recordSet_prime d' hd')).2 hne]
    exact Finset.prod_congr rfl fun d hd => Nat.totient_prime (recordSet_prime d hd)
  rw [ratio, hφ]
  simp only [recordSet]
  norm_num

/-- **The constant.** `MergeFreeHypSquarefree C` needs `C ≥ ratio (∏ D*)`, since `∏ D*` is
odd, squarefree and merge-free. -/
theorem ratio_recordSet_le {C : ℝ} (H : MergeFreeHypSquarefree C) :
    ratio (∏ d ∈ recordSet, d) ≤ C := by
  refine H _ ?_ (squarefree_prod_primes recordSet_prime) mergeFree_prod_recordSet
  simp only [recordSet]
  decide

/-- `MergeFreeHypSquarefree C` needs `C > 2.0449755`. -/
theorem lt_of_mergeFreeHypSquarefree {C : ℝ} (H : MergeFreeHypSquarefree C) : 2.0449755 < C :=
  lt_ratio_recordSet.trans_le (ratio_recordSet_le H)

/-! ### Large exponents -/

/-- The odd primes up to `19`. -/
def oddPrimes19 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}

/-- Prime factors for the certificates of `oddPrimes19_cert`. -/
def oddPrimes19Factors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 89, 101, 151, 163, 191, 193,
   199, 229, 281, 307, 311, 337, 349, 379, 383, 389, 479, 499, 619, 823, 1193, 1213, 1319, 2089,
   2131, 2309, 2857, 3203, 3631, 4799, 5821, 5987, 10753, 12613, 17359, 22273, 26693, 34981, 104971,
   120763, 162229, 223009, 265091]

/-- Each number `1 + ∏ p ∈ G, p ^ 299 * (p - 1)` with `G ⊆ {3, 5, …, 19}` nonempty has a
certificate: a factor in `oddPrimes19Factors` or the Fermat witness `2`. The kernel checks all
`127` of them. -/
theorem oddPrimes19_cert : ∀ G ∈ oddPrimes19.powerset, G.Nonempty →
    compositeCert oddPrimes19Factors (∏ p ∈ G, p ^ 299 * (p - 1) + 1) = true := by
  decide +kernel

/-- A unitary divisor `g` of `∏ p ∈ S, p ^ k`, for a set `S` of primes, has all its prime
factors in `S`, each with exponent `k`. -/
theorem factorization_of_unitary {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {k g w : ℕ}
    (hn : g * w = ∏ p ∈ S, p ^ k) (hcop : Nat.Coprime g w) :
    g.primeFactors ⊆ S ∧ ∀ p ∈ g.primeFactors, g.factorization p = k := by
  have hne : ∀ p ∈ S, p ^ k ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hn0 : g * w ≠ 0 := by rw [hn]; exact Finset.prod_ne_zero_iff.2 hne
  have hsub : g.primeFactors ⊆ S := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ ∏ q ∈ S, q ^ k := hn ▸ (Nat.dvd_of_mem_primeFactors hp).mul_right w
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp'.prime _).1 hpn
    rwa [(Nat.prime_dvd_prime_iff_eq hp' (hS q hq)).1 (hp'.dvd_of_dvd_pow hpq)]
  refine ⟨hsub, fun p hp => ?_⟩
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpS := hsub hp
  have hw : w.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpw =>
    hp'.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop (Nat.dvd_of_mem_primeFactors hp) hpw)
  have h : (g * w).factorization p = (∏ q ∈ S, q ^ k).factorization p := by rw [hn]
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn0) (right_ne_zero_of_mul hn0),
    Finsupp.add_apply, hw, add_zero, Nat.factorization_prod hne, Finset.sum_apply',
    Finset.sum_eq_single p] at h
  · rw [h, (hS p hpS).factorization_pow, Finsupp.single_eq_same]
  · intro q hq hqp
    rw [(hS q hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  · exact fun h' => absurd hpS h'

/-- **Large exponents.** Let `n = ∏ p ∈ {3, 5, …, 19}, p ^ 300`. For every unitary divisor
`g > 1` of `n`, the number `φ g + 1` is composite. -/
theorem not_prime_totient_add_one_of_unitary {g w : ℕ}
    (hn : g * w = ∏ p ∈ oddPrimes19, p ^ 300) (hcop : Nat.Coprime g w) (hg : 1 < g) :
    ¬ (φ g + 1).Prime := by
  have hS : ∀ p ∈ oddPrimes19, p.Prime := by
    simp only [oddPrimes19, Finset.mem_insert, Finset.mem_singleton]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  obtain ⟨hsub, hfac⟩ := factorization_of_unitary hS hn hcop
  have hφ : φ g = ∏ p ∈ g.primeFactors, p ^ 299 * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization (by omega), Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_congr rfl fun p hp => by rw [hfac p hp]
  rw [hφ]
  exact not_prime_of_compositeCert
    (oddPrimes19_cert _ (Finset.mem_powerset.2 hsub) (Nat.nonempty_primeFactors.2 hg))

/-- **`∏ p ∈ {3, 5, …, 19}, p ^ 300` has no pure merge**, by
`not_prime_totient_add_one_of_unitary`. -/
theorem no_pure_merge_pow300 {u v : ℕ} {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s)
    (hn : u * ∏ g ∈ B, g = ∏ p ∈ oddPrimes19, p ^ 300) (hs : ∀ g ∈ B, s g = 1) : B = ∅ := by
  by_contra hB
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hB
  have hq := hM.prime_q g hg
  rw [hs g hg, mul_one] at hq
  refine not_prime_totient_add_one_of_unitary (w := u * ∏ g' ∈ B.erase g, g') ?_ ?_
    (hM.one_lt g hg) hq
  · rw [← hn, ← Finset.mul_prod_erase B (fun g => g) hg]
    ring
  · exact Nat.Coprime.mul_right (hM.coprime_u g hg).symm (Nat.Coprime.prod_right fun g' hg' =>
      hM.pairwise hg (Finset.mem_of_mem_erase hg') (Finset.ne_of_mem_erase hg').symm)

/-! ## A prime cannot leave alone -/

/-- **No splitting.** Let `d ≥ 3` be prime. Every `m ≠ d` with `φ m = d - 1` has a larger ratio
than `d`. So a prime of exponent `1` cannot be replaced, on its own, by a number with the same
totient and a smaller ratio. -/
theorem ratio_lt_of_totient_eq {d m : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) (hm : φ m = d - 1)
    (hne : m ≠ d) : ratio d < ratio m := by
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · interval_cases m <;> simp at hm <;> omega
  have hlt : φ m < m := Nat.totient_lt m hm1
  have hdm : d < m := by omega
  unfold ratio
  rw [hm, Nat.totient_prime hd]
  have hpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  exact div_lt_div_of_pos_right (by exact_mod_cast hdm) hpos

end Erdos51Bridge
