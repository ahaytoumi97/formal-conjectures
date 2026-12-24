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
* `infinite_smooth_shifted_primes_of_preimages`, `infinite_smooth_shifted_primes_of_bound`: if
  for every `K` some preimage of `φ (M ^ K)`, with `M = ∏ P`, has ratio below `ratio M`, then
  there are infinitely many primes `q` with each prime factor of `q - 1` at most an element of
  `P`. A uniform bound `R a ≤ C < ratio M` gives such preimages.
* `MoveFamily.bridge_odd`, `MoveFamily.infinite_smooth_shifted_primes`: the bridge and this
  barrier hold for every family of moves that keep the totient and make odd numbers smaller.
  `MoveFamily.merges_hyp_iff` recovers `MergeFreeHyp`.
* `card_le_of_blocks`, `le_card_primeFactors_of_blocks`, `not_forall_blocks`: each prime
  factor of `Q` blocks at most one of the sizes `2, 4, 8, …` and `3, 5, 7, 11, …`. So a class
  that blocks every size `2 ≤ j ≤ k` needs `⌊log₂ k⌋ + π(k) - 1` prime factors of `Q`, and no
  class blocks every size.
* `exists_blocks`: some class modulo a squarefree `Q` with exactly that many prime factors
  blocks every size `2 ≤ j ≤ k`.
* `not_summable_one_div_prime_residueClass`: the primes of an invertible residue class have a
  divergent reciprocal sum.
* `not_mergeFreeHypSquarefreeUpTo`: for every `k` and `C`, the squarefree hypothesis for merges
  whose blocks have at most `k` prime factors is false.
* `mergeFree_prod_recordSet10`, `lt_of_mergeFreeHypSquarefree'`: for a set `D₁₀` of ten primes
  found by search, `∏ D₁₀` is merge-free, so `MergeFreeHypSquarefree C` needs
  `C > 2.0449808`.
* `mergeFree_prod_smoothShifted`, `infinite_smoothShifted_of_squarefree`: the barrier also
  holds for squarefree numbers. If only finitely many primes `q` have every prime factor of
  `q - 1` at most `y`, the product of the odd ones is squarefree and merge-free. So under
  `MergeFreeHypSquarefree C` there are infinitely many such primes once the odd primes up to `y`
  have ratio above `C`.
* `exists_infinite_smoothShifted_of_squarefree`, `infinite_smoothShifted_seven_of_squarefree`:
  `MergeFreeHypSquarefree C` for any `C` gives infinitely many such primes for some fixed `y`,
  and for `y = 7` when `C < 35 / 16`.
* `prime_of_lucas`: Lucas's test, checked with `powMod`. It proves primes that are too large
  for `norm_num`.
* `mergeFree_prod_recordSet11`, `ratio_recordSet_lt_ratio_recordSet11`: the set
  `D₁₁ = D* ∪ {1470399611987}` is strongly merge-free, with ratio above `2.044975548608` and so
  above `ratio (∏ D*)`.
* `lpCheck_spec`, `lpCover_spec`: verified searches that bound every preimage of a totient `a`
  from below, given a list that contains every prime `p` with `p - 1 ∣ a`.
* `isLeast_prod_recordSet11`, `lt_R_recordSet11`, `exists_lt_R`: `∏ D₁₁` is the least preimage
  of its totient, so `R (φ (∏ D₁₁)) = ratio (∏ D₁₁) > 2.044975548609`. This raises the lower
  bound for `sup R` above `ratio (∏ D*)`.

The file imports only Mathlib and uses no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. The kernel checks `8241` compositeness certificates, the Lucas certificates and the
least-preimage search by `decide +kernel`, which adds no axiom.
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


/-! ## The barrier does not depend on the moves -/

/-- If every prime factor of `M` divides `m`, then `ratio M ≤ ratio m`. -/
theorem ratio_le_ratio_of_primeFactors_subset {M m : ℕ} (hM : M ≠ 0) (hm : m ≠ 0)
    (h : M.primeFactors ⊆ m.primeFactors) : ratio M ≤ ratio m := by
  have hφM : 0 < φ M := Nat.totient_pos.2 (Nat.pos_of_ne_zero hM)
  have hφm : 0 < φ m := Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)
  set A := M.primeFactors
  set E := m.primeFactors \ A
  have hsplit : ∀ f : ℕ → ℕ, ∏ p ∈ m.primeFactors, f p = (∏ p ∈ E, f p) * ∏ p ∈ A, f p :=
    fun f => (Finset.prod_sdiff h).symm
  have h1 : φ M * ∏ p ∈ A, p = M * ∏ p ∈ A, (p - 1) := Nat.totient_mul_prod_primeFactors M
  have h2 : φ m * ((∏ p ∈ E, p) * ∏ p ∈ A, p) =
      m * ((∏ p ∈ E, (p - 1)) * ∏ p ∈ A, (p - 1)) := by
    rw [← hsplit (fun p => p), ← hsplit (fun p => p - 1)]
    exact Nat.totient_mul_prod_primeFactors m
  have hle : ∏ p ∈ E, (p - 1) ≤ ∏ p ∈ E, p := Finset.prod_le_prod fun p _ => Nat.sub_le p 1
  have hpos : 0 < (∏ p ∈ E, p) * ∏ p ∈ A, p :=
    Nat.mul_pos (Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.1 hp).1)
      (Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
  have key : M * φ m ≤ m * φ M := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc M * φ m * ((∏ p ∈ E, p) * ∏ p ∈ A, p)
        = M * (m * ((∏ p ∈ E, (p - 1)) * ∏ p ∈ A, (p - 1))) := by rw [← h2]; ring
      _ ≤ M * (m * ((∏ p ∈ E, p) * ∏ p ∈ A, (p - 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle))
      _ = m * (M * ∏ p ∈ A, (p - 1)) * ∏ p ∈ E, p := by ring
      _ = m * φ M * ((∏ p ∈ E, p) * ∏ p ∈ A, p) := by rw [← h1]; ring
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hφM) (by exact_mod_cast hφm)]
  exact_mod_cast key

/-- **The barrier for preimages.** Let `P` be a finite set of primes and `M = ∏ P`. If, for
every `K`, some preimage of `φ (M ^ K)` has ratio less than `ratio M`, then there are infinitely
many primes `q` such that every prime factor of `q - 1` is at most an element of `P`.

Otherwise let `N` bound these primes and `B = ∏ (q - 1)` over the primes `q ≤ N`. A preimage `m`
of `φ (M ^ (B + 2))` with smaller ratio misses a prime `p ∈ P`. Every prime factor `q` of `m` has
`q - 1 ∣ φ m`, so `q ≤ N`. As `p ∤ m`, the factor `p ^ (B + 1)` of `φ m` divides
`∏ (q - 1)` over the prime factors `q` of `m`, which divides `B`. But `p ^ (B + 1) > B`. -/
theorem infinite_smooth_shifted_primes_of_preimages {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ∀ K : ℕ, ∃ m, φ m = φ ((∏ p ∈ P, p) ^ K) ∧ ratio m < ratio (∏ p ∈ P, p)) :
    {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p}.Infinite := by
  set M := ∏ p ∈ P, p with hMdef
  have hMpos : 0 < M := prod_pos fun p hp => (hP p hp).pos
  -- a prime dividing a power of `M` lies in `P`
  have hmem : ∀ r K : ℕ, r.Prime → r ∣ M ^ K → r ∈ P := by
    intro r K hr hrM
    obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 (hr.dvd_of_dvd_pow hrM)
    rw [(Nat.prime_dvd_prime_iff_eq hr (hP p hp)).1 hrp]
    exact hp
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  set T := (Finset.range (N + 1)).filter Nat.Prime with hT
  set B := ∏ q ∈ T, (q - 1) with hB
  have hBpos : 0 < B :=
    prod_pos fun q hq => by have := (Finset.mem_filter.1 hq).2.two_le; omega
  obtain ⟨m, hφ, hlt⟩ := h (B + 2)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero] at hφ
    exact (Nat.totient_pos.2 (pow_pos hMpos _)).ne' hφ.symm
  -- some `p ∈ P` does not divide `m`
  obtain ⟨p, hpP, hpm⟩ : ∃ p ∈ P, ¬ p ∣ m := by
    by_contra hall
    push Not at hall
    have hsub : M.primeFactors ⊆ m.primeFactors := by
      intro r hr
      have hrP := hmem r 1 (Nat.prime_of_mem_primeFactors hr)
        (by rw [pow_one]; exact Nat.dvd_of_mem_primeFactors hr)
      exact Nat.mem_primeFactors.2 ⟨hP r hrP, hall r hrP, hm0⟩
    exact absurd (ratio_le_ratio_of_primeFactors_subset hMpos.ne' hm0 hsub) (not_le.2 hlt)
  have hp := hP p hpP
  -- `p ^ (B + 1) ∣ φ m`
  have h1 : p ^ (B + 1) ∣ φ m := by
    rw [hφ]
    have hpK : p ^ (B + 2) ∣ M ^ (B + 2) := pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hpP) _
    have := Nat.totient_dvd_of_dvd hpK
    rw [Nat.totient_prime_pow hp (by omega), show B + 2 - 1 = B + 1 by omega] at this
    exact (Dvd.intro _ rfl).trans this
  -- so `p ^ (B + 1)` divides `∏ (q - 1)` over the prime factors `q` of `m`
  have h2 : p ^ (B + 1) ∣ ∏ q ∈ m.primeFactors, (q - 1) := by
    have h3 : p ^ (B + 1) ∣ m * ∏ q ∈ m.primeFactors, (q - 1) := by
      rw [← Nat.totient_mul_prod_primeFactors]
      exact h1.mul_right _
    exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)).dvd_of_dvd_mul_left h3
  -- every prime factor of `m` is a prime `q ≤ N`
  have hsubT : m.primeFactors ⊆ T := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hqφ : q - 1 ∣ φ m := by
      have := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      rwa [Nat.totient_prime hq'] at this
    have hqS : q ∈ {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p} := by
      refine ⟨hq', fun r hr hrq => ?_⟩
      have hrφ : r ∣ φ (M ^ (B + 2)) := hφ ▸ hrq.trans hqφ
      obtain ⟨p', hp', hrp'⟩ := exists_le_of_prime_dvd_totient hr (pow_pos hMpos _).ne' hrφ
      exact ⟨p', hmem p' _ (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp'),
        hrp'⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hN hqS)), hq'⟩
  have h5 : p ^ (B + 1) ≤ B :=
    Nat.le_of_dvd hBpos (h2.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsubT))
  have h6 : B < p ^ (B + 1) :=
    calc B < 2 ^ B := Nat.lt_two_pow_self
      _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p ^ (B + 1) := Nat.pow_le_pow_left hp.two_le _
  omega

/-- The least preimage of a totient `a` has ratio `R a`. -/
theorem ratio_sInf {a : ℕ} (ha : ∃ n, φ n = a) : ratio (sInf {n : ℕ | φ n = a}) = R a := by
  have hmem : φ (sInf {n : ℕ | φ n = a}) = a := Nat.sInf_mem (s := {n : ℕ | φ n = a}) ha
  unfold ratio R
  rw [hmem]

/-- **Bounds on `R` along `φ (M ^ K)` need smooth shifted primes.** -/
theorem infinite_smooth_shifted_primes_of_R_le {C : ℝ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hC : C < ratio (∏ p ∈ P, p)) (hR : ∀ K : ℕ, R (φ ((∏ p ∈ P, p) ^ K)) ≤ C) :
    {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p}.Infinite :=
  infinite_smooth_shifted_primes_of_preimages hP fun K =>
    ⟨sInf {n : ℕ | φ n = φ ((∏ p ∈ P, p) ^ K)},
      Nat.sInf_mem (s := {n : ℕ | φ n = φ ((∏ p ∈ P, p) ^ K)}) ⟨_, rfl⟩,
      (ratio_sInf ⟨_, rfl⟩).trans_lt ((hR K).trans_lt hC)⟩

/-- **A uniform bound on `R` needs smooth shifted primes.** If `R a ≤ C` for every totient `a`,
then every finite set `P` of primes with `ratio (∏ P) > C` gives infinitely many primes `q` such
that every prime factor of `q - 1` is at most an element of `P`. -/
theorem infinite_smooth_shifted_primes_of_bound {C : ℝ}
    (hK : ∀ a : ℕ, (∃ n, φ n = a) → R a ≤ C) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hC : C < ratio (∏ p ∈ P, p)) :
    {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p}.Infinite :=
  infinite_smooth_shifted_primes_of_R_le hP hC fun _ => hK _ ⟨_, rfl⟩

/-- A family of moves on odd numbers. A move keeps the totient, keeps the number odd and makes
it smaller. Merges are one such family (`MoveFamily.merges`); all such moves form the largest
one (`MoveFamily.all`). -/
structure MoveFamily where
  /-- `move n m`: the number `n` may be replaced by `m`. -/
  move : ℕ → ℕ → Prop
  totient_eq : ∀ {n m : ℕ}, move n m → φ m = φ n
  lt : ∀ {n m : ℕ}, move n m → m < n
  odd : ∀ {n m : ℕ}, Odd n → move n m → Odd m

namespace MoveFamily

variable (F : MoveFamily)

/-- A number is irreducible if no move applies to it. -/
def Irreducible (n : ℕ) : Prop := ∀ m, ¬ F.move n m

/-- The hypothesis of `F` with constant `C`: every odd irreducible number has ratio at most
`C`. -/
def Hyp (C : ℝ) : Prop := ∀ n : ℕ, Odd n → F.Irreducible n → ratio n ≤ C

/-- Repeated moves turn every odd `n` into an odd irreducible `m ≤ n` with the same totient. -/
theorem exists_irreducible (n : ℕ) (hn : Odd n) :
    ∃ m, Odd m ∧ m ≤ n ∧ φ m = φ n ∧ F.Irreducible m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : F.Irreducible n
    · exact ⟨n, hn, le_rfl, rfl, h⟩
    · simp only [Irreducible, not_forall, not_not] at h
      obtain ⟨m₁, hm₁⟩ := h
      obtain ⟨m, hmo, hle, hφ, hirr⟩ := ih m₁ (F.lt hm₁) (F.odd hn hm₁)
      exact ⟨m, hmo, hle.trans (F.lt hm₁).le, hφ.trans (F.totient_eq hm₁), hirr⟩

/-- **The bridge for any family of moves.** -/
theorem bridge_odd {C : ℝ} (H : F.Hyp C) {n : ℕ} (hn : Odd n) : R (φ n) ≤ C := by
  obtain ⟨m, hmo, -, hφ, hirr⟩ := F.exists_irreducible n hn
  rw [← hφ]
  exact (R_totient_le_ratio m).trans (H m hmo hirr)

/-- **The barrier holds for every family of moves.** Whatever moves are allowed, the
hypothesis `F.Hyp C` gives infinitely many smooth shifted primes, as in
`infinite_smooth_shifted_primes`. Enlarging the family weakens the hypothesis but cannot
remove this consequence. -/
theorem infinite_smooth_shifted_primes {C : ℝ} (H : F.Hyp C) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hC : C < ratio (∏ p ∈ P, p)) :
    {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → ∃ p ∈ P, r ≤ p}.Infinite := by
  have hModd : Odd (∏ p ∈ P, p) := by
    rw [← Nat.coprime_two_left]
    exact Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2 (hP p hp).2
  exact infinite_smooth_shifted_primes_of_R_le (fun p hp => (hP p hp).1) hC
    fun _ => F.bridge_odd H hModd.pow

/-- Merges as a family of moves. -/
def merges : MoveFamily where
  move n m := ∃ u v : ℕ, ∃ B : Finset ℕ, ∃ s : ℕ → ℕ, IsMerge u v B s ∧ B.Nonempty ∧
    n = u * ∏ g ∈ B, g ∧ m = v * ∏ g ∈ B, (φ g * s g + 1)
  totient_eq := by
    rintro n m ⟨u, v, B, s, hM, -, rfl, rfl⟩
    exact totient_merge hM
  lt := by
    rintro n m ⟨u, v, B, s, hM, hB, rfl, rfl⟩
    exact hM.lt hB
  odd := by
    rintro n m hn ⟨u, v, B, s, hM, -, rfl, rfl⟩
    exact hM.odd_merged hn

theorem merges_irreducible_iff (n : ℕ) : merges.Irreducible n ↔ MergeFree n := by
  constructor
  · intro h u v B s hM hn
    by_contra hB
    exact h _ ⟨u, v, B, s, hM, Finset.nonempty_iff_ne_empty.2 hB, hn, rfl⟩
  · rintro h m ⟨u, v, B, s, hM, hB, hn, rfl⟩
    exact Finset.nonempty_iff_ne_empty.1 hB (h u v B s hM hn)

theorem merges_hyp_iff (C : ℝ) : merges.Hyp C ↔ MergeFreeHyp C := by
  simp only [Hyp, MergeFreeHyp, merges_irreducible_iff]

/-- All moves: an odd `n` may be replaced by any smaller odd `m` with the same totient. The
irreducible odd numbers are the least odd preimages. -/
def all : MoveFamily where
  move n m := Odd m ∧ φ m = φ n ∧ m < n
  totient_eq h := h.2.1
  lt h := h.2.2
  odd _ h := h.1

/-- The irreducible numbers of `all` are the least odd preimages: no odd `m` with the same
totient is smaller. -/
theorem all_irreducible_iff (n : ℕ) :
    all.Irreducible n ↔ ∀ m, Odd m → φ m = φ n → n ≤ m := by
  simp only [Irreducible, all, not_and, not_lt]

end MoveFamily

/-! ## Bounded groups (Theorem 4(a))

A class `c mod Q` *blocks* the size `j` if a prime factor `ℓ` of `Q` divides `1 + (c - 1) ^ j`.
Then `ℓ` divides `1 + ∏ d ∈ G, (d - 1)` for every set `G` of `j` primes `d ≡ c (mod Q)`
(`not_prime_of_blocks`). The key sizes are the powers `2 ^ i` with `i ≥ 1` and the odd primes;
every size `j ≥ 2` is an odd multiple of a key size at most `j`. -/

/-- `c mod Q` blocks the size `j`: a prime factor of `Q` divides `1 + (c - 1) ^ j`. -/
def Blocks (Q c j : ℕ) : Prop := ∃ ℓ, ℓ.Prime ∧ ℓ ∣ Q ∧ ℓ ∣ 1 + (c - 1) ^ j

/-- The key sizes: the powers `2 ^ i` with `i ≥ 1` and the odd primes. -/
def IsKeySize (j : ℕ) : Prop := (∃ i, 1 ≤ i ∧ j = 2 ^ i) ∨ (j.Prime ∧ j ≠ 2)

theorem neg_one_ne_one_of_ne_two {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) : (-1 : ZMod ℓ) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by push_cast; linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

/-- If `x ^ j = -1` modulo an odd prime, `x ≠ -1` and `j` is a key size, then `x` has order
`2 * j`. -/
theorem orderOf_eq_two_mul {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {x : ZMod ℓ} (hx : x ≠ -1)
    {j : ℕ} (hj : IsKeySize j) (h : x ^ j = -1) : orderOf x = 2 * j := by
  have hne := neg_one_ne_one_of_ne_two hℓ
  have hdvd : orderOf x ∣ 2 * j := orderOf_dvd_of_pow_eq_one (by rw [pow_mul', h, neg_one_sq])
  have hnd : ¬ orderOf x ∣ j := by
    intro hd
    apply hne
    rw [← h]
    exact orderOf_dvd_iff_pow_eq_one.1 hd
  rcases hj with ⟨i, hi, rfl⟩ | ⟨hp, hp2⟩
  · rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at hdvd ⊢
    obtain ⟨t, ht, hto⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    rcases Nat.lt_or_ge t (i + 1) with hlt | hge
    · exact absurd (by rw [hto]; exact Nat.pow_dvd_pow 2 (by omega)) hnd
    · rw [hto, show t = i + 1 by omega]
  · obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.1 hdvd
    rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).1 hb with rfl | rfl
    · rw [← hab] at hnd; simp at hnd
    · rw [← hab] at hnd; simp at hnd
    · exfalso
      have hx2 : x ^ 2 = 1 := by
        have := pow_orderOf_eq_one x
        rwa [← hab] at this
      rcases sq_eq_one_iff.1 hx2 with h1 | h1
      · rw [h1, one_pow] at h
        exact hne h.symm
      · exact hx h1
    · rw [← hab]

/-- **Each prime blocks at most one key size.** -/
theorem eq_of_dvd_one_add_pow {ℓ c j₁ j₂ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hc : ¬ ℓ ∣ c)
    (hj₁ : IsKeySize j₁) (hj₂ : IsKeySize j₂) (h₁ : ℓ ∣ 1 + (c - 1) ^ j₁)
    (h₂ : ℓ ∣ 1 + (c - 1) ^ j₂) : j₁ = j₂ := by
  have := Fact.mk hℓ
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact hc (dvd_zero ℓ))
  have hpow : ∀ j, ℓ ∣ 1 + (c - 1) ^ j → ((c : ZMod ℓ) - 1) ^ j = -1 := by
    intro j hj
    have := (ZMod.natCast_eq_zero_iff _ ℓ).2 hj
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sub hc1, Nat.cast_one] at this
    linear_combination this
  have hx : (c : ZMod ℓ) - 1 ≠ -1 := by
    intro hx
    apply hc
    rw [← ZMod.natCast_eq_zero_iff]
    linear_combination hx
  have e₁ := orderOf_eq_two_mul hℓ2 hx hj₁ (hpow j₁ h₁)
  have e₂ := orderOf_eq_two_mul hℓ2 hx hj₂ (hpow j₂ h₂)
  omega

/-- **Theorem 4(a)(i).** Let `Q` be odd and `c` coprime to `Q`. If `c mod Q` blocks every size
in a set `S` of key sizes, then `S` has at most `ω(Q)` elements. -/
theorem card_le_of_blocks {Q c : ℕ} (hQ : Odd Q) (hc : Nat.Coprime c Q) {S : Finset ℕ}
    (hS : ∀ j ∈ S, IsKeySize j) (hb : ∀ j ∈ S, Blocks Q c j) :
    S.card ≤ Q.primeFactors.card := by
  simp only [Blocks] at hb
  choose! f hfp hfQ hfd using hb
  refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ he => ?_)
  · exact Nat.mem_primeFactors.2 ⟨hfp j hj, hfQ j hj, hQ.pos.ne'⟩
  · have hℓ := hfp j₁ hj₁
    have hℓ2 : f j₁ ≠ 2 := fun h2 =>
      (Nat.not_even_iff_odd.2 hQ) (even_iff_two_dvd.2 (by rw [← h2]; exact hfQ j₁ hj₁))
    have hcℓ : ¬ f j₁ ∣ c := fun hd =>
      hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc hd (hfQ j₁ hj₁))
    exact eq_of_dvd_one_add_pow hℓ hℓ2 hcℓ (hS j₁ hj₁) (hS j₂ hj₂) (hfd j₁ hj₁)
      (by rw [he]; exact hfd j₂ hj₂)

/-- The key sizes up to `k`: the powers `2 ^ i ≤ k` with `i ≥ 1`, and the odd primes `p ≤ k`. -/
def keySizes (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 k)).image (2 ^ ·) ∪ (Finset.Icc 3 k).filter Nat.Prime

theorem mem_keySizes {k j : ℕ} (hj : j ∈ keySizes k) : IsKeySize j ∧ 2 ≤ j ∧ j ≤ k := by
  rcases Finset.mem_union.1 hj with h | h
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have hk : k ≠ 0 := by
      rintro rfl
      rw [Nat.log_zero_right] at hi2
      omega
    refine ⟨Or.inl ⟨i, hi1, rfl⟩, ?_, ?_⟩
    · calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    · exact (Nat.pow_le_pow_right (by norm_num) hi2).trans (Nat.pow_log_le_self 2 hk)
  · obtain ⟨h1, hp⟩ := Finset.mem_filter.1 h
    obtain ⟨h3, hk⟩ := Finset.mem_Icc.1 h1
    exact ⟨Or.inr ⟨hp, by omega⟩, by omega, hk⟩

/-- There are `N(k) = ⌊log₂ k⌋ + π(k) - 1` key sizes up to `k`. -/
theorem card_keySizes {k : ℕ} (hk : 2 ≤ k) :
    (keySizes k).card = Nat.log 2 k + Nat.primeCounting k - 1 := by
  have hdisj : Disjoint ((Finset.Icc 1 (Nat.log 2 k)).image (2 ^ ·))
      ((Finset.Icc 3 k).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj1
    obtain ⟨h1, hp⟩ := Finset.mem_filter.1 hj2
    have hi1 := (Finset.mem_Icc.1 hi).1
    have h2 : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
    have h3 := (Finset.mem_Icc.1 h1).1
    omega
  have himg : ((Finset.Icc 1 (Nat.log 2 k)).image (2 ^ ·)).card = Nat.log 2 k := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective le_rfl), Nat.card_Icc]
    omega
  have hprime : ((Finset.Icc 3 k).filter Nat.Prime).card + 1 = Nat.primeCounting k := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have : (Finset.range (k + 1)).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 k).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      constructor
      · rintro ⟨hp1, hp⟩
        by_cases h2 : p = 2
        · exact Or.inl h2
        · exact Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
      · rintro (rfl | ⟨⟨h3, hpk⟩, hp⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, hp⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  rw [keySizes, Finset.card_union_of_disjoint hdisj, himg]
  have : 1 ≤ Nat.log 2 k := Nat.log_pos (by norm_num) hk
  omega

/-- **Theorem 4(a)(i), counting form.** If `c mod Q` blocks every size `2 ≤ j ≤ k`, then `Q` has
at least `N(k) = ⌊log₂ k⌋ + π(k) - 1` prime factors. -/
theorem le_card_primeFactors_of_blocks {Q c k : ℕ} (hQ : Odd Q) (hc : Nat.Coprime c Q)
    (hk : 2 ≤ k) (hb : ∀ j, 2 ≤ j → j ≤ k → Blocks Q c j) :
    Nat.log 2 k + Nat.primeCounting k - 1 ≤ Q.primeFactors.card := by
  rw [← card_keySizes hk]
  exact card_le_of_blocks hQ hc (fun j hj => (mem_keySizes hj).1)
    (fun j hj => hb j (mem_keySizes hj).2.1 (mem_keySizes hj).2.2)

/-- **Theorem 4(a)(i): no class blocks every size.** -/
theorem not_forall_blocks {Q c : ℕ} (hQ : Odd Q) (hc : Nat.Coprime c Q) :
    ¬ ∀ j, 2 ≤ j → Blocks Q c j := by
  intro h
  have hS : ∀ j ∈ (Finset.Icc 1 (Q.primeFactors.card + 1)).image (2 ^ ·),
      IsKeySize j ∧ 2 ≤ j := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have hi1 := (Finset.mem_Icc.1 hi).1
    refine ⟨Or.inl ⟨i, hi1, rfl⟩, ?_⟩
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
  have := card_le_of_blocks hQ hc (fun j hj => (hS j hj).1) (fun j hj => h j (hS j hj).2)
  rw [Finset.card_image_of_injective _ (Nat.pow_right_injective le_rfl), Nat.card_Icc] at this
  omega

/-- Every size `2 ≤ j ≤ k` is an odd multiple of a key size up to `k`. -/
theorem exists_keySize_dvd {k j : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    ∃ s ∈ keySizes k, ∃ m, Odd m ∧ j = s * m := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, one_mul] at hj2 hjk ⊢
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    obtain ⟨t, ht⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, ?_, t, ?_, ht⟩
    · have h2 : m.minFac ≠ 2 := fun h => (Nat.not_even_iff_odd.2 hm)
        (even_iff_two_dvd.2 (by rw [← h]; exact Nat.minFac_dvd m))
      have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
      have h3 : 3 ≤ m.minFac := by have := hp.two_le; omega
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h3, hle.trans hjk⟩, hp⟩)
    · rw [ht] at hm
      exact (Nat.odd_mul.1 hm).2
  · refine ⟨2 ^ a, ?_, m, hm, rfl⟩
    apply Finset.mem_union_left
    refine Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.le_mul_of_pos_right _ hm.pos) hjk)

/-- For a prime `ℓ` and `d ∣ ℓ - 1`, some element of `ZMod ℓ` has order `d`. -/
theorem exists_orderOf_eq {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} (hd : d ∣ ℓ - 1) :
    ∃ x : ZMod ℓ, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨e, he⟩ := hd
  have hℓ1 : ℓ - 1 ≠ 0 := by have := (Fact.out : ℓ.Prime).two_le; omega
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hℓ1 he
  refine ⟨((g ^ e : (ZMod ℓ)ˣ) : ZMod ℓ), ?_⟩
  rw [orderOf_units, orderOf_pow_of_dvd he0 (by rw [hg, he]; exact dvd_mul_left e d), hg, he,
    Nat.mul_div_cancel d (Nat.pos_of_ne_zero he0)]

/-- An element of order `2 * s` of `ZMod ℓ` satisfies `x ^ s = -1`. -/
theorem pow_eq_neg_one_of_orderOf {ℓ : ℕ} [Fact ℓ.Prime] {x : ZMod ℓ} {s : ℕ} (hs : 0 < s)
    (hx : orderOf x = 2 * s) : x ^ s = -1 := by
  have h1 : (x ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hx, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.1 h1 with h | h
  · have := orderOf_dvd_of_pow_eq_one h
    rw [hx] at this
    have := Nat.le_of_dvd hs this
    omega
  · exact h

theorem two_mem_keySizes {k : ℕ} (hk : 2 ≤ k) : 2 ∈ keySizes k :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl,
    Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; exact hk)⟩, by norm_num⟩)

/-- **Theorem 4(a)(ii).** For every `k ≥ 2` there are an odd squarefree `Q` with exactly
`N(k) = ⌊log₂ k⌋ + π(k) - 1` prime factors and a class `c mod Q` that blocks every size
`2 ≤ j ≤ k`. The primes of `Q` are taken `≡ 1 (mod 2 * k!)`, which needs no Dirichlet theorem. -/
theorem exists_blocks {k : ℕ} (hk : 2 ≤ k) :
    ∃ Q c : ℕ, Odd Q ∧ Squarefree Q ∧ Nat.Coprime c Q ∧
      Q.primeFactors.card = Nat.log 2 k + Nat.primeCounting k - 1 ∧
      ∀ j, 2 ≤ j → j ≤ k → Blocks Q c j := by
  have hM : 2 * k ! ≠ 0 := by positivity
  have hA := Nat.infinite_setOfPred_prime_modEq_one hM
  set e := hA.natEmbedding
  set ℓ : ℕ → ℕ := fun s => ((e s : {p | p.Prime ∧ p ≡ 1 [MOD 2 * k !]}) : ℕ) with hℓdef
  have hℓp : ∀ s, (ℓ s).Prime := fun s => (e s).2.1
  have hℓinj : Function.Injective ℓ := fun a b h => e.injective (Subtype.ext h)
  have hℓdvd : ∀ s, 2 * k ! ∣ ℓ s - 1 := fun s =>
    (Nat.modEq_iff_dvd' (hℓp s).one_lt.le).1 (e s).2.2.symm
  have hℓ2 : ∀ s, ℓ s ≠ 2 := by
    intro s h
    have h1 := hℓdvd s
    rw [h] at h1
    have h2 : 2 * k ! ≤ 1 := Nat.le_of_dvd (by norm_num) h1
    have h3 : 1 ≤ k ! := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    omega
  have hx : ∀ s ∈ keySizes k, ∃ r : ℕ,
      (r : ZMod (ℓ s)) ^ s = -1 ∧ (r : ZMod (ℓ s)) ≠ -1 := by
    intro s hs
    have := Fact.mk (hℓp s)
    obtain ⟨-, hs2, hsk⟩ := mem_keySizes hs
    have hd : 2 * s ∣ ℓ s - 1 :=
      (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial (by omega) hsk)).trans (hℓdvd s)
    obtain ⟨x, hxo⟩ := exists_orderOf_eq hd
    refine ⟨x.val, ?_, ?_⟩
    · rw [ZMod.natCast_zmod_val]
      exact pow_eq_neg_one_of_orderOf (by omega) hxo
    · rw [ZMod.natCast_zmod_val]
      intro h
      have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [h, neg_one_sq])
      rw [hxo] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
  choose! r hr1 hr2 using hx
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset (fun s => 1 + r s) ℓ (keySizes k)
    (fun s _ => (hℓp s).ne_zero)
    (fun a _ b _ hab => (Nat.coprime_primes (hℓp a) (hℓp b)).2 fun h => hab (hℓinj h))
  have hcz : ∀ s ∈ keySizes k, (c : ZMod (ℓ s)) = 1 + (r s : ZMod (ℓ s)) := by
    intro s hs
    rw [(ZMod.natCast_eq_natCast_iff c (1 + r s) (ℓ s)).2 (hc s hs)]
    push_cast
    ring
  have hcd : ∀ s ∈ keySizes k, ¬ ℓ s ∣ c := by
    intro s hs hd
    apply hr2 s hs
    have := (ZMod.natCast_eq_zero_iff c (ℓ s)).2 hd
    rw [hcz s hs] at this
    linear_combination this
  have hc1 : 1 ≤ c :=
    Nat.one_le_iff_ne_zero.2 fun h => hcd 2 (two_mem_keySizes hk) (by rw [h]; exact dvd_zero _)
  set T := (keySizes k).image ℓ with hT
  have hTp : ∀ p ∈ T, p.Prime := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact hℓp s
  refine ⟨∏ p ∈ T, p, c, ?_, squarefree_prod_primes hTp, ?_, ?_, ?_⟩
  · rw [← Nat.coprime_two_left]
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
    exact (Nat.coprime_primes Nat.prime_two (hℓp s)).2 (hℓ2 s).symm
  · refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
    exact ((Nat.Prime.coprime_iff_not_dvd (hℓp s)).2 (hcd s hs)).symm
  · rw [Nat.primeFactors_prod hTp, Finset.card_image_of_injective _ hℓinj, card_keySizes hk]
  · intro j hj2 hjk
    obtain ⟨s, hs, m, hm, rfl⟩ := exists_keySize_dvd hj2 hjk
    refine ⟨ℓ s, hℓp s, Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem ℓ hs), ?_⟩
    have := Fact.mk (hℓp s)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sub hc1,
      Nat.cast_one, hcz s hs, add_sub_cancel_left, pow_mul, hr1 s hs, hm.neg_one_pow]
    ring

/-- The class `88 mod 595` blocks the sizes `2`, `3`, `4` and `6`, through the primes `5`, `7`,
`17` and `5`. With `N 4 = 3 = ω(595)` it is an example for `exists_blocks` with `k = 4`. -/
theorem blocks_88_595 :
    Blocks 595 88 2 ∧ Blocks 595 88 3 ∧ Blocks 595 88 4 ∧ Blocks 595 88 6 :=
  ⟨⟨5, by norm_num, by norm_num, by norm_num⟩, ⟨7, by norm_num, by norm_num, by norm_num⟩,
    ⟨17, by norm_num, by norm_num, by norm_num⟩, ⟨5, by norm_num, by norm_num, by norm_num⟩⟩

/-- **Blocked groups give composite candidates.** If `c mod Q` blocks the size `j ≥ 1` and `G`
is a set of `j` numbers `d ≡ c (mod Q)` with `d > Q`, then `1 + ∏ d ∈ G, (d - 1)` is not
prime. -/
theorem not_prime_of_blocks {Q c j : ℕ} (hb : Blocks Q c j) (hQ : Q ≠ 0) (hj : 1 ≤ j)
    {G : Finset ℕ} (hG : G.card = j) (hGc : ∀ d ∈ G, d ≡ c [MOD Q]) (hGQ : ∀ d ∈ G, Q < d) :
    ¬ (∏ d ∈ G, (d - 1) + 1).Prime := by
  obtain ⟨ℓ, hℓ, hℓQ, hℓd⟩ := hb
  have := Fact.mk hℓ
  have hc1 : 1 ≤ c := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [h, Nat.zero_sub, zero_pow (by omega), add_zero] at hℓd
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 hℓd)
  have hdvd : ℓ ∣ ∏ d ∈ G, (d - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hℓd ⊢
    have hd : ∀ d ∈ G, ((d - 1 : ℕ) : ZMod ℓ) = (c : ZMod ℓ) - 1 := by
      intro d hd
      have h1 : 1 ≤ d := by have := hGQ d hd; omega
      rw [Nat.cast_sub h1, Nat.cast_one,
        (ZMod.natCast_eq_natCast_iff d c ℓ).2 ((hGc d hd).of_dvd hℓQ)]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_prod, Finset.prod_congr rfl hd,
      Finset.prod_const, hG]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sub hc1, Nat.cast_one] at hℓd
    linear_combination hℓd
  intro hp
  have heq := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 hdvd
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
  have h1 : d₀ - 1 ≤ ∏ d ∈ G, (d - 1) :=
    Finset.single_le_prod (f := fun d => d - 1) (fun d hd => by have := hGQ d hd; omega) hd₀
  have h2 : ℓ ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hℓQ
  have h3 := hGQ d₀ hd₀
  omega

/-- `n` has no merge whose blocks have at most `k` prime factors each. -/
def MergeFreeUpTo (k n : ℕ) : Prop :=
  ∀ u v : ℕ, ∀ B : Finset ℕ, ∀ s : ℕ → ℕ, IsMerge u v B s → n = u * ∏ g ∈ B, g →
    (∀ g ∈ B, g.primeFactors.card ≤ k) → B = ∅

theorem MergeFree.mergeFreeUpTo {n : ℕ} (h : MergeFree n) (k : ℕ) : MergeFreeUpTo k n :=
  fun u v B s hM hn _ => h u v B s hM hn

/-- A block of a merge of a product of distinct primes is a product of at least two of them, and
its new prime is `1 + ∏ (d - 1)` over them. -/
theorem IsMerge.block_of_prod_primes {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime) {u v : ℕ}
    {B : Finset ℕ} {s : ℕ → ℕ} (hM : IsMerge u v B s) (hn : ∏ d ∈ D, d = u * ∏ g ∈ B, g)
    {g : ℕ} (hg : g ∈ B) :
    g.primeFactors ⊆ D ∧ 2 ≤ g.primeFactors.card ∧
      (∏ d ∈ g.primeFactors, (d - 1) + 1).Prime := by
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
  exact ⟨hsub, hcard, hq⟩

/-- **Bounded merges stop on a blocked class.** If `c mod Q` blocks every size `2 ≤ j ≤ k`,
then the product of any finite set of primes `d ≡ c (mod Q)` with `d > Q` has no merge whose
blocks have at most `k` prime factors. -/
theorem mergeFreeUpTo_prod {Q c k : ℕ} (hQ : Q ≠ 0) (hb : ∀ j, 2 ≤ j → j ≤ k → Blocks Q c j)
    {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime) (hDc : ∀ d ∈ D, d ≡ c [MOD Q])
    (hDQ : ∀ d ∈ D, Q < d) : MergeFreeUpTo k (∏ d ∈ D, d) := by
  intro u v B s hM hn hk
  by_contra hB
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hB
  obtain ⟨hsub, hcard, hq⟩ := hM.block_of_prod_primes hD hn hg
  exact not_prime_of_blocks (hb _ hcard (hk g hg)) hQ (by omega) rfl
    (fun d hd => hDc d (hsub hd)) (fun d hd => hDQ d (hsub hd)) hq

/-! ### Primes in a progression -/

open ArithmeticFunction in
/-- **The primes of a progression have a divergent reciprocal sum.** Let `a` be a unit modulo
`q`. Mathlib proves that `Λ n / n` over the primes `n ≡ a (mod q)` is not summable
(`ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div`). The same lower bound for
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

theorem one_add_inv_le_ratio {d : ℕ} (hd : d.Prime) : 1 + 1 / (d : ℝ) ≤ ratio d := by
  rw [ratio, Nat.totient_prime hd, Nat.cast_sub hd.one_lt.le, Nat.cast_one]
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd.two_le
  rw [le_div_iff₀ (by linarith)]
  have h : (1 + 1 / (d : ℝ)) * (d - 1) = d - 1 / d := by field_simp; ring
  rw [h]
  have : 0 < 1 / (d : ℝ) := one_div_pos.2 (by linarith)
  linarith

/-- **Theorem 4(a), last claim.** For every `k` and `C`, some odd squarefree `n` with
`ratio n > C` has no merge whose blocks have at most `k` prime factors: take the primes above
`Q` in a class `c mod Q` that blocks every size up to `k`, enough of them for their reciprocal
sum to exceed `C`. -/
theorem exists_mergeFreeUpTo (k : ℕ) (C : ℝ) :
    ∃ n, Odd n ∧ Squarefree n ∧ MergeFreeUpTo k n ∧ C < ratio n := by
  obtain ⟨Q, c, hQ, -, hc, -, hb⟩ := exists_blocks (le_max_right k 2)
  have hQ0 : Q ≠ 0 := hQ.pos.ne'
  have hQ3 : 3 ≤ Q := by
    obtain ⟨ℓ, hℓ, hℓQ, -⟩ := hb 2 le_rfl (le_max_right k 2)
    have h1 := Nat.le_of_dvd hQ.pos hℓQ
    have h2 := hℓ.two_le
    have h3 : Q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hQ) even_two
    omega
  have : NeZero Q := ⟨hQ0⟩
  have ha : IsUnit (c : ZMod Q) := (ZMod.isUnit_iff_coprime c Q).2 hc
  have hns := not_summable_one_div_prime_residueClass ha
  set g : ℕ → ℝ := fun n =>
    if n.Prime ∧ (n : ZMod Q) = c ∧ Q < n then (1 : ℝ) / n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg]
    split_ifs
    · positivity
    · exact le_rfl
  have hgns : ¬ Summable g := by
    intro hgs
    apply hns
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (hgs.add (summable_of_ne_finset_zero (s := Finset.range (Q + 1))
        (f := fun n => if n ≤ Q then (1 : ℝ) else 0) fun n hn => ?_))
    · split_ifs
      · positivity
      · exact le_rfl
    · by_cases hnQ : n ≤ Q
      · have h1 : (if n.Prime ∧ (n : ZMod Q) = c then (1 : ℝ) / n else 0) ≤ 1 := by
          split_ifs with h
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h.1.one_lt.le
            exact div_le_one_of_le₀ this (by linarith)
          · exact zero_le_one
        rw [ite_eq_left hnQ]
        linarith [hg0 n]
      · rw [ite_eq_right hnQ, add_zero]
        simp only [hg]
        by_cases h : n.Prime ∧ (n : ZMod Q) = c
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, by omega⟩]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    · have : ¬ n ≤ Q := fun h => hn (Finset.mem_range.2 (by omega))
      simp [this]
  obtain ⟨M, hM⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg hg0).1 hgns).eventually_ge_atTop
    C).exists
  set D := (Finset.range M).filter fun n : ℕ => n.Prime ∧ (n : ZMod Q) = c ∧ Q < n with hDdef
  have hD : ∀ d ∈ D, d.Prime := fun d hd => (Finset.mem_filter.1 hd).2.1
  have hDc : ∀ d ∈ D, d ≡ c [MOD Q] := fun d hd =>
    (ZMod.natCast_eq_natCast_iff d c Q).1 (Finset.mem_filter.1 hd).2.2.1
  have hDQ : ∀ d ∈ D, Q < d := fun d hd => (Finset.mem_filter.1 hd).2.2.2
  have hsum : ∑ i ∈ Finset.range M, g i = ∑ d ∈ D, 1 / (d : ℝ) := by
    rw [hDdef, Finset.sum_filter]
  refine ⟨∏ d ∈ D, d, ?_, squarefree_prod_primes hD,
    mergeFreeUpTo_prod hQ0 (fun j hj2 hjk => hb j hj2 (hjk.trans (le_max_left k 2))) hD hDc hDQ,
    ?_⟩
  · rw [← Nat.coprime_two_left]
    refine Nat.Coprime.prod_right fun d hd => ?_
    have := hDQ d hd
    exact (Nat.coprime_primes Nat.prime_two (hD d hd)).2 (by omega)
  · have hpw : (D : Set ℕ).Pairwise fun i j => Nat.Coprime i j :=
      fun i hi j hj hij => (Nat.coprime_primes (hD i hi) (hD j hj)).2 hij
    rw [ratio_prod D (fun d => d) hpw]
    calc C ≤ ∑ d ∈ D, 1 / (d : ℝ) := hsum ▸ hM
      _ < 1 + ∑ d ∈ D, 1 / (d : ℝ) := by linarith
      _ ≤ ∏ d ∈ D, (1 + 1 / (d : ℝ)) := one_add_sum_le_prod fun d _ => by positivity
      _ ≤ ∏ d ∈ D, ratio d :=
          Finset.prod_le_prod₀ (fun d _ => by positivity) fun d hd => one_add_inv_le_ratio (hD d hd)

/-- The hypothesis `H_sf(C)` for merges whose blocks have at most `k` prime factors. -/
def MergeFreeHypSquarefreeUpTo (k : ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → MergeFreeUpTo k n → ratio n ≤ C

/-- **Bounded blocks cannot carry the bridge.** For every `k` and `C`, the hypothesis
`H_sf(C)` for merges whose blocks have at most `k` primes is false. -/
theorem not_mergeFreeHypSquarefreeUpTo (k : ℕ) (C : ℝ) : ¬ MergeFreeHypSquarefreeUpTo k C := by
  intro H
  obtain ⟨n, hn, hsq, hmf, hC⟩ := exists_mergeFreeUpTo k C
  exact absurd (H n hn hsq hmf) (not_le.2 hC)

/-! ## A larger constant

An exhaustive search over the sets `{3, 5} ∪ E`, with every prime of `E` congruent to `2`
modulo `15` and at most `10 ^ 6`, finds exactly one strongly merge-free set with ratio above
`ratio (∏ D*)`: `{3, 5, 17, 47, 347, 1187, 1367, 5387, 378977}`. Exactly one prime in
`[10 ^ 7, 10 ^ 8]` extends it. -/

/-- The set `D₁₀`. Its product is merge-free (`mergeFree_prod_recordSet10`), with ratio
`2.0449808154…`, above `ratio (∏ D*) = 2.0449755486…`. It is not the least preimage of its
totient, so it does not raise the lower bound for `sup R`. -/
def recordSet10 : Finset ℕ := {3, 5, 17, 47, 347, 1187, 1367, 5387, 378977, 57998597}

set_option maxRecDepth 4000 in
theorem recordSet10_prime : ∀ d ∈ recordSet10, d.Prime := by
  simp only [recordSet10, Finset.mem_insert, Finset.mem_singleton]
  rintro d (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Prime factors for the certificates of `recordSet10_cert`. -/
def recordFactors10 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 127, 149, 167, 179, 181, 211, 227, 233, 239, 241, 257, 263, 313, 331, 373, 389,
   409, 419, 439, 457, 461, 503, 619, 659, 673, 691, 1049, 1063, 1229, 1307, 1319, 1607, 1783,
   2029, 2179, 2621, 2753, 4373, 4513, 4909, 4957, 5351, 5639, 6173, 6971, 7027, 7193, 7283, 7369,
   7879, 8263, 10037, 10337, 13267, 13697, 14369, 15359, 18287, 24593, 25673, 26693, 29501, 32251,
   47251, 51859, 52963, 160141, 241511, 289721, 347951, 447701]

/-- Each number `1 + ∏ d ∈ G, (d - 1)` with `G ⊆ D₁₀` and `|G| ≥ 2` has a certificate. The
kernel checks all `1013` of them: `1000` have a factor in `recordFactors10`, and `13` have the
Fermat witness `2`. -/
theorem recordSet10_cert : ∀ G ∈ recordSet10.powerset, 2 ≤ G.card →
    compositeCert recordFactors10 (∏ d ∈ G, (d - 1) + 1) = true := by
  decide +kernel

/-- **`∏ D₁₀` is merge-free.** -/
theorem mergeFree_prod_recordSet10 : MergeFree (∏ d ∈ recordSet10, d) :=
  mergeFree_prod_of_strongly recordSet10_prime fun _ hG h2 =>
    not_prime_of_compositeCert (recordSet10_cert _ (Finset.mem_powerset.2 hG) h2)

/-- `ratio (∏ D₁₀) > 2.0449808`. Its value is `2.0449808154…`. -/
theorem lt_ratio_recordSet10 : (2.0449808 : ℝ) < ratio (∏ d ∈ recordSet10, d) := by
  have hφ : φ (∏ d ∈ recordSet10, d) = ∏ d ∈ recordSet10, (d - 1) := by
    rw [totient_prod _ _ fun d hd d' hd' hne =>
      (Nat.coprime_primes (recordSet10_prime d hd) (recordSet10_prime d' hd')).2 hne]
    exact Finset.prod_congr rfl fun d hd => Nat.totient_prime (recordSet10_prime d hd)
  rw [ratio, hφ]
  simp only [recordSet10]
  norm_num

/-- **A larger constant.** `MergeFreeHypSquarefree C` needs `C > 2.0449808`. -/
theorem lt_of_mergeFreeHypSquarefree' {C : ℝ} (H : MergeFreeHypSquarefree C) :
    2.0449808 < C := by
  refine lt_ratio_recordSet10.trans_le (H _ ?_ (squarefree_prod_primes recordSet10_prime)
    mergeFree_prod_recordSet10)
  simp only [recordSet10]
  decide


/-! ## The barrier for squarefree numbers -/

/-- The primes `q` such that every prime factor of `q - 1` is at most `y`. -/
def smoothShifted (y : ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ q - 1 → r ≤ y}

/-- **Finitely many smooth shifted primes would give a merge-free number.** If only finitely
many primes `q` have every prime factor of `q - 1` at most `y`, the product of the odd ones is
merge-free. A merge of this squarefree number is pure, and its new prime `q = φ g + 1` has
`q - 1 = ∏ (p - 1)` over the primes `p ∣ g`. So `q` is again an odd smooth shifted prime, and it
divides the number. -/
theorem mergeFree_prod_smoothShifted {y : ℕ} (hfin : (smoothShifted y).Finite) :
    MergeFree (∏ q ∈ hfin.toFinset.filter Odd, q) := by
  set D := hfin.toFinset.filter Odd with hD
  have hmemD : ∀ d, d ∈ D ↔ d ∈ smoothShifted y ∧ Odd d := fun d => by
    rw [hD, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hDprime : ∀ d ∈ D, d.Prime := fun d hd => ((hmemD d).1 hd).1.1
  have hDodd : Odd (∏ q ∈ D, q) := by
    rw [← Nat.coprime_two_left]
    exact Nat.Coprime.prod_right fun d hd => Nat.coprime_two_left.2 ((hmemD d).1 hd).2
  rw [mergeFree_iff hDodd]
  intro u g v t hn _ hg _ hvt hsupp hq
  have hsq := squarefree_prod_primes hDprime
  have hn0 : ∏ q ∈ D, q ≠ 0 := Finset.prod_ne_zero_iff.2 fun d hd => (hDprime d hd).ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hn
    exact hn0 hn
  have husq : Squarefree u := hsq.squarefree_of_dvd (hn ▸ Dvd.intro _ rfl)
  -- `u` is squarefree and `v` has the same prime factors, so nothing is absorbed
  have ht : t = 1 := by
    by_contra ht1
    obtain ⟨r, hr, hrt⟩ := Nat.exists_prime_and_dvd ht1
    have hru : r ∣ u := hrt.trans (Dvd.intro_left _ hvt)
    have hrv : r ∣ v := by
      have hmem : r ∈ u.primeFactors := Nat.mem_primeFactors.2 ⟨hr, hru, hu0⟩
      rw [← hsupp] at hmem
      exact Nat.dvd_of_mem_primeFactors hmem
    have hrr : r * r ∣ u := hvt ▸ Nat.mul_dvd_mul hrv hrt
    exact hr.one_lt.ne' (Nat.isUnit_iff.1 (husq r hrr))
  subst ht
  rw [mul_one] at hq ⊢
  have hgdvd : g ∣ ∏ q ∈ D, q := hn ▸ Dvd.intro_left _ rfl
  have hgsq : Squarefree g := hsq.squarefree_of_dvd hgdvd
  have hprod : ∏ p ∈ g.primeFactors, p = g := Nat.prod_primeFactors_of_squarefree hgsq
  have hφ : φ g = ∏ p ∈ g.primeFactors, (p - 1) := by
    have := Nat.totient_mul_prod_primeFactors g
    rw [hprod, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hsub : g.primeFactors ⊆ D := by
    have := Nat.primeFactors_mono hgdvd hn0
    rwa [Nat.primeFactors_prod hDprime] at this
  -- the new prime is an odd smooth shifted prime
  have hqS : φ g + 1 ∈ smoothShifted y := by
    refine ⟨hq, fun r hr hrq => ?_⟩
    rw [Nat.add_sub_cancel, hφ] at hrq
    obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hrq
    exact ((hmemD p).1 (hsub hp)).1.2 r hr hrp
  have hgodd : Odd g := hDodd.of_dvd_nat hgdvd
  have hg2 : 2 < g := by
    obtain ⟨k, hk⟩ := hgodd
    omega
  have hqodd : Odd (φ g + 1) := (Nat.totient_even hg2).add_one
  exact Finset.dvd_prod_of_mem _ ((hmemD _).2 ⟨hqS, hqodd⟩)

/-- **The squarefree hypothesis needs smooth shifted primes.** Under
`MergeFreeHypSquarefree C`, if the odd primes up to `y` have ratio above `C`, then there are
infinitely many primes `q` such that every prime factor of `q - 1` is at most `y`. Otherwise
the product of the odd such primes is merge-free (`mergeFree_prod_smoothShifted`), and its
ratio is at least that of the odd primes up to `y`, which are among them. -/
theorem infinite_smoothShifted_of_squarefree {C : ℝ} (H : MergeFreeHypSquarefree C) {y : ℕ}
    (hC : C < ratio (∏ p ∈ (Finset.range (y + 1)).filter (fun p => p.Prime ∧ Odd p), p)) :
    (smoothShifted y).Infinite := by
  intro hfin
  set D := hfin.toFinset.filter Odd with hD
  set P := (Finset.range (y + 1)).filter (fun p => p.Prime ∧ Odd p) with hPdef
  have hmemD : ∀ d, d ∈ D ↔ d ∈ smoothShifted y ∧ Odd d := fun d => by
    rw [hD, Finset.mem_filter, Set.Finite.mem_toFinset]
  have hDprime : ∀ d ∈ D, d.Prime := fun d hd => ((hmemD d).1 hd).1.1
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hDodd : Odd (∏ q ∈ D, q) := by
    rw [← Nat.coprime_two_left]
    exact Nat.Coprime.prod_right fun d hd => Nat.coprime_two_left.2 ((hmemD d).1 hd).2
  have hsub : P ⊆ D := by
    intro p hp
    obtain ⟨hpy, hp, hpo⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_range] at hpy
    refine (hmemD p).2 ⟨⟨hp, fun r _ hrp => ?_⟩, hpo⟩
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hrp
    omega
  have hle : ratio (∏ p ∈ P, p) ≤ ratio (∏ q ∈ D, q) := by
    apply ratio_le_ratio_of_primeFactors_subset
      (Finset.prod_ne_zero_iff.2 fun p hp => (hPprime p hp).ne_zero)
      (Finset.prod_ne_zero_iff.2 fun d hd => (hDprime d hd).ne_zero)
    rw [Nat.primeFactors_prod hPprime, Nat.primeFactors_prod hDprime]
    exact hsub
  have := H _ hDodd (squarefree_prod_primes hDprime) (mergeFree_prod_smoothShifted hfin)
  linarith

/-- **The hypothesis `H_sf(C)` implies an open problem.** If `MergeFreeHypSquarefree C` holds
for some `C`, then for some `y` there are infinitely many primes `q` such that every prime
factor of `q - 1` is at most `y`. The reciprocals of the odd primes have a divergent sum, so
the odd primes up to some `y` have ratio above `C`. -/
theorem exists_infinite_smoothShifted_of_squarefree {C : ℝ} (H : MergeFreeHypSquarefree C) :
    ∃ y, (smoothShifted y).Infinite := by
  have hns := not_summable_one_div_prime_residueClass (q := 2) (a := 1) isUnit_one
  set f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 2) = 1 then (1 : ℝ) / n else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [hf]
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨M, hM⟩ :=
    (((not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).1 hns).eventually_ge_atTop C).exists
  refine ⟨M, infinite_smoothShifted_of_squarefree H ?_⟩
  set P := (Finset.range (M + 1)).filter (fun p => p.Prime ∧ Odd p) with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hsum : ∑ i ∈ Finset.range M, f i ≤ ∑ p ∈ P, 1 / (p : ℝ) := by
    rw [hf, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
    obtain ⟨hnM, hn, hn2⟩ := Finset.mem_filter.1 hn
    rw [Finset.mem_range] at hnM
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn, ZMod.natCast_eq_one_iff_odd.1 hn2⟩
  have hpw : (P : Set ℕ).Pairwise fun i j => Nat.Coprime i j :=
    fun i hi j hj hij => (Nat.coprime_primes (hP i hi) (hP j hj)).2 hij
  rw [ratio_prod P (fun p => p) hpw]
  calc C ≤ ∑ p ∈ P, 1 / (p : ℝ) := hM.trans hsum
    _ < 1 + ∑ p ∈ P, 1 / (p : ℝ) := by linarith
    _ ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) := one_add_sum_le_prod fun p _ => by positivity
    _ ≤ ∏ p ∈ P, ratio p :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => one_add_inv_le_ratio (hP p hp)

/-- **Primes `2 ^ a 3 ^ b 5 ^ c 7 ^ d + 1`.** `MergeFreeHypSquarefree C` with `C < 35 / 16`
needs infinitely many primes `q` such that every prime factor of `q - 1` is at most `7`. The
constant `35 / 16` is the ratio of `3 · 5 · 7`. -/
theorem infinite_smoothShifted_seven_of_squarefree {C : ℝ} (H : MergeFreeHypSquarefree C)
    (hC : C < 35 / 16) : (smoothShifted 7).Infinite := by
  refine infinite_smoothShifted_of_squarefree H (hC.trans_le ?_)
  set P := (Finset.range (7 + 1)).filter (fun p => p.Prime ∧ Odd p) with hPdef
  set T : Finset ℕ := {3, 5, 7} with hTdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hsub : T ⊆ P := by
    intro p hp
    have hpT := hp
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hp
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hT p hpT, ?_⟩
    rcases hp with rfl | rfl | rfl <;> decide
  have hle := ratio_le_ratio_of_primeFactors_subset
    (Finset.prod_ne_zero_iff.2 fun p hp => (hT p hp).ne_zero)
    (Finset.prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero)
    (by rw [Nat.primeFactors_prod hT, Nat.primeFactors_prod hP]; exact hsub)
  have hpwT : (T : Set ℕ).Pairwise fun i j => Nat.Coprime i j :=
    fun i hi j hj hij => (Nat.coprime_primes (hT i hi) (hT j hj)).2 hij
  rw [ratio_prod T (fun p => p) hpwT] at hle
  have hr : ∀ p : ℕ, p.Prime → ratio p = p / (p - 1 : ℝ) := fun p hp => by
    rw [ratio, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have h357 : ∏ p ∈ T, ratio p = 35 / 16 := by
    rw [hTdef, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, hr 3 (by norm_num), hr 5 (by norm_num), hr 7 (by norm_num)]
    norm_num
  rw [← h357]
  exact hle

/-! ## Primality certificates -/

/-- **Lucas's test, checked with `powMod`.** Let `p - 1 = ∏ f ^ e` over a list of pairs
`(f, e)` with every `f` prime. If `a ^ (p - 1) % p = 1` and `a ^ ((p - 1) / f) % p ≠ 1` for every
`f`, then `p` is prime (`lucas_primality`). -/
theorem prime_of_lucas {p a : ℕ} (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (hprod : (fs.map fun x => x.1 ^ x.2).prod = p - 1) (hfs : ∀ x ∈ fs, x.1.Prime)
    (h1 : powMod a (p - 1) p = 1) (h2 : ∀ x ∈ fs, powMod a ((p - 1) / x.1) p ≠ 1) :
    p.Prime := by
  have key : ∀ e, (a : ZMod p) ^ e = 1 ↔ powMod a e p = 1 := by
    intro e
    have h := ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p
    rw [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt (by omega : 1 < p)] at h
    rw [h, powMod_eq]
  refine lucas_primality p (a : ZMod p) ((key _).2 h1) fun q hq hqd => ?_
  rw [Ne, key]
  rw [← hprod] at hqd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  rw [(Nat.prime_dvd_prime_iff_eq hq (hfs x hx)).1 (hq.dvd_of_dvd_pow hqy)]
  exact h2 x hx

theorem prime_3168964681 : Nat.Prime 3168964681 :=
  prime_of_lucas (a := 76) [(2, 3), (3, 1), (5, 1), (7, 1), (3772577, 1)]
    (by norm_num) (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_735199805993 : Nat.Prime 735199805993 :=
  prime_of_lucas (a := 3) [(2, 3), (29, 1), (3168964681, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [by norm_num, by norm_num, prime_3168964681])
    (by decide +kernel) (by decide +kernel)

theorem prime_1470399611987 : Nat.Prime 1470399611987 :=
  prime_of_lucas (a := 2) [(2, 1), (735199805993, 1)] (by norm_num) (by norm_num)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [by norm_num, prime_735199805993])
    (by decide +kernel) (by decide +kernel)

/-! ## A record above `D*`

A search over the safe primes `p ≡ 47 (mod 60)` up to `10 ^ 13` finds primes `p` such that
`D* ∪ {p}` is strongly merge-free and its product is the least preimage of its totient. The
smallest is `p = 1470399611987`. The next section proves in Lean that the product is the least
preimage. -/

/-- The set `D₁₁ = D* ∪ {1470399611987}`. -/
def recordSet11 : Finset ℕ := insert 1470399611987 recordSet

theorem recordSet11_prime : ∀ d ∈ recordSet11, d.Prime := by
  intro d hd
  rcases Finset.mem_insert.1 hd with rfl | hd
  · exact prime_1470399611987
  · exact recordSet_prime d hd

/-- Prime factors for the certificates of `recordSet11_cert`. -/
def recordFactors11 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 179, 181, 191, 193, 199, 211, 229, 233,
   241, 263, 271, 277, 283, 293, 311, 313, 317, 389, 397, 401, 419, 421, 431, 443, 467, 487, 491,
   547, 571, 577, 653, 709, 727, 739, 757, 761, 769, 797, 919, 953, 967, 1061, 1153, 1187, 1223,
   1231, 1237, 1307, 1373, 1663, 1733, 1741, 1861, 1999, 2029, 2099, 2137, 2153, 2339, 2621, 2833,
   2837, 3767, 3889, 4297, 4349, 4547, 4657, 4691, 4787, 4801, 4957, 5297, 5351, 5399, 5623, 6173,
   6971, 7193, 7369, 8263, 8363, 8513, 8537, 9623, 9677, 10399, 10433, 11071, 11443, 12907, 18089,
   18919, 22877, 25931, 28289, 32573, 34871, 47857, 57991, 63127, 64217, 83417, 99431, 108769,
   116461, 150193, 194569, 207269, 223667, 241511, 326881, 407401, 445657, 560293, 567383, 847157]

/-- Each number `1 + ∏ d ∈ G, (d - 1)` with `G ⊆ D₁₁` and `|G| ≥ 2` has a certificate. The
kernel checks all `2036` of them: `1997` have a factor in `recordFactors11`, and `39` have the
Fermat witness `2`. -/
theorem recordSet11_cert : ∀ G ∈ recordSet11.powerset, 2 ≤ G.card →
    compositeCert recordFactors11 (∏ d ∈ G, (d - 1) + 1) = true := by
  decide +kernel

/-- **`∏ D₁₁` is merge-free.** -/
theorem mergeFree_prod_recordSet11 : MergeFree (∏ d ∈ recordSet11, d) :=
  mergeFree_prod_of_strongly recordSet11_prime fun _ hG h2 =>
    not_prime_of_compositeCert (recordSet11_cert _ (Finset.mem_powerset.2 hG) h2)

/-- The totient of a product of distinct primes. -/
theorem totient_prod_primes {D : Finset ℕ} (hD : ∀ d ∈ D, d.Prime) :
    φ (∏ d ∈ D, d) = ∏ d ∈ D, (d - 1) := by
  rw [totient_prod _ _ fun d hd d' hd' hne => (Nat.coprime_primes (hD d hd) (hD d' hd')).2 hne]
  exact Finset.prod_congr rfl fun d hd => Nat.totient_prime (hD d hd)

/-- `ratio (∏ D*) < 2.044975548608 < ratio (∏ D₁₁)`. The two ratios are `2.044975548607929…` and
`2.044975548609320…`. -/
theorem ratio_recordSet_lt_ratio_recordSet11 :
    ratio (∏ d ∈ recordSet, d) < 2.044975548608 ∧
      (2.044975548608 : ℝ) < ratio (∏ d ∈ recordSet11, d) := by
  rw [ratio, ratio, totient_prod_primes recordSet_prime, totient_prod_primes recordSet11_prime]
  simp only [recordSet11, recordSet]
  norm_num

/-! ## The least preimage of `φ (∏ D₁₁)`

Every prime factor `r` of a preimage of `a` has `r - 1 ∣ a`. So let `L` be a list that contains
every prime `p` with `p - 1 ∣ a`. A finite search over the factorisations with primes in `L`
then bounds every preimage from below. A composite entry of `L` only adds branches, so `L` needs
no primality proofs. The search `lpCover` branches on the odd prime factors `q` of `a`: each `q`
divides `r - 1` for some prime factor `r` of the preimage. For `a = φ (∏ D₁₁)` the search has
`124` nodes. -/

/-- `powLoop f p m P fuel c q` checks `f (m / c) (P * q)`, then repeats with `c * p` and `q * p`,
while `c ∣ m`. Started at `c = p - 1` and `q = p`, it checks
`f (m / ((p - 1) * p ^ j)) (P * p ^ (j + 1))` for every `j` with `(p - 1) * p ^ j ∣ m`
(`powLoop_spec`). It fails if the fuel runs out. -/
def powLoop (f : ℕ → ℕ → Bool) (p m P : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, q =>
    if m % c = 0 then f (m / c) (P * q) && powLoop f p m P fuel (c * p) (q * p) else true

theorem powLoop_spec {f : ℕ → ℕ → Bool} {p m P : ℕ} :
    ∀ fuel c q, powLoop f p m P fuel c q = true →
      ∀ j, c * p ^ j ∣ m → f (m / (c * p ^ j)) (P * (q * p ^ j)) = true
  | 0, _, _, h => by simp [powLoop] at h
  | fuel + 1, c, q, h => by
    intro j hj
    have hc : m % c = 0 := Nat.mod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans hj)
    rw [powLoop, ite_eq_left hc, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e1 : c * p ^ (j + 1) = c * p * p ^ j := by ring
      have e2 : q * p ^ (j + 1) = q * p * p ^ j := by ring
      rw [e1, e2]
      exact powLoop_spec fuel (c * p) (q * p) h.2 j (e1 ▸ hj)

/-- **Splitting off a prime factor.** Let `p` be a prime factor of `n ≠ 0`, with `φ n = m`.
Suppose that `N ≤ P * p ^ (j + 1) * n'` for every `j` with `(p - 1) * p ^ j ∣ m` and every
`n' ≠ 0` with `φ n' = m / ((p - 1) * p ^ j)` whose prime factors are prime factors of `n` other
than `p`. Then `N ≤ P * n`. -/
theorem le_mul_of_prime_dvd {N m P n p : ℕ} (hn : n ≠ 0) (hφ : φ n = m) (hp : p.Prime)
    (hpn : p ∣ n)
    (H : ∀ j, (p - 1) * p ^ j ∣ m → ∀ n', n' ≠ 0 → φ n' = m / ((p - 1) * p ^ j) →
      (∀ r, r.Prime → r ∣ n' → r ∣ n ∧ r ≠ p) → N ≤ P * (p * p ^ j) * n') :
    N ≤ P * n := by
  obtain ⟨k, n', hpn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.one_lt.ne'
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hk => hpn' ?_
    rwa [hk, pow_zero, one_mul] at hpn
  have hcop : Nat.Coprime (p ^ (j + 1)) n' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn')
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp] at hφ
  have hpos : 0 < (p - 1) * p ^ j :=
    Nat.mul_pos (by have := hp.two_le; omega) (pow_pos hp.pos _)
  have hm : m / ((p - 1) * p ^ j) = φ n' := by
    rw [← hφ, show p ^ j * (p - 1) * φ n' = (p - 1) * p ^ j * φ n' by ring,
      Nat.mul_div_cancel_left _ hpos]
  have hn' : n' ≠ 0 := by
    rintro rfl
    exact hn (mul_zero _)
  have := H j ⟨φ n', by rw [← hφ]; ring⟩ n' hn' hm.symm fun r hr hrn' =>
    ⟨Dvd.dvd.mul_left hrn' _, by rintro rfl; exact hpn' hrn'⟩
  calc N ≤ P * (p * p ^ j) * n' := this
    _ = P * (p ^ (j + 1) * n') := by ring

/-- `lpCheck N T m P = true` certifies that `N ≤ P * n` for every `n ≠ 0` with `φ n = m` whose
prime factors all lie in `T` (`lpCheck_spec`). It branches on the exponent in `n` of the first
element of `T`, and it stops early when `N ≤ P * m`, since `m ≤ n`. -/
def lpCheck (N : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], m, P => m != 1 || decide (N ≤ P)
  | p :: T, m, P => decide (N ≤ P * m) ||
      (lpCheck N T m P && powLoop (fun m' P' => lpCheck N T m' P') p m P (m + 1) (p - 1) p)

theorem lpCheck_spec {N : ℕ} : ∀ (T : List ℕ) (m P : ℕ), lpCheck N T m P = true →
    ∀ n, n ≠ 0 → φ n = m → (∀ r, r.Prime → r ∣ n → r ∈ T) → N ≤ P * n
  | [], m, P, h, n, hn, hφ, hT => by
    obtain rfl : n = 1 := by
      by_contra hne
      obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd hne
      exact List.not_mem_nil (hT r hr hrn)
    rw [Nat.totient_one] at hφ
    subst hφ
    simpa [lpCheck] using h
  | p :: T, m, P, h, n, hn, hφ, hT => by
    simp only [lpCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact h.trans (Nat.mul_le_mul_left _ (hφ ▸ Nat.totient_le n))
    by_cases hpn : p.Prime ∧ p ∣ n
    · refine le_mul_of_prime_dvd hn hφ hpn.1 hpn.2 fun j hj n' hn' hφ' hsub => ?_
      refine lpCheck_spec T _ _ (powLoop_spec _ _ _ h2 j hj) n' hn' hφ' fun r hr hrn' => ?_
      obtain ⟨hrn, hrp⟩ := hsub r hr hrn'
      exact (List.mem_cons.1 (hT r hr hrn)).resolve_left hrp
    · refine lpCheck_spec T m P h1 n hn hφ fun r hr hrn => ?_
      refine (List.mem_cons.1 (hT r hr hrn)).resolve_left ?_
      rintro rfl
      exact hpn ⟨hr, hrn⟩

/-- A prime `q` that divides `φ n` divides `n` or `r - 1` for some prime factor `r` of `n`. -/
theorem exists_dvd_sub_one_of_dvd_totient {q n : ℕ} (hq : q.Prime) (h : q ∣ φ n) :
    q ∣ n ∨ ∃ r, r.Prime ∧ r ∣ n ∧ q ∣ r - 1 := by
  have h1 : q ∣ n * ∏ r ∈ n.primeFactors, (r - 1) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact Dvd.dvd.mul_right h _
  rcases (Nat.Prime.dvd_mul hq).1 h1 with h2 | h2
  · exact Or.inl h2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
    exact Or.inr ⟨r, Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr, hqr⟩

/-- `lpCover N L Q m P = true` certifies that `N ≤ P * n` for every `n ≠ 0` with `φ n = m` whose
prime factors all lie in `L`, if every element of `Q` is prime (`lpCover_spec`). Let `q` be the
first element of `Q`. If `q ∣ m` and `q ∉ L`, then some prime factor `r` of `n` has `q ∣ r - 1`
(`exists_dvd_sub_one_of_dvd_totient`), so the search branches on `r` and its exponent. When `Q`
is exhausted, it runs `lpCheck` on the elements `r` of `L` with `r - 1 ∣ m`. -/
def lpCover (N : ℕ) (L : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], m, P => lpCheck N (L.filter fun r => m % (r - 1) == 0) m P
  | q :: Q, m, P => decide (N ≤ P * m) ||
      if m % q = 0 then
        !L.contains q && L.all fun p =>
          (p - 1) % q != 0 || powLoop (fun m' P' => lpCover N L Q m' P') p m P (m + 1) (p - 1) p
      else lpCover N L Q m P

theorem lpCover_spec {N : ℕ} {L : List ℕ} : ∀ (Q : List ℕ), (∀ q ∈ Q, q.Prime) →
    ∀ (m P : ℕ), lpCover N L Q m P = true →
      ∀ n, n ≠ 0 → φ n = m → (∀ r, r.Prime → r ∣ n → r ∈ L) → N ≤ P * n
  | [], _, m, P, h, n, hn, hφ, hL => by
    refine lpCheck_spec _ m P h n hn hφ fun r hr hrn => List.mem_filter.2 ⟨hL r hr hrn, ?_⟩
    have hdvd : r - 1 ∣ m := by
      rw [← hφ, ← Nat.totient_prime hr]
      exact Nat.totient_dvd_of_dvd hrn
    simp [Nat.mod_eq_zero_of_dvd hdvd]
  | q :: Q, hQ, m, P, h, n, hn, hφ, hL => by
    have hQ' : ∀ q ∈ Q, q.Prime := fun q' hq' => hQ q' (List.mem_cons_of_mem _ hq')
    have hq : q.Prime := hQ q List.mem_cons_self
    simp only [lpCover, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact h.trans (Nat.mul_le_mul_left _ (hφ ▸ Nat.totient_le n))
    split_ifs at h with hmq
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at h
      obtain ⟨hqL, hall⟩ := h
      obtain hqn | ⟨r, hr, hrn, hqr⟩ :=
        exists_dvd_sub_one_of_dvd_totient hq (hφ ▸ Nat.dvd_of_mod_eq_zero hmq)
      · simp [hL q hq hqn] at hqL
      have h2 := (hall r (hL r hr hrn)).resolve_left (not_not.2 (Nat.mod_eq_zero_of_dvd hqr))
      refine le_mul_of_prime_dvd hn hφ hr hrn fun j hj n' hn' hφ' hsub => ?_
      exact lpCover_spec Q hQ' _ _ (powLoop_spec _ _ _ h2 j hj) n' hn' hφ'
        fun r' hr' hr'n' => hL r' hr' (hsub r' hr' hr'n').1
    · exact lpCover_spec Q hQ' m P h n hn hφ hL

/-- The divisors of `∏ p ^ e` over a list of pairs `(p, e)`: the products `∏ p ^ i` with
`i ≤ e`. -/
def divisorsOfFactors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: fs => (List.range (e + 1)).flatMap fun i => (divisorsOfFactors fs).map (p ^ i * ·)

/-- If every `p` is prime, `divisorsOfFactors` lists every divisor of `∏ p ^ e`. -/
theorem mem_divisorsOfFactors : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, x.1.Prime) →
    ∀ d, d ∣ (fs.map fun x => x.1 ^ x.2).prod → d ∈ divisorsOfFactors fs
  | [], _, d, hd => by simp_all [divisorsOfFactors]
  | (p, e) :: fs, hfs, d, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    obtain ⟨y, z, hy, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (hfs _ List.mem_cons_self)).1 hy
    simp only [divisorsOfFactors, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, by omega, z, mem_divisorsOfFactors fs
      (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) z hz, rfl⟩

/-- The factorisation of `φ (∏ D₁₁) = ∏ d ∈ D₁₁, (d - 1)`. -/
def recordTotientFactors11 : List (ℕ × ℕ) :=
  [(2, 15), (23, 1), (173, 1), (593, 1), (683, 1), (2693, 1), (6329483, 1), (343915433, 1),
   (735199805993, 1)]

/-- The odd prime factors of `φ (∏ D₁₁)`, in decreasing order. -/
def recordOddPrimes11 : List ℕ := [735199805993, 343915433, 6329483, 2693, 683, 593, 173, 23]

/-- The `44` numbers `d + 1` with `d ∣ φ (∏ D₁₁)` that are prime. Lean does not need their
primality. -/
def recordCandidates11 : List ℕ :=
  [2, 3, 5, 17, 47, 257, 347, 1187, 1367, 5387, 11777, 188417, 303617, 349697, 1417217,
   12658967, 16086017, 120994817, 223461377, 257376257, 687830867, 1014808577, 6635831297,
   21945235457, 176084701697, 1470399611987, 6600993181697, 8099896278017, 26027049250817,
   51578906331137, 43626041353394177, 241507942928674817, 277046813291954177,
   1124793153154902017, 1295503749755140097, 3323841037061533697, 329475531546405216257,
   4142638032807503298052097, 4153959971210759936290817, 299420898460253357436399617,
   52441514007617068794929349492737, 2259221138206110123045620357718017,
   24114168275744054839705164044907421697, 333227018521388330101679652747696469344257]

/-- The primes below `100`, for the certificates of `recordDivisors11_cert`. -/
def primesBelow100 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem prod_recordSet11 :
    ∏ d ∈ recordSet11, d = 465424274723349253258619971398321582910648755 := by
  simp only [recordSet11, recordSet]
  norm_num

theorem totient_prod_recordSet11 :
    φ (∏ d ∈ recordSet11, d) = 227594053650108229459447202826676688562126848 := by
  rw [totient_prod_primes recordSet11_prime]
  simp only [recordSet11, recordSet]
  norm_num

theorem recordTotientFactors11_prod :
    (recordTotientFactors11.map fun x => x.1 ^ x.2).prod =
      227594053650108229459447202826676688562126848 := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem recordOddPrimes11_prime : ∀ q ∈ recordOddPrimes11, q.Prime := by
  simp only [recordOddPrimes11, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [prime_735199805993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num]

theorem recordTotientFactors11_prime : ∀ x ∈ recordTotientFactors11, x.1.Prime := by
  intro x hx
  simp only [recordTotientFactors11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx
  · exact Nat.prime_two
  · refine recordOddPrimes11_prime _ ?_
    simp only [recordOddPrimes11, List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- For each of the `4096` divisors `d` of `φ (∏ D₁₁)`, the number `d + 1` is a candidate or has
a compositeness certificate. The kernel checks `4052` certificates: `3696` prime factors below
`100` and `356` Fermat witnesses `2`. -/
theorem recordDivisors11_cert : (divisorsOfFactors recordTotientFactors11).all
    (fun d => compositeCert primesBelow100 (d + 1) || recordCandidates11.contains (d + 1)) =
      true := by
  decide +kernel

/-- The search for `D₁₁`. -/
theorem recordCover11_cert :
    lpCover 465424274723349253258619971398321582910648755 recordCandidates11 recordOddPrimes11
      227594053650108229459447202826676688562126848 1 = true := by
  decide +kernel

/-- Every prime factor of a preimage of `φ (∏ D₁₁)` is a candidate. -/
theorem mem_recordCandidates11 {n r : ℕ} (hn : φ n = φ (∏ d ∈ recordSet11, d)) (hr : r.Prime)
    (hrn : r ∣ n) : r ∈ recordCandidates11 := by
  have hd : r - 1 ∣ (recordTotientFactors11.map fun x => x.1 ^ x.2).prod := by
    rw [recordTotientFactors11_prod, ← totient_prod_recordSet11, ← hn, ← Nat.totient_prime hr]
    exact Nat.totient_dvd_of_dvd hrn
  have := List.all_eq_true.1 recordDivisors11_cert _
    (mem_divisorsOfFactors _ recordTotientFactors11_prime _ hd)
  rw [Nat.sub_add_cancel hr.one_lt.le, Bool.or_eq_true] at this
  rcases this with h | h
  · exact absurd hr (not_prime_of_compositeCert h)
  · exact List.contains_iff_mem.1 h

/-- **`∏ D₁₁` is the least preimage of its totient.** -/
theorem isLeast_prod_recordSet11 :
    IsLeast {n : ℕ | φ n = φ (∏ d ∈ recordSet11, d)} (∏ d ∈ recordSet11, d) := by
  refine ⟨rfl, fun n (hn : φ n = _) => ?_⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.totient_zero, totient_prod_recordSet11] at hn
    exact absurd hn (by decide)
  have h := lpCover_spec _ recordOddPrimes11_prime _ _ recordCover11_cert n hn0
    (hn.trans totient_prod_recordSet11) fun r hr hrn => mem_recordCandidates11 hn hr hrn
  rw [one_mul] at h
  rwa [prod_recordSet11]

theorem R_totient_prod_recordSet11 :
    R (φ (∏ d ∈ recordSet11, d)) = ratio (∏ d ∈ recordSet11, d) := by
  rw [← ratio_sInf ⟨_, rfl⟩, isLeast_prod_recordSet11.csInf_eq]

/-- `ratio (∏ D₁₁) > 2.044975548609`. Its value is `2.0449755486093207…`. -/
theorem lt_ratio_recordSet11 :
    (2044975548609 / 1000000000000 : ℝ) < ratio (∏ d ∈ recordSet11, d) := by
  rw [ratio, totient_prod_primes recordSet11_prime]
  simp only [recordSet11, recordSet]
  norm_num

/-- **A lower bound for `sup R`.** `R (φ (∏ D₁₁)) = ratio (∏ D₁₁) > 2.044975548609`, which is
above `ratio (∏ D*)` (`ratio_recordSet_lt_ratio_recordSet11`). -/
theorem lt_R_recordSet11 :
    (2044975548609 / 1000000000000 : ℝ) < R (φ (∏ d ∈ recordSet11, d)) := by
  rw [R_totient_prod_recordSet11]
  exact lt_ratio_recordSet11

/-- **`sup R > 2.044975548609`.** -/
theorem exists_lt_R : ∃ a : ℕ, (2044975548609 / 1000000000000 : ℝ) < R a :=
  ⟨_, lt_R_recordSet11⟩

end Erdos51Bridge
