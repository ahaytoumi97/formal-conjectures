import Mathlib

/-!
# Erdős Problem 51, sprint II: chains and local blocking

Notation of `erdos51_preprint.tex`. For a finite set `D` of odd primes and `G ⊆ D`,
`N_G = ∏_{d ∈ G} (d - 1)` and `ρ(D) = ∏_{d ∈ D} d / (d - 1)`. The set `D` is strongly merge-free
if `1 + N_G` is composite for every `G ⊆ D` with `|G| ≥ 2`. See `erdos51_sprint2_probe.md`.

## Chains (Theorem C of the note)

`D` is a *chain* if every element is `≡ 2` modulo every smaller element; the Fermat primes are
the model case.

* `not_prime_of_isChain`: a chain of numbers `≥ 3` is strongly merge-free, because the least
  element of each group divides `1 + N_G`.
* `selfBlocked_iff_isChain`: the sets in which every `1 + N_G` (`|G| ≥ 2`) is divisible by an
  element of `G` are exactly the chains.
* `chain_ceiling_nat`, `ratio_lt_of_isChain`, `ratio_lt_two_of_isChain`: a chain of primes `≥ 3`
  with least element `q` has `(q - 1)(∏ D + 1) ≤ (q + 1) ∏ (p - 1)`, so
  `ρ(D) < (q + 1) / (q - 1) ≤ 2`.

## Local blocking (Theorem L of the note)

* `card_le_of_locallyBlocked`: if every `1 + N_G` (`|G| ≥ 2`) has a prime factor `ℓ ≤ z`, with
  `z ≥ 3`, then `|D| ≤ π_odd(z) + (Λ(z) - 1) Λ(z)`, where `Λ(z) = ∏_{3 ≤ ℓ ≤ z} (ℓ - 1)`.
* `ratio_le_of_locallyBlocked`: then `ρ(D) ≤ ∏_{i < K} (2i + 3) / (2i + 2)` for that bound `K`.

## One prime divides at most half of the subsets (Lemma H of the note)

* `card_killed_le_half`: for a prime `ℓ ≥ 3`, at most half of the subsets `G ⊆ D` have
  `ℓ ∣ 1 + N_G`. The bound is sharp: in a chain, the least element `q` divides `1 + N_G` exactly
  when `q ∈ G` (this remark is not formalised).

This is the congruence half of Proposition 4.3 of the preprint (a sketch there), with explicit
constants. The algebraic half (binomial blocking) is not formalised.
-/

open Finset

namespace Erdos51Sprint2

/-! ## Chains -/
/-- `D` is a *chain* if every element is `≡ 2` modulo every smaller element. -/
def IsChain (D : Finset ℕ) : Prop := ∀ a ∈ D, ∀ b ∈ D, a < b → b % a = 2

/-- In a chain of primes, the product of the elements below `a` divides `a - 2`. -/
theorem prod_dvd_sub_two {s : Finset ℕ} {a : ℕ} (hs : ∀ x ∈ s, x.Prime)
    (ha : ∀ x ∈ s, a % x = 2) : ∏ x ∈ s, x ∣ a - 2 := by
  apply Finset.prod_primes_dvd
  · intro x hx
    exact (hs x hx).prime
  · intro x hx
    have h := Nat.div_add_mod a x
    rw [ha x hx] at h
    exact ⟨a / x, by omega⟩

/-- **Chain ceiling, integer form.** If `D` is a chain of primes `≥ 3` with least element `q`,
then `(q - 1) (∏ D + 1) ≤ (q + 1) ∏_{p ∈ D} (p - 1)`. -/
theorem chain_ceiling_nat (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime ∧ 3 ≤ p) (hc : IsChain D)
    (q : ℕ) (hq : q ∈ D) (hmin : ∀ p ∈ D, q ≤ p) :
    (q - 1) * (∏ p ∈ D, p + 1) ≤ (q + 1) * ∏ p ∈ D, (p - 1) := by
  induction D using Finset.induction_on_max generalizing q with
  | empty => simp at hq
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.prod_insert has, Finset.prod_insert has]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hq
      subst hq
      simp only [Finset.prod_empty, mul_one]
      have h3 := (hD q (Finset.mem_insert_self q ∅)).2
      have : (q - 1) * (q + 1) = (q + 1) * (q - 1) := mul_comm _ _
      omega
    · have hD' : ∀ p ∈ s, p.Prime ∧ 3 ≤ p := fun p hp => hD p (Finset.mem_insert_of_mem hp)
      have hc' : IsChain s := fun x hx y hy hxy =>
        hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
      obtain ⟨x0, hx0⟩ := hs
      -- the least element lies in `s`
      have hqs : q ∈ s := by
        rcases Finset.mem_insert.1 hq with h | h
        · subst h
          have := hmin x0 (Finset.mem_insert_of_mem hx0)
          have := ha x0 hx0
          omega
        · exact h
      have hmin' : ∀ p ∈ s, q ≤ p := fun p hp => hmin p (Finset.mem_insert_of_mem hp)
      have ih' := ih hD' hc' q hqs hmin'
      -- `a ≥ ∏ s + 2`
      have hdvd : ∏ x ∈ s, x ∣ a - 2 :=
        prod_dvd_sub_two (fun x hx => (hD' x hx).1)
          (fun x hx => hc x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (ha x hx))
      have hq3 := (hD' q hqs).2
      have hqa := ha q hqs
      have hpos : 0 < a - 2 := by omega
      have hle : ∏ x ∈ s, x ≤ a - 2 := Nat.le_of_dvd hpos hdvd
      set P := ∏ x ∈ s, x with hP
      set F := ∏ x ∈ s, (x - 1) with hF
      -- (q-1)(aP+1) ≤ (q-1)(P+1)(a-1) ≤ (q+1)F(a-1)
      have h1 : a * P + 1 ≤ (P + 1) * (a - 1) := by
        have : (P + 1) * (a - 1) = P * a + (a - 1) - P := by
          rcases Nat.exists_eq_add_of_le (show 1 ≤ a by omega) with ⟨c, rfl⟩
          simp only [Nat.add_sub_cancel_left]
          ring_nf
          omega
        rw [this]
        have : P + 2 ≤ a := by omega
        rw [mul_comm a P]
        omega
      calc (q - 1) * (a * P + 1) ≤ (q - 1) * ((P + 1) * (a - 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = ((q - 1) * (P + 1)) * (a - 1) := by ring
        _ ≤ ((q + 1) * F) * (a - 1) := Nat.mul_le_mul_right _ ih'
        _ = (q + 1) * ((a - 1) * F) := by ring


/-- Casting `d - 1` to `ZMod n` when `1 ≤ d`. -/
theorem cast_sub_one {n d : ℕ} (hd : 1 ≤ d) : ((d - 1 : ℕ) : ZMod n) = (d : ZMod n) - 1 := by
  rw [Nat.cast_sub hd, Nat.cast_one]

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

/-- For `3 ≤ a < b`, the larger prime never divides `(a - 1)(b - 1) + 1`. -/
theorem not_dvd_pair {a b : ℕ} (ha : 3 ≤ a) (hab : a < b) : ¬ b ∣ (a - 1) * (b - 1) + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, cast_sub_one (by omega),
    cast_sub_one (by omega), ZMod.natCast_self, Nat.cast_one]
  intro h
  have ha2 : (a : ZMod b) = ((2 : ℕ) : ZMod b) := by
    rw [Nat.cast_ofNat]
    linear_combination -h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt (by omega)] at ha2
  omega

/-- In a chain of numbers `≥ 3`, the least element `a` of a group `G` with `|G| ≥ 2` divides
`1 + N_G`. -/
theorem min_dvd_of_isChain {D G : Finset ℕ} (hD : ∀ p ∈ D, 3 ≤ p) (hc : IsChain D) (hG : G ⊆ D)
    (hne : G.Nonempty) : G.min' hne ∣ ∏ d ∈ G, (d - 1) + 1 := by
  set a := G.min' hne
  have haG : a ∈ G := Finset.min'_mem G hne
  have ha3 : 3 ≤ a := hD a (hG haG)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, ← Finset.mul_prod_erase G _ haG]
  have h1 : ∀ d ∈ G.erase a, ((d - 1 : ℕ) : ZMod a) = 1 := by
    intro d hd
    have hdG := Finset.mem_of_mem_erase hd
    have hda : a < d :=
      lt_of_le_of_ne (Finset.min'_le G d hdG) (Ne.symm (Finset.ne_of_mem_erase hd))
    have hmod := hc a (hG haG) d (hG hdG) hda
    have : (d - 1) % a = 1 := by
      have h := Nat.div_add_mod d a
      rw [hmod] at h
      have : d - 1 = a * (d / a) + 1 := by omega
      rw [this, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← ZMod.natCast_mod, this, Nat.cast_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one, mul_one, cast_sub_one (by omega),
    ZMod.natCast_self, Nat.cast_one]
  ring

/-- **Chains are strongly merge-free.** In a chain of numbers `≥ 3`, every group `G` with
`|G| ≥ 2` has `1 + N_G` composite: its least element is a proper divisor. -/
theorem not_prime_of_isChain {D G : Finset ℕ} (hD : ∀ p ∈ D, 3 ≤ p) (hc : IsChain D)
    (hG : G ⊆ D) (h2 : 2 ≤ G.card) : ¬ (∏ d ∈ G, (d - 1) + 1).Prime := by
  have hne : G.Nonempty := Finset.card_pos.1 (by omega)
  set a := G.min' hne
  have haG : a ∈ G := Finset.min'_mem G hne
  have ha3 : 3 ≤ a := hD a (hG haG)
  obtain ⟨b, hbG, hba⟩ := Finset.exists_mem_ne (show 1 < G.card by omega) a
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le G b hbG) (Ne.symm hba)
  have hdvd := min_dvd_of_isChain hD hc hG hne
  -- `1 + N_G > a`
  have hbig : a < ∏ d ∈ G, (d - 1) + 1 := by
    have hbE : b ∈ G.erase a := Finset.mem_erase.2 ⟨hba, hbG⟩
    have hpos : ∀ d ∈ G, 0 < d - 1 := fun d hd => by have := hD d (hG hd); omega
    rw [← Finset.mul_prod_erase G _ haG, ← Finset.mul_prod_erase (G.erase a) _ hbE]
    have hrest : 0 < ∏ d ∈ (G.erase a).erase b, (d - 1) :=
      Finset.prod_pos fun d hd => hpos d (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
    have h1 : 2 ≤ a - 1 := by omega
    have h2 : a ≤ b - 1 := by omega
    calc a ≤ b - 1 := h2
      _ ≤ (a - 1) * (b - 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (a - 1) * ((b - 1) * ∏ d ∈ (G.erase a).erase b, (d - 1)) := by
          rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ hrest
      _ < _ := Nat.lt_succ_self _
  intro hp
  rcases hp.eq_one_or_self_of_dvd a hdvd with h | h
  · omega
  · omega

/-- `D` is *self-blocked* if every group `G ⊆ D` with `|G| ≥ 2` has an element dividing
`1 + N_G`. -/
def SelfBlocked (D : Finset ℕ) : Prop :=
  ∀ G ⊆ D, 2 ≤ G.card → ∃ d ∈ G, d ∣ ∏ e ∈ G, (e - 1) + 1

/-- **Self-blocked sets are exactly the chains** (for sets of numbers `≥ 3`). -/
theorem selfBlocked_iff_isChain {D : Finset ℕ} (hD : ∀ p ∈ D, 3 ≤ p) :
    SelfBlocked D ↔ IsChain D := by
  constructor
  · intro h a ha b hb hab
    have hsub : ({a, b} : Finset ℕ) ⊆ D := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.1 hx]; exact hb
    have hcard : 2 ≤ ({a, b} : Finset ℕ).card := by
      rw [Finset.card_pair (ne_of_lt hab)]
    obtain ⟨d, hd, hdvd⟩ := h _ hsub hcard
    rw [Finset.prod_pair (ne_of_lt hab)] at hdvd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact (dvd_pair_iff (hD d ha) hab).1 hdvd
    · rw [Finset.mem_singleton.1 hd] at hdvd
      exact absurd hdvd (not_dvd_pair (hD a ha) hab)
  · intro hc G hG h2
    have hne : G.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨G.min' hne, Finset.min'_mem G hne, min_dvd_of_isChain hD hc hG hne⟩

/-- **Chain ceiling.** A chain of primes `≥ 3` with least element `q` has
`ρ(D) = ∏ p / (p - 1) < (q + 1) / (q - 1) ≤ 2`. -/
theorem ratio_lt_of_isChain {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ 3 ≤ p) (hc : IsChain D)
    {q : ℕ} (hq : q ∈ D) (hmin : ∀ p ∈ D, q ≤ p) :
    (∏ p ∈ D, (p : ℝ)) / ∏ p ∈ D, ((p : ℝ) - 1) < ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
  have key := chain_ceiling_nat D hD hc q hq hmin
  have hq3 : 3 ≤ q := (hD q hq).2
  have hF : (∏ p ∈ D, ((p : ℝ) - 1)) = ((∏ p ∈ D, (p - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (by have := (hD p hp).2; omega), Nat.cast_one]
  have hP : (∏ p ∈ D, (p : ℝ)) = ((∏ p ∈ D, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
  rw [hF, hP]
  set P := ∏ p ∈ D, p
  set F := ∏ p ∈ D, (p - 1)
  have hFpos : 0 < F := Finset.prod_pos fun p hp => by have := (hD p hp).2; omega
  have key' : ((q : ℝ) - 1) * ((P : ℝ) + 1) ≤ ((q : ℝ) + 1) * (F : ℝ) := by
    have := key
    have hcast : (((q - 1) * (P + 1) : ℕ) : ℝ) ≤ (((q + 1) * F : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (show 1 ≤ q by omega)] at hcast
    linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    linarith
  have hF' : (0 : ℝ) < F := by exact_mod_cast hFpos
  rw [div_lt_div_iff₀ hF' hq1]
  nlinarith

theorem ratio_lt_two_of_isChain {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime ∧ 3 ≤ p)
    (hc : IsChain D) : (∏ p ∈ D, (p : ℝ)) / ∏ p ∈ D, ((p : ℝ) - 1) < 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  set q := D.min' hne
  have hq := Finset.min'_mem D hne
  have hlt := ratio_lt_of_isChain hD hc hq (fun p hp => Finset.min'_le D p hp)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (hD q hq).2
  have : ((q : ℝ) + 1) / ((q : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- The Fermat primes form a chain. -/
theorem isChain_fermat : IsChain {3, 5, 17, 257, 65537} := by
  unfold IsChain
  decide


/-! ## One prime divides at most half of the subsets -/

/-- The toggle `G ↦ G Δ {a}`. -/
def toggle (a : ℕ) (G : Finset ℕ) : Finset ℕ := if a ∈ G then G.erase a else insert a G

theorem toggle_toggle (a : ℕ) (G : Finset ℕ) : toggle a (toggle a G) = G := by
  unfold toggle
  by_cases h : a ∈ G
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem toggle_subset {a : ℕ} {G D : Finset ℕ} (ha : a ∈ D) (hG : G ⊆ D) : toggle a G ⊆ D := by
  unfold toggle
  split_ifs
  · exact (Finset.erase_subset a G).trans hG
  · exact Finset.insert_subset ha hG

/-- **One prime divides at most half of the subsets.** For a prime `ℓ ≥ 3` and a finite set `D` of
numbers `≥ 1`, at most half of the subsets `G ⊆ D` have `ℓ ∣ 1 + N_G`. -/
theorem card_killed_le_half {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 ≤ ℓ) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 1 ≤ d) :
    2 * (D.powerset.filter fun G => ℓ ∣ ∏ d ∈ G, (d - 1) + 1).card ≤ 2 ^ D.card := by
  have := Fact.mk hℓ
  set S := D.powerset.filter fun G => ℓ ∣ ∏ d ∈ G, (d - 1) + 1 with hS
  have key : ∀ G ⊆ D, (ℓ ∣ ∏ d ∈ G, (d - 1) + 1 ↔
      ∏ d ∈ G, ((d : ZMod ℓ) - 1) = -1) := by
    intro G hG
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, Nat.cast_one]
    rw [Finset.prod_congr rfl fun d hd => cast_sub_one (hD d (hG hd))]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  by_cases hall : ∀ d ∈ D, (d : ZMod ℓ) = 2
  · have hS0 : S = ∅ := by
      rw [hS, Finset.filter_eq_empty_iff]
      intro G hG hdvd
      have hGD := Finset.mem_powerset.1 hG
      rw [key G hGD, Finset.prod_eq_one fun d hd => by rw [hall d (hGD hd)]; norm_num] at hdvd
      have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by
        rw [Nat.cast_ofNat]; linear_combination hdvd
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    rw [hS0]
    simp
  · push Not at hall
    obtain ⟨a, haD, hne⟩ := hall
    have hx : (a : ZMod ℓ) - 1 ≠ 1 := by
      intro h; apply hne; linear_combination h
    have hmaps : ∀ G ∈ S, toggle a G ∈ D.powerset \ S := by
      intro G hG
      have hG' := Finset.mem_filter.1 hG
      have hGD := Finset.mem_powerset.1 hG'.1
      have hTD := toggle_subset haD hGD
      refine Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 hTD, ?_⟩
      intro hT
      have hT' := (key _ hTD).1 (Finset.mem_filter.1 hT).2
      have hG1 := (key G hGD).1 hG'.2
      unfold toggle at hT'
      by_cases haG : a ∈ G
      · simp only [haG, ↓reduceIte] at hT'
        rw [← Finset.mul_prod_erase G _ haG, hT'] at hG1
        apply hx
        linear_combination -hG1
      · simp only [haG, ↓reduceIte] at hT'
        rw [Finset.prod_insert haG, hG1] at hT'
        apply hx
        linear_combination -hT'
    have hinj : Set.InjOn (toggle a) S := by
      intro G1 _ G2 _ h
      have := congrArg (toggle a) h
      simpa only [toggle_toggle] using this
    have h1 := Finset.card_le_card_of_injOn _ hmaps hinj
    have hsd : (D.powerset \ S).card = 2 ^ D.card - S.card := by
      rw [Finset.card_sdiff_of_subset (by rw [hS]; exact Finset.filter_subset _ _),
        Finset.card_powerset]
    rw [hsd] at h1
    have h2 : S.card ≤ 2 ^ D.card := by
      rw [← Finset.card_powerset]; exact Finset.card_le_card (Finset.filter_subset _ _)
    omega

/-! ## Local blocking -/

/-- The odd primes up to `z`. -/
def oddPrimesUpTo (z : ℕ) : Finset ℕ := (Finset.range (z + 1)).filter fun ℓ => ℓ.Prime ∧ ℓ ≠ 2

/-- `M(z)`, the product of the odd primes up to `z`. -/
def oddPrimorial (z : ℕ) : ℕ := ∏ ℓ ∈ oddPrimesUpTo z, ℓ

/-- `Λ(z) = ∏ (ℓ - 1)` over the odd primes `ℓ ≤ z`; it is `φ(M(z))`. -/
def lam (z : ℕ) : ℕ := ∏ ℓ ∈ oddPrimesUpTo z, (ℓ - 1)

/-- Every group `G ⊆ D` with `|G| ≥ 2` has a prime factor `ℓ ≤ z` in `1 + N_G`. -/
def LocallyBlocked (z : ℕ) (D : Finset ℕ) : Prop :=
  ∀ G ⊆ D, 2 ≤ G.card → ∃ ℓ, ℓ.Prime ∧ ℓ ≤ z ∧ ℓ ∣ ∏ d ∈ G, (d - 1) + 1

theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    Nat.totient (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ S, (ℓ - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hpa := hS a (Finset.mem_insert_self a S)
    have hcop : a.Coprime (∏ ℓ ∈ S, ℓ) := by
      apply Nat.Coprime.prod_right
      intro ℓ hℓ
      have hpl := hS ℓ (Finset.mem_insert_of_mem hℓ)
      exact (Nat.coprime_primes hpa hpl).2 (fun h => ha (h ▸ hℓ))
    rw [Nat.totient_mul hcop, Nat.totient_prime hpa,
      ih fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ)]

theorem totient_oddPrimorial (z : ℕ) : Nat.totient (oddPrimorial z) = lam z :=
  totient_prod_primes _ fun _ hℓ => (Finset.mem_filter.1 hℓ).2.1

theorem two_le_lam {z : ℕ} (hz : 3 ≤ z) : 2 ≤ lam z := by
  have h3 : 3 ∈ oddPrimesUpTo z := by
    simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_three, by norm_num⟩
  unfold lam
  rw [← Finset.mul_prod_erase _ _ h3]
  have : 0 < ∏ ℓ ∈ (oddPrimesUpTo z).erase 3, (ℓ - 1) := by
    apply Finset.prod_pos
    intro ℓ hℓ
    have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hℓ)).2.1.two_le
    omega
  calc 2 = (3 - 1) * 1 := by norm_num
    _ ≤ (3 - 1) * ∏ ℓ ∈ (oddPrimesUpTo z).erase 3, (ℓ - 1) := Nat.mul_le_mul_left _ this

/-- Inside one residue class modulo `M(z)`, a group of exactly `Λ(z)` primes is not blocked by
any prime `ℓ ≤ z`. -/
theorem not_dvd_of_class {z r : ℕ} {G : Finset ℕ} (hz : 3 ≤ z)
    (hG : ∀ d ∈ G, d.Prime ∧ d ≠ 2) (hr : ∀ d ∈ G, d % oddPrimorial z = r)
    (hcard : G.card = lam z) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓz : ℓ ≤ z) :
    ¬ ℓ ∣ ∏ d ∈ G, (d - 1) + 1 := by
  have hne : G.Nonempty := Finset.card_pos.1 (by have := two_le_lam hz; omega)
  by_cases h2 : ℓ = 2
  · subst h2
    -- the product is even
    obtain ⟨d0, hd0⟩ := hne
    have hev : 2 ∣ ∏ d ∈ G, (d - 1) := by
      apply dvd_trans _ (Finset.dvd_prod_of_mem _ hd0)
      have hodd := (hG d0 hd0).1.odd_of_ne_two (hG d0 hd0).2
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    omega
  · have := Fact.mk hℓ
    have hℓM : ℓ ∈ oddPrimesUpTo z := by
      simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hℓ, h2⟩
    have hdvdM : ℓ ∣ oddPrimorial z := Finset.dvd_prod_of_mem _ hℓM
    -- every `d ∈ G` is `≡ r (mod ℓ)`
    have hcast : ∀ d ∈ G, (d : ZMod ℓ) = (r : ZMod ℓ) := by
      intro d hd
      rw [ZMod.natCast_eq_natCast_iff', ← hr d hd, Nat.mod_mod_of_dvd _ hdvdM]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_prod, Nat.cast_one]
    have hprod : ∏ d ∈ G, ((d - 1 : ℕ) : ZMod ℓ) = ((r : ZMod ℓ) - 1) ^ lam z := by
      rw [← hcard, ← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro d hd
      have h1 : 1 ≤ d := (hG d hd).1.one_lt.le
      rw [Nat.cast_sub h1, Nat.cast_one, hcast d hd]
    rw [hprod]
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      have := hℓ.two_le
      omega
    by_cases hx : (r : ZMod ℓ) - 1 = 0
    · rw [hx, zero_pow (by have := two_le_lam hz; omega), zero_add]
      exact one_ne_zero
    · have hdiv : ℓ - 1 ∣ lam z := Finset.dvd_prod_of_mem _ hℓM
      obtain ⟨c, hc⟩ := hdiv
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
      intro h
      apply h2ne
      rw [← h]
      norm_num

/-- **Local blocking bounds the size (Proposition 4.3 of the preprint without the algebraic
part).** Let `z ≥ 3` and let `D` be a finite set of odd primes in which every group `G` with
`|G| ≥ 2` has a prime factor `ℓ ≤ z` in `1 + N_G`. Then
`|D| ≤ π_odd(z) + (Λ(z) - 1) Λ(z)`. -/
theorem card_le_of_locallyBlocked {z : ℕ} (hz : 3 ≤ z) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d.Prime ∧ d ≠ 2) (h : LocallyBlocked z D) :
    D.card ≤ (oddPrimesUpTo z).card + (lam z - 1) * lam z := by
  set Ds := D.filter (· ≤ z)
  set Db := D.filter (fun d => ¬ d ≤ z)
  have hsplit : D.card = Ds.card + Db.card := (Finset.card_filter_add_card_filter_not _).symm
  have hs : Ds.card ≤ (oddPrimesUpTo z).card := by
    apply Finset.card_le_card
    intro d hd
    have := Finset.mem_filter.1 hd
    simp only [oddPrimesUpTo, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hD d this.1).1, (hD d this.1).2⟩
  -- the big primes: pigeonhole on residues modulo `M(z)`
  set M := oddPrimorial z
  set t := (Finset.range M).filter (fun m => M.Coprime m)
  have ht : t.card = lam z := by
    rw [← totient_oddPrimorial z]
    rfl
  have hmaps : ∀ d ∈ Db, d % M ∈ t := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    have hMpos : 0 < M := Finset.prod_pos fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.1.pos
    simp only [t, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hMpos, ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    apply Nat.Coprime.prod_left
    intro ℓ hℓ
    have hl := Finset.mem_filter.1 hℓ
    rw [Nat.coprime_primes hl.2.1 (hD d hd'.1).1]
    have := Finset.mem_range.1 hl.1
    omega
  have hb : Db.card ≤ (lam z - 1) * lam z := by
    by_contra hcon
    push Not at hcon
    have hlt : t.card * (lam z - 1) < Db.card := by rw [ht, mul_comm]; exact hcon
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    have hge : lam z ≤ (Db.filter fun x => x % M = r).card := by omega
    obtain ⟨G, hGsub, hGcard⟩ := Finset.exists_subset_card_eq hge
    have hGD : G ⊆ D := fun x hx =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 (hGsub hx)).1).1
    obtain ⟨ℓ, hℓ, hℓz, hdvd⟩ := h G hGD (by have := two_le_lam hz; omega)
    exact not_dvd_of_class hz (fun d hd => hD d (hGD hd))
      (fun d hd => (Finset.mem_filter.1 (hGsub hd)).2) hGcard hℓ hℓz hdvd
  omega

/-- A set of `n` odd numbers `≥ 3` has `ρ ≤ ∏_{i<n} (2i+3)/(2i+2)`: its `i`-th smallest element is
at least `2i + 3`. -/
theorem ratio_le_of_odd (D : Finset ℕ) (hD : ∀ d ∈ D, Odd d ∧ 3 ≤ d) :
    ∏ d ∈ D, ((d : ℝ) / ((d : ℝ) - 1)) ≤
      ∏ i ∈ Finset.range D.card, ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 2)) := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.prod_range_succ]
    have ih' := ih (fun d hd => hD d (Finset.mem_insert_of_mem hd))
    have hcard : 2 * s.card + 3 ≤ a := by
      have hinj : Set.InjOn (fun d => (d - 3) / 2) s := by
        intro x hx y hy hxy
        obtain ⟨⟨k, hk⟩, hx3⟩ := hD x (Finset.mem_insert_of_mem hx)
        obtain ⟨⟨m, hm⟩, hy3⟩ := hD y (Finset.mem_insert_of_mem hy)
        simp only at hxy
        omega
      have hmaps : ∀ d ∈ s, (d - 3) / 2 ∈ Finset.range ((a - 3) / 2) := by
        intro d hd
        have hda := ha d hd
        obtain ⟨⟨k, hk⟩, h3⟩ := hD d (Finset.mem_insert_of_mem hd)
        obtain ⟨⟨m, hm⟩, _⟩ := hD a (Finset.mem_insert_self a s)
        simp only [Finset.mem_range]
        omega
      have := Finset.card_le_card_of_injOn _ hmaps hinj
      simp only [Finset.card_range] at this
      obtain ⟨⟨m, hm⟩, h3⟩ := hD a (Finset.mem_insert_self a s)
      omega
    have ha3 : (3 : ℝ) ≤ a := by exact_mod_cast (hD a (Finset.mem_insert_self a s)).2
    have hc' : 2 * (s.card : ℝ) + 3 ≤ a := by exact_mod_cast hcard
    have hfac : (a : ℝ) / ((a : ℝ) - 1) ≤ (2 * (s.card : ℝ) + 3) / (2 * (s.card : ℝ) + 2) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have hpos1 : 0 ≤ ∏ d ∈ s, ((d : ℝ) / ((d : ℝ) - 1)) := Finset.prod_nonneg fun d hd => by
      have : (3 : ℝ) ≤ d := by exact_mod_cast (hD d (Finset.mem_insert_of_mem hd)).2
      exact div_nonneg (by linarith) (by linarith)
    rw [mul_comm]
    exact mul_le_mul ih' hfac (div_nonneg (by linarith) (by linarith))
      (Finset.prod_nonneg fun i _ => by positivity)

/-- **Local blocking bounds `ρ`.** Under the hypothesis of `card_le_of_locallyBlocked`,
`ρ(D) ≤ ∏_{i<K} (2i+3)/(2i+2)` with `K = π_odd(z) + (Λ(z) - 1) Λ(z)`. -/
theorem ratio_le_of_locallyBlocked {z : ℕ} (hz : 3 ≤ z) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d.Prime ∧ d ≠ 2) (h : LocallyBlocked z D) :
    ∏ d ∈ D, ((d : ℝ) / ((d : ℝ) - 1)) ≤
      ∏ i ∈ Finset.range ((oddPrimesUpTo z).card + (lam z - 1) * lam z),
        ((2 * (i : ℝ) + 3) / (2 * (i : ℝ) + 2)) := by
  have hodd : ∀ d ∈ D, Odd d ∧ 3 ≤ d := fun d hd => by
    have hp := (hD d hd).1
    refine ⟨hp.odd_of_ne_two (hD d hd).2, ?_⟩
    have := hp.two_le
    have := (hD d hd).2
    omega
  refine (ratio_le_of_odd D hodd).trans ?_
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · exact Finset.range_subset_range.2 (card_le_of_locallyBlocked hz hD h)
  · intro i _
    positivity
  · intro i _ _
    rw [le_div_iff₀ (by positivity)]
    linarith

end Erdos51Sprint2
