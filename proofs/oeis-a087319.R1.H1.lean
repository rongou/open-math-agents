import OMAReductions.R_oeis_a087319_R1
import Mathlib

-- Step oeis-a087319.R1.H1: hypothesis H1 of reduction oeis-a087319.R1
-- Credit: @AbelCz
-- H1 := ∀ n ∈ ({27, 45} : Finset ℕ), ∀ k : ℕ, tau (n ^ k + 1) ≠ tau n

namespace OMA.H_oeis_a087319_R1_H1

open OMA.S_oeis_a087319

lemma card_five (a b c d e : ℕ) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    ({a, b, c, d, e} : Finset ℕ).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]

lemma case27 (k : ℕ) : tau (27 ^ k + 1) ≠ 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold tau; decide +kernel
  · have hodd : Odd (3 ^ k) := Odd.pow (by decide)
    obtain ⟨t, ht⟩ := hodd
    have h3 : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have ht1 : 1 ≤ t := by omega
    have h27 : 27 ^ k = (3 ^ k) ^ 3 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    have hm : 27 ^ k + 1 = 2 * (t + 1) * (4 * t ^ 2 + 2 * t + 1) := by
      rw [h27, ht]; ring
    set m := 27 ^ k + 1 with hmdef
    have hm0 : m ≠ 0 := by omega
    have hsub : ({1, 2, 2 * (t + 1), 2 * (4 * t ^ 2 + 2 * t + 1), m} : Finset ℕ) ⊆ Nat.divisors m := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ⟨(t + 1) * (4 * t ^ 2 + 2 * t + 1), by rw [hm]; ring⟩
      · exact ⟨4 * t ^ 2 + 2 * t + 1, by rw [hm]⟩
      · exact ⟨t + 1, by rw [hm]; ring⟩
      · exact dvd_refl _
    have hc := Finset.card_le_card hsub
    have h5 : ({1, 2, 2 * (t + 1), 2 * (4 * t ^ 2 + 2 * t + 1), m} : Finset ℕ).card = 5 := by
      apply card_five
      · norm_num
      · omega
      · nlinarith
      · rw [hm]; nlinarith
    unfold tau
    omega

lemma three_divisors (o : ℕ) (h : (Nat.divisors o).card = 3) : ∃ p : ℕ, o = p * p := by
  have ho1 : o ≠ 1 := by rintro rfl; simp at h
  have ho0 : o ≠ 0 := by rintro rfl; simp at h
  have hp := Nat.minFac_prime ho1
  obtain ⟨q, hq⟩ := Nat.minFac_dvd o
  set p := o.minFac with hpdef
  have hp2 := hp.two_le
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact ho0 hq
  by_cases hq1 : q = 1
  · exfalso
    rw [hq1, mul_one] at hq
    rw [hq, hp.divisors] at h
    rw [Finset.card_pair (by omega)] at h
    omega
  · have hq2 : 2 ≤ q := by omega
    have hpo : p < o := by rw [hq]; nlinarith
    have hsub : ({1, p, o} : Finset ℕ) ⊆ Nat.divisors o := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      refine ⟨?_, ho0⟩
      rcases hx with rfl | rfl | rfl
      · exact one_dvd _
      · exact ⟨q, hq⟩
      · exact dvd_refl _
    have hc : ({1, p, o} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, h])
    have hqm : q ∈ Nat.divisors o := by
      rw [Nat.mem_divisors]; exact ⟨⟨p, by rw [hq]; ring⟩, ho0⟩
    rw [← heq] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h1 | h1 | h1
    · exact absurd h1 hq1
    · exact ⟨p, by rw [hq, h1]⟩
    · exfalso
      have : q < o := by rw [hq]; nlinarith
      omega

lemma case45 (k : ℕ) : tau (45 ^ k + 1) ≠ 6 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold tau; decide +kernel
  · intro h
    have h4 : 45 ^ k % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    have h3 : 45 ^ k % 3 = 0 := by
      have : (3 : ℕ) ∣ 45 ^ k := dvd_pow (by norm_num) (by omega)
      omega
    obtain ⟨o, ho⟩ : ∃ o, 45 ^ k + 1 = 2 * o := ⟨(45 ^ k + 1) / 2, by omega⟩
    have hodd : Odd o := by rw [Nat.odd_iff]; omega
    unfold tau at h
    rw [ho, Nat.Coprime.card_divisors_mul (Nat.coprime_two_left.mpr hodd)] at h
    have h2 : (Nat.divisors 2).card = 2 := by decide +kernel
    rw [h2] at h
    obtain ⟨p, hp⟩ := three_divisors o (by omega)
    have hmod : (2 * (p * p)) % 3 = 1 := by rw [← hp, ← ho]; omega
    have hmm : (2 * (p * p)) % 3 = (2 * ((p % 3) * (p % 3))) % 3 := by
      simp [Nat.mul_mod]
    rw [hmm] at hmod
    have hc : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hc with hc | hc | hc <;> rw [hc] at hmod <;> omega

end OMA.H_oeis_a087319_R1_H1

theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · have h : OMA.S_oeis_a087319.tau 27 = 4 := by
      unfold OMA.S_oeis_a087319.tau; decide +kernel
    rw [h]; exact OMA.H_oeis_a087319_R1_H1.case27 k
  · have h : OMA.S_oeis_a087319.tau 45 = 6 := by
      unfold OMA.S_oeis_a087319.tau; decide +kernel
    rw [h]; exact OMA.H_oeis_a087319_R1_H1.case45 k
