import OMAStatements.S_oeis_a387201
import Mathlib

namespace OMA.Aux387201

open OMA.S_oeis_a387201 Finset

/-- A positive number whose prime factors lie in `{2, 3}` is `2 ^ a * 3 ^ b`. -/
lemma smooth_form {n : ℕ} (hn : n ≠ 0) (h : n.primeFactors ⊆ ({2, 3} : Finset ℕ)) :
    ∃ a b : ℕ, n = 2 ^ a * 3 ^ b := by
  refine ⟨n.factorization 2, n.factorization 3, ?_⟩
  have h1 := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset (s := ({2, 3} : Finset ℕ)) _
      (by rw [Nat.support_factorization]; exact h) _ (by intro i _; exact pow_zero i),
    Finset.prod_pair (by norm_num)] at h1
  exact h1.symm

/-- The prime factors of `2 ^ a * 3 ^ b` lie in `{2, 3}`. -/
lemma pf_sub (a b : ℕ) : (2 ^ a * 3 ^ b).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  rcases (Nat.Prime.dvd_mul hp').mp hd with h | h
  · have h2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h)
    simp [h2]
  · have h3 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp (hp'.dvd_of_dvd_pow h)
    simp [h3]

lemma dan_of {n : ℕ} (a b : ℕ) (h : n = 2 ^ a * 3 ^ b) (hn : n ≠ 0) (h1 : (n - 1).Prime)
    (h2 : (n + 1).Prime) : dan n :=
  ⟨hn, h ▸ pf_sub a b, h1, h2⟩

/-- Every Dan number below `2592` is one of nine values. -/
lemma dan_small {n : ℕ} (hlt : n < 2592) (hd : dan n) :
    n ∈ ({4, 6, 12, 18, 72, 108, 192, 432, 1152} : Finset ℕ) := by
  obtain ⟨hn, hs, hp1, hp2⟩ := hd
  obtain ⟨a, b, rfl⟩ := smooth_form hn hs
  have ha : a < 12 := by
    have h1 : 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : 2 ^ a < 2 ^ 12 := by norm_num; omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  have hb : b < 8 := by
    have h1 : 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 3 ^ b < 3 ^ 8 := by norm_num; omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  interval_cases a <;> interval_cases b <;>
    first
      | (exfalso; norm_num at hlt; done)
      | (revert hp1 hp2; norm_num)

lemma dan_set : {n ∈ range 2592 | dan n} = ({4, 6, 12, 18, 72, 108, 192, 432, 1152} : Finset ℕ) := by
  ext n
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hlt, hd⟩
    exact dan_small hlt hd
  · intro h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, dan_of 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, dan_of 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end OMA.Aux387201

theorem OMA.solution : type_of% @OMA.S_oeis_a387201.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [OMA.S_oeis_a387201.center]
  · norm_num [OMA.S_oeis_a387201.center]
  · norm_num [OMA.S_oeis_a387201.center]
  · rw [OMA.Aux387201.dan_set]
    rfl
