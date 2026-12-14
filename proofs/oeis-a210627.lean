import OMAStatements.S_oeis_a210627
import Mathlib
open Finset

open OMA.S_oeis_a210627


lemma alt_zero (n j : ℕ) (h : j < n) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k : ℤ) ^ j = 0 := by
  simpa [zsmul_eq_mul, fwdDiff_iter_eq_sum_shift] using
    congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) 0

lemma A038049_eq (n : ℕ) : (A038049 n : ℤ) =
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (k : ℤ) ^ (n - 1) := by
  unfold A038049
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm (by omega),
    show n - (n - k) = k by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a210627.main := by
  refine ⟨by decide, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold r
  rw [A038049_eq]
  congr 1
  set g : ℕ → ℤ := fun k => (k : ℤ) ^ (m + 4 - 3) * ((m + 4).choose k : ℤ) *
    ((-1) ^ k * (9 * (k : ℤ) ^ 2 - 32 * k + 24) + (k : ℤ) ^ 2) with hg
  rw [← Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
  have hsplit := sum_range_add_sum_Ico g (show 4 ≤ m + 4 + 1 by omega)
  have hexp : m + 4 - 3 = m + 1 := by omega
  have h4 : ∑ k ∈ range 4, g k = 0 := by
    simp only [sum_range_succ, sum_range_zero, hg, hexp]
    norm_num
  rw [h4, zero_add] at hsplit
  rw [hsplit]
  -- the alternating part vanishes
  have hsign : ∀ k ∈ range (m + 4 + 1), (-1 : ℤ) ^ k =
      (-1) ^ (m + 4) * (-1) ^ (m + 4 - k) := by
    intro k hk
    rw [mem_range] at hk
    rw [← pow_add]
    have : m + 4 + (m + 4 - k) = k + 2 * (m + 4 - k) := by omega
    rw [this, pow_add, pow_mul]; norm_num
  have hsum : ∑ k ∈ range (m + 4 + 1), g k =
      (-1) ^ (m + 4) * (9 * ∑ k ∈ range (m + 4 + 1),
          (-1 : ℤ) ^ (m + 4 - k) * ((m + 4).choose k : ℤ) * (k : ℤ) ^ (m + 3)
        - 32 * ∑ k ∈ range (m + 4 + 1),
          (-1 : ℤ) ^ (m + 4 - k) * ((m + 4).choose k : ℤ) * (k : ℤ) ^ (m + 2)
        + 24 * ∑ k ∈ range (m + 4 + 1),
          (-1 : ℤ) ^ (m + 4 - k) * ((m + 4).choose k : ℤ) * (k : ℤ) ^ (m + 1)) +
      ∑ k ∈ range (m + 4 + 1), ((m + 4).choose k : ℤ) * (k : ℤ) ^ (m + 4 - 1) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hg]
    simp only
    rw [hsign k hk, hexp, show m + 4 - 1 = m + 3 by omega]
    ring
  rw [hsum]; simp [alt_zero]

