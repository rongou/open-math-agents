import OMAStatements.S_oeis_a387205

open OMA.S_oeis_a387205
open Finset

private noncomputable def invSucc (k : ℕ) : ℂ := ((k + 1 : ℕ) : ℂ)⁻¹

private theorem reflectInv (m : ℕ) :
    (∑ k ∈ range m, invSucc (m - 1 - k)) =
      ∑ k ∈ range m, invSucc k :=
  sum_range_reflect invSucc m

private theorem middle (m : ℕ) :
    (∑ k ∈ range m, L (k + 1) * L (m + 1 - (k + 1))) =
      2 * H m / ((m + 1 : ℕ) : ℂ) := by
  have hn : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  calc
    _ = ∑ k ∈ range m, (invSucc k + invSucc (m - 1 - k)) / ((m + 1 : ℕ) : ℂ) := by
      apply sum_congr rfl
      intro k hk
      have hkm := mem_range.mp hk
      have hsub : m + 1 - (k + 1) = m - 1 - k + 1 := by omega
      rw [hsub]
      simp only [L, Nat.add_one_ne_zero, if_false, neg_mul_neg, invSucc]
      have h1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2 : (((m - 1 - k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m - 1 - k)
      have hsum : (((k + 1 : ℕ) : ℂ)) + (((m - 1 - k + 1 : ℕ) : ℂ)) =
          (((m + 1 : ℕ) : ℂ)) := by
        exact_mod_cast (show k + 1 + (m - 1 - k + 1) = m + 1 by omega)
      field_simp
      linear_combination -hsum
    _ = _ := by
      rw [← sum_div, sum_add_distrib, reflectInv]
      change (H m + H m) / _ = _
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a387205.main := by
  intro n
  cases n with
  | zero =>
    simp [coeff, L]
    ring_nf
    simp [Complex.I_sq]
  | succ m =>
    have hn : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hsum : (∑ k ∈ range (m + 1 + 1), L k * L (m + 1 - k)) =
        2 * L 0 * L (m + 1) + 2 * H m / ((m + 1 : ℕ) : ℂ) := by
      rw [sum_range_succ, sum_range_succ']
      simp only [Nat.sub_self, Nat.sub_zero]
      rw [middle]
      ring
    change (((m + 1).factorial : ℕ) : ℂ) * coeff (m + 1) =
      (((m.factorial : ℕ) : ℂ)) * (2 + H m)
    unfold coeff
    rw [hsum]
    simp only [Nat.add_one_ne_zero, if_false, zero_add, Nat.factorial_succ,
      Nat.cast_mul, L, if_true, eq_self]
    field_simp
    ring