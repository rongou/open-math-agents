import OMAStatements.S_mo_93973
import Mathlib

open OMA.S_mo_93973

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_93973.main := by
  intro p hp
  constructor
  · simp [powerSum, show p ≠ 0 by omega]
  intro n
  let q : ℕ → ℤ := fun i => (((n+1 : ℕ) : ℤ)-2*i)^p * (p.choose i : ℤ)
  have e : q (n+1) = (-((n+1 : ℕ) : ℤ))^p * (p.choose (n+1) : ℤ) := by
    dsimp [q]
    ring
  have e₀ : q 0 = ((n+1 : ℕ) : ℤ)^p := by simp [q]
  rw [show powerSum (n+1) p = q (n+1) + (∑ i ∈ range n, q (i+1)) + q 0 by
    change (∑ i ∈ range (n+1+1), q i) = _
    rw [sum_range_succ, sum_range_succ']
    ring, e, e₀]
  rw [show _ + (∑ i ∈ range n, q (i+1)) + _ - _ = ∑ i ∈ range n, q (i+1) by ring]
  have term (i : ℕ) (hi : i ∈ range n) :
      |q (i+1)| ≤ ((n-1 : ℕ) : ℤ)^p * (p.choose (i+1) : ℤ) := by
    simp at hi
    simp only [q, abs_mul, abs_pow, Nat.abs_cast]
    gcongr
    rw [abs_le]
    omega
  have s₁ : (∑ i ∈ range n, p.choose (i+1)) ≤ n*p^n := by
    calc
      _ ≤ ∑ _i ∈ range n, p^n := sum_le_sum fun i hi =>
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by simp at hi; omega))
      _ = _ := by simp
  have s₂ : (∑ i ∈ range n, p.choose (i+1)) ≤ 2^p := by
    have sub : ∑ i ∈ range (n+1), p.choose i ≤ ∑ i ∈ range (p+1), p.choose i := by
      by_cases h : n ≤ p
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by simp)
      · exact le_of_eq (sum_subset (s₁ := range (p+1)) (s₂ := range (n+1))
          (range_mono (by omega)) (by intro i _ hi; exact Nat.choose_eq_zero_of_lt (by simp at hi; omega))).symm
    rw [Nat.sum_range_choose, sum_range_succ'] at sub
    omega
  calc
    _ ≤ ∑ i ∈ range n, |q (i+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, ((n-1 : ℕ) : ℤ)^p * (p.choose (i+1) : ℤ) := sum_le_sum term
    _ = ((n-1 : ℕ) : ℤ)^p * ((∑ i ∈ range n, p.choose (i+1) : ℕ) : ℤ) := by
      simp [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast le_min s₂ s₁) (by positivity)

