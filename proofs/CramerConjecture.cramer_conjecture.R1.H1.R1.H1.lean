import OMAReductions.R_CramerConjecture_cramer_conjecture_R1_H1_R1
import Mathlib

/-! The second difference of the weighted Chebyshev sum is the tent-weighted sum of the
von Mangoldt function over the window, so the window bound gives the claim with c = 1/(m+1). -/

namespace OMA.CramerH1Bridge

open Finset ArithmeticFunction

noncomputable def Fd (n : ℕ) : ℝ := ∑ k ∈ range n, (Λ k : ℝ) * ((n : ℝ) - k)

theorem key (x h : ℕ) :
    Fd (x + 2 * h) - 2 * Fd (x + h) + Fd x =
      ∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ) +
       ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ) := by
  have e2 : x + 2 * h = (x + h) + h := by ring
  unfold Fd
  rw [e2, sum_range_add, sum_range_add, sum_range_add]
  have A : ∑ k ∈ range x, (Λ k : ℝ) * (((x + h + h : ℕ) : ℝ) - k)
      - 2 * ∑ k ∈ range x, (Λ k : ℝ) * (((x + h : ℕ) : ℝ) - k)
      + ∑ k ∈ range x, (Λ k : ℝ) * (((x : ℕ) : ℝ) - k) = 0 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro k _
    push_cast; ring
  have B : ∑ j ∈ range h, (Λ (x + j) : ℝ) * (((x + h + h : ℕ) : ℝ) - ((x + j : ℕ) : ℝ))
      - 2 * ∑ j ∈ range h, (Λ (x + j) : ℝ) * (((x + h : ℕ) : ℝ) - ((x + j : ℕ) : ℝ))
      = ∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    push_cast; ring
  have C : ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * (((x + h + h : ℕ) : ℝ) - ((x + h + j : ℕ) : ℝ))
      = ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ h := (mem_range.mp hj).le
    rw [Nat.cast_sub hj']
    push_cast; ring
  linarith

theorem fin (x h m : ℕ)
    (hb : (h : ℝ) ^ 2 ≤ ((m : ℝ) + 1) *
      (∑ j ∈ range h, (Λ (x + j) : ℝ) * (j : ℝ) +
       ∑ j ∈ range h, (Λ (x + h + j) : ℝ) * ((h - j : ℕ) : ℝ))) :
    1 / ((m : ℝ) + 1) * (h : ℝ) ^ 2 ≤ Fd (x + 2 * h) - 2 * Fd (x + h) + Fd x := by
  rw [key]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm]
  linarith

end OMA.CramerH1Bridge

open Filter in
theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1.H1 := by
  rintro ⟨C, m, X, hC, hX⟩
  intro F
  refine ⟨(C : ℝ), 1 / ((m : ℝ) + 1), ?_, by positivity, ?_⟩
  · have : (1 : ℝ) ≤ C := by exact_mod_cast hC
    linarith
  · rw [Filter.eventually_atTop]
    exact ⟨X, fun x hx => OMA.CramerH1Bridge.fin x _ m (hX x hx)⟩
