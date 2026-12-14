import OMAReductions.R_oeis_a167440_R1
import Mathlib

-- Step oeis-a167440.R1.H2: hypothesis H2 of reduction oeis-a167440.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Polynomial
open OMA.S_oeis_a167440


namespace OMA.AuxStep
open OMA.S_oeis_a167440

lemma T5 (x : ℚ) : (Polynomial.Chebyshev.T ℚ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  have h2 : Polynomial.Chebyshev.T ℚ 2 = 2 * Polynomial.X ^ 2 - 1 := by
    have := Polynomial.Chebyshev.T_add_two ℚ 0
    simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one] at this
    rw [this]; ring
  have h3 : Polynomial.Chebyshev.T ℚ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have := Polynomial.Chebyshev.T_add_two ℚ 1
    simp only [Polynomial.Chebyshev.T_one] at this
    rw [show (1 + 2 : ℤ) = 3 by norm_num] at this
    rw [this, show (1 : ℤ) + 1 = 2 by norm_num, h2]; ring
  have h4 : Polynomial.Chebyshev.T ℚ 4 = 8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
    have := Polynomial.Chebyshev.T_add_two ℚ 2
    rw [show (2 + 2 : ℤ) = 4 by norm_num] at this
    rw [show (2 + 1 : ℤ) = 3 by norm_num] at this
    rw [this, h3, h2]; ring
  have h5 := Polynomial.Chebyshev.T_add_two ℚ 3
  rw [show (3 + 2 : ℤ) = 5 by norm_num, show (3 + 1 : ℤ) = 4 by norm_num, h3, h4] at h5
  have h5' : Polynomial.Chebyshev.T ℚ 5 = 16 * Polynomial.X ^ 5 - 20 * Polynomial.X ^ 3 + 5 * Polynomial.X := by
    rw [h5]; ring
  rw [h5']; simp

lemma aform (k : ℕ) : a (k + 1) = 2 * (16 * ((2:ℚ) ^ k) ^ 5 - 20 * ((2:ℚ) ^ k) ^ 3 + 5 * (2:ℚ) ^ k) := by
  unfold a gegenbauerC
  simp only [Nat.add_sub_cancel]
  have := T5 ((2:ℚ) ^ k)
  simp only [Nat.cast_ofNat]
  rw [this]
  ring

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a167440_R1.H2 := by
  unfold OMA.R_oeis_a167440_R1.H2
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 2 + 1 := by omega
  have e2 : k + 4 - 2 = k + 1 + 1 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3, show k + 4 = (k + 3) + 1 by rfl, OMA.AuxStep.aform, OMA.AuxStep.aform,
    OMA.AuxStep.aform, OMA.AuxStep.aform]
  simp only [pow_succ]
  ring
