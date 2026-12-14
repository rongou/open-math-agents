import OMAReductions.R_oeis_a188571_R1
import Mathlib

open OMA.S_oeis_a188571

-- oeis-a188571.R1.H2: the order-4 recurrence is the characteristic polynomial x^4 - 4x^3 - 4x^2 + 16x - 8
-- of the linear map quadStep, applied to the second coordinate (it holds for every start vector).
theorem OMA.solution : OMA.R_oeis_a188571_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
  simp only [a, quadPow, quadStep]
  ring
