import OMAReductions.R_oeis_a234344_R1
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a234344_R1.H1 := by
  intro n h1 h2
  have : ∀ i < 50, let k := [3, 3, 4, 3, 4, 5, 6, 10, 8, 12, 10, 14, 12, 7, 14, 18, 18, 18, 18, 16, 14, 24, 18, 15, 18, 24, 22, 30, 30, 15, 30, 30, 20, 30, 22, 36, 24, 34, 30, 42, 42, 42, 30, 40, 42, 40, 42, 42, 42, 48].getD i 0
      0 < k ∧ k < i + 6 ∧ k.totient = 2 * (k.totient / 2) ∧ (i + 6 - k).totient = 2 * ((i + 6 - k).totient / 2) ∧ (2 ^ (k.totient / 2) + 3 ^ ((i + 6 - k).totient / 2)).Prime := by decide +kernel
  obtain ⟨a, b, c, d, e⟩ := this (n - 6) (by omega)
  rw [show n - 6 + 6 = n by omega] at *
  exact ⟨_, _, _, a, b, c, d, e⟩
