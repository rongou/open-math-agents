import OMAStatements.S_mo_156921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hnn hsum hdep hind b z
  simp only [OMA.S_mo_156921.pX, OMA.S_mo_156921.pY, Finset.sum_filter, Fin.sum_univ_two] at *
  by_cases h : f 0 = f 1
  · have hb : ∀ b : Fin 2, f b = f 0 := by
      intro b; fin_cases b
      · rfl
      · exact h.symm
    rw [hb b, hb 1]
    by_cases hz : f 0 = z
    · simp only [hz, if_true]
      have hs : p 0 0 + p 1 0 + (p 0 1 + p 1 1) = 1 := by linarith
      rw [hs, mul_one]
    · simp only [hz, if_false]; ring
  · exfalso
    have h1 := hind 0 (f 0)
    have h2 := hind 1 (f 0)
    have h3 := hind 0 (f 1)
    have h4 := hind 1 (f 1)
    simp only [h, Ne.symm h, if_true, if_false, add_zero, zero_add] at h1 h2 h3 h4
    obtain ⟨a, c, hne⟩ := hdep
    fin_cases a <;> fin_cases c <;> simp at hne <;> apply hne <;> linarith
