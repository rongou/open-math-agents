import OMAStatements.S_mo_125886

-- Shortens the proof by @marcusbuffett (PR #60625) using the exact catalogue target and cast simplification.

open OMA.S_mo_125886 Finset

theorem OMA.solution : type_of% @OMA.S_mo_125886.main := by
  intro n u v h
  constructor
  · intro i x
    use x + (u i : ℝ)
    simp [quad]
    ring
  · rintro ⟨x, hx⟩
    obtain ⟨i, _, hi⟩ := exists_max_image univ x univ_nonempty
    have hle := hi (i + 1) (mem_univ _)
    have eqn := hx i
    simp [quad] at eqn
    have hz : (x (i+1) - x i - u i) * (x (i+1) - x i - v i) = 0 := by
      linarith only [eqn]
    have hu : (0 : ℝ) < u i := by exact_mod_cast (h i).1
    have hv : (0 : ℝ) < v i := by exact_mod_cast (h i).2
    rcases mul_eq_zero.mp hz with h | h <;> linarith
