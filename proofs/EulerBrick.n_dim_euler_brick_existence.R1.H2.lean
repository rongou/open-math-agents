import OMAReductions.R_EulerBrick_n_dim_euler_brick_existence_R1
import Mathlib

/-!
Step `EulerBrick.n_dim_euler_brick_existence.R1.H2`: keep the `m + 3` values
`x_i = (t_i^2 - 1)/(2 t_i)` and append `1`. The new pairs are squares because
`x_i^2 + 1 = ((t_i^2 + 1)/(2 t_i))^2`; the old pairs are the hypothesis.
-/

theorem OMA.solution : OMA.R_EulerBrick_n_dim_euler_brick_existence_R1.H2 := by
  intro m t ht hpair
  have hsq : ∀ i, IsSquare (((t i ^ 2 - 1) / (2 * t i)) ^ 2 + 1) := by
    intro i
    have hi : 1 < t i := ht i
    have h0 : t i ≠ 0 := (by linarith : (0:ℚ) < t i).ne'
    exact ⟨(t i ^ 2 + 1) / (2 * t i), by field_simp; ring⟩
  have hpos : ∀ i, 0 < (t i ^ 2 - 1) / (2 * t i) := by
    intro i
    have hi : 1 < t i := ht i
    apply div_pos <;> nlinarith
  refine ⟨fun i => if h : (i : ℕ) < m + 3 then (t ⟨i, h⟩ ^ 2 - 1) / (2 * t ⟨i, h⟩) else 1, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hpos _
    · exact one_pos
  · intro i j hij
    dsimp only
    by_cases hi : (i : ℕ) < m + 3 <;> by_cases hj : (j : ℕ) < m + 3
    · rw [dif_pos hi, dif_pos hj]
      have hne : (⟨i, hi⟩ : Fin (m + 3)) ≠ ⟨j, hj⟩ := by
        intro h
        apply hij
        have h' := congrArg Fin.val h
        exact Fin.ext h'
      exact hpair hne
    · rw [dif_pos hi, dif_neg hj, one_pow]
      exact hsq _
    · rw [dif_neg hi, dif_pos hj, one_pow, add_comm]
      exact hsq _
    · exfalso
      apply hij
      have := i.2
      have := j.2
      exact Fin.ext (by omega)
