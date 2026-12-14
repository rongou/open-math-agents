import OMAStatements.S_mo_149232
import Mathlib

private lemma int_quad_ne_zero (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + a * b - b ^ 2 ≠ 0 := by
  intro heq
  have h4 : (2 * a + b) ^ 2 = 5 * b ^ 2 := by linarith
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    have ha : a = 0 := by nlinarith
    exact h.elim (fun h' => h' ha) (fun h' => h' rfl)
  have h5 : (5 : ℝ) = ((2 * a + b : ℤ) / (b : ℝ)) ^ 2 := by
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    field_simp [hbR]
    exact_mod_cast h4.symm
  have hrat : Irrational (Real.sqrt 5) :=
    Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  have hsq : Real.sqrt 5 = |((2 * a + b : ℤ) : ℝ) / (b : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, ← h5]
  have hrat' : ¬ Irrational (Real.sqrt 5) := by
    rw [hsq]
    intro hirr
    exact hirr ⟨|((2 * a + b : ℤ) : ℚ) / (b : ℚ)|, by push_cast; rfl⟩
  exact hrat' hrat

theorem OMA.solution : type_of% @OMA.S_mo_149232.main := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, φ; 1, ψ]
  have hdet : A.det = -Real.sqrt 5 := by
    simp [A, Matrix.det_fin_two, φ, ψ]
    ring
  refine ⟨A, ?_, ?_⟩
  · rw [hdet]
    have hpos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hq : x 0 ^ 2 + x 0 * x 1 - x 1 ^ 2 ≠ 0 := int_quad_ne_zero (x 0) (x 1) hne
    have hprod :
        (∑ k : Fin 2, A 0 k * (x k : ℝ)) * (∑ k : Fin 2, A 1 k * (x k : ℝ)) =
          ((x 0 ^ 2 + x 0 * x 1 - x 1 ^ 2 : ℤ) : ℝ) := by
      simp only [Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, φ, ψ]
      push_cast
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hdet, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)),
      div_self (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), hprod]
    have habs : (1 : ℤ) ≤ |x 0 ^ 2 + x 0 * x 1 - x 1 ^ 2| := Int.one_le_abs hq
    exact_mod_cast habs
