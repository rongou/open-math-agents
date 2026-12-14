import OMAStatements.S_mo_27652

theorem OMA.solution : type_of% @OMA.S_mo_27652.main := by
  intro A
  have hch : A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two,
        Fin.sum_univ_two] <;> ring
  constructor
  · rintro ⟨c, hc⟩
    by_cases hdet : A.det = 0
    · exact Or.inr hdet
    · left
      have hlin : (A.trace - c) • A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [sub_smul, ← hc, hch]
        abel
      have hne : A.trace - c ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hlin
        have h00 := congr_fun (congr_fun hlin 0) 0
        simp at h00
        exact hdet h00.symm
      refine ⟨(A.trace - c)⁻¹ * A.det, ?_⟩
      have h1 := congr_arg ((A.trace - c)⁻¹ • ·) hlin
      simp [smul_smul, inv_mul_cancel₀ hne] at h1
      exact h1
  · rintro (⟨c, rfl⟩ | hdet)
    · refine ⟨c, ?_⟩
      simp [pow_two]
    · refine ⟨A.trace, ?_⟩
      rw [hch, hdet, zero_smul, sub_zero]
