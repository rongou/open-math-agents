import OMAStatements.S_mo_509120

namespace OMA.P509120

theorem uniq {n : Type} [Fintype n] [DecidableEq n] (M N N0 : Matrix n n ℝ)
    (h1 : M * N * M = M) (h2 : N * M * N = N) (h3 : (M * N).transpose = M * N)
    (h4 : (N * M).transpose = N * M)
    (g1 : M * N0 * M = M) (g2 : N0 * M * N0 = N0) (g3 : (M * N0).transpose = M * N0)
    (g4 : (N0 * M).transpose = N0 * M) : N = N0 := by
  rw [Matrix.transpose_mul] at h3 h4 g3 g4
  have hMt1 : M.transpose = M.transpose * (M * N0) := by
    conv_lhs => rw [← g1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← g3]
  have hMt2 : M.transpose = (N * M) * M.transpose := by
    conv_lhs => rw [← h1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← h4, Matrix.mul_assoc]
  have eN : N = N * M * N0 := by
    calc N = N * (M * N) := by rw [← Matrix.mul_assoc, h2]
      _ = N * (N.transpose * M.transpose) := by rw [h3]
      _ = N * (N.transpose * (M.transpose * (M * N0))) := by rw [← hMt1]
      _ = N * ((N.transpose * M.transpose) * (M * N0)) := by rw [Matrix.mul_assoc N.transpose]
      _ = N * ((M * N) * (M * N0)) := by rw [h3]
      _ = (N * M * N) * M * N0 := by simp only [Matrix.mul_assoc]
      _ = N * M * N0 := by rw [h2]
  have eN0 : N0 = N * M * N0 := by
    calc N0 = (N0 * M) * N0 := g2.symm
      _ = (M.transpose * N0.transpose) * N0 := by rw [g4]
      _ = ((N * M) * M.transpose * N0.transpose) * N0 := by rw [← hMt2]
      _ = (N * M) * (M.transpose * N0.transpose) * N0 := by simp only [Matrix.mul_assoc]
      _ = (N * M) * (N0 * M) * N0 := by rw [g4]
      _ = N * M * (N0 * M * N0) := by simp only [Matrix.mul_assoc]
      _ = N * M * N0 := by rw [g2]
  rw [eN0]; exact eN

end OMA.P509120

theorem OMA.solution : type_of% @OMA.S_mo_509120.main := by
  intro M hM N h1 h2 h3 h4
  let N0 : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 0, 0, 2/3, -1/3; 0, 0, 0, -1/3, 2/3; 0, 0, 0, 1/3, 1/3; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]
  have hN : N = N0 := by
    apply OMA.P509120.uniq M N N0 h1 h2 h3 h4
    all_goals
      subst hM; ext i j; fin_cases i <;> fin_cases j <;>
        simp [N0, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hsum : ∑ i, ∑ j, N i j = 4 / 3 := by
    rw [hN]; simp [N0, Fin.sum_univ_five]; norm_num
  refine ⟨hsum, ?_⟩
  rintro ⟨k, hk⟩
  rw [hsum] at hk
  have h3k : (3 * k : ℝ) = 4 := by linarith
  have : 3 * k = 4 := by exact_mod_cast h3k
  omega

