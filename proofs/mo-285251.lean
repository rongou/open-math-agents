import OMAStatements.S_mo_285251
import Mathlib

/-- Derivatives of `exp` compositions by the chain rule; `∑ (b E_{rs})² = diag(b_{ii}²)` since
`E_{rs}E_{rs} = δ_{rs}E_{rr}`; the 2×2 upper-triangular exponential solves the matrix ODE
entrywise; the parameter derivative is `w ≠ w(e-1)` since `e ≠ 2`; commutators of upper-triangular
matrices are strictly upper triangular so double commutators vanish; a traceless matrix is
`a[E₁₂,E₂₁] + [H/2, bE₁₂] + [cE₂₁, H/2]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_285251.main := by
  open OMA.S_mo_285251 in
  refine ⟨fun x0 a b t w => ?_, fun N B => ?_, fun u v w huv => ?_, fun w hw => ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun w' => gbmCoord x0 a b t w') (b * gbmCoord x0 a b t w) w := by
      refine ((((hasDerivAt_id w).const_mul b).const_add ((a - b ^ 2 / 2) * t)).exp.const_mul
        x0).congr_deriv ?_
      simp only [gbmCoord, id]; ring
    refine ⟨h1, (h1.const_mul b).congr_deriv (by ring), ?_, by ring⟩
    refine ((((hasDerivAt_id t).const_mul (a - b ^ 2 / 2)).add_const (b * w)).exp.const_mul
      x0).congr_deriv ?_
    simp only [gbmCoord, id]; ring
  · have hE : ∀ r s : Fin N, B r s • elemMat r s = Matrix.single r s (B r s) := by
      intro r s; ext i j
      simp only [Matrix.smul_apply, elemMat, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : i = r
      · subst h1
        by_cases h2 : j = s
        · subst h2; simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    simp_rw [hE]
    rw [← Matrix.sum_single_eq_diagonal]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Matrix.single_mul_single_same]; congr 1; ring
    · intro s _ hs; simp [hs]
    · simp
  · refine ⟨?_, fun t i j => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [expUT2]
    · fin_cases i <;> fin_cases j
      · show HasDerivAt (fun t' => Real.exp (t' * u)) _ t
        refine ((hasDerivAt_id t).mul_const u).exp.congr_deriv ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        show _ = u * Real.exp (t * u) + w * 0
        simp only [id]; ring
      · show HasDerivAt (fun t' => w * (Real.exp (t' * u) - Real.exp (t' * v)) / (u - v)) _ t
        refine ((((hasDerivAt_id t).mul_const u).exp.sub
          ((hasDerivAt_id t).mul_const v).exp).const_mul w |>.div_const (u - v)).congr_deriv ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        show _ = u * (w * (Real.exp (t * u) - Real.exp (t * v)) / (u - v)) + w * Real.exp (t * v)
        have : u - v ≠ 0 := sub_ne_zero.mpr huv
        simp only [id]
        field_simp; ring
      · show HasDerivAt (fun _ => (0 : ℝ)) _ t
        refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        show _ = (0 : ℝ) * Real.exp (t * u) + v * 0
        ring
      · show HasDerivAt (fun t' => Real.exp (t' * v)) _ t
        refine ((hasDerivAt_id t).mul_const v).exp.congr_deriv ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        show _ = (0 : ℝ) * (w * (Real.exp (t * u) - Real.exp (t * v)) / (u - v)) + v * Real.exp (t * v)
        simp only [id]; ring
  · refine ⟨w, ?_, ?_⟩
    · show HasDerivAt (fun u => w * (Real.exp (1 * u) - Real.exp (1 * 0)) / (u - 0)) w 1
      have hf := ((((hasDerivAt_id (1 : ℝ)).const_mul 1).exp.sub_const (Real.exp (1 * 0))).const_mul w)
      have hg := (hasDerivAt_id (1 : ℝ)).sub_const 0
      refine (hf.div hg (by simp)).congr_deriv ?_
      simp; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, elemMat, expUT2]
      intro h
      have he := Real.exp_one_gt_d9
      have : Real.exp 1 - 1 = 1 := by
        have := congrArg (fun x => x / w) h
        field_simp at this
        linarith
      linarith
  · intro A B C D hA hB hC hD
    unfold IsUpperTri2 at hA hB hC hD
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, hA, hB, hC, hD] <;> ring
  · intro A hA
    unfold IsTraceless2 at hA
    refine ⟨!![0, A 0 0; 0, 0], !![0, 0; 1, 0], !![1 / 2, 0; 0, -1 / 2], !![0, A 0 1; 0, 0],
      !![0, 0; A 1 0, 0], !![1 / 2, 0; 0, -1 / 2], by simp [IsTraceless2], by simp [IsTraceless2],
      by norm_num [IsTraceless2], by simp [IsTraceless2], by simp [IsTraceless2],
      by norm_num [IsTraceless2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply] <;> linarith
