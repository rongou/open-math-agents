import OMAStatements.S_arxiv_2410_02020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_02020.main := by
  intro J hJ1
  have hJ : (0 : ℝ) < J := by exact_mod_cast hJ1
  set A : ℝ := ((J : ℝ) + 1) / Real.sqrt J with hAdef
  set p : ℝ := (J : ℝ) / (J + 1) with hp
  have hA : 0 < A := div_pos (by positivity) (Real.sqrt_pos.2 hJ)
  have hA2 : A ^ 2 = ((J : ℝ) + 1) ^ 2 / J := by rw [hAdef, div_pow, Real.sq_sqrt hJ.le]
  have hc : p * (p - 1) * A ^ 2 = -1 := by
    rw [hA2, hp]; field_simp; ring
  have hc2 : (p * A) ^ 2 = J := by
    rw [mul_pow, hA2, hp]; field_simp
  refine ⟨fun t => p * A * (A * t) ^ (p - 1), fun t ht => ?_⟩
  have hu : 0 < A * t := mul_pos hA ht
  have hlin : HasDerivAt (fun y : ℝ => A * y) (A * 1) t := (hasDerivAt_id' t).const_mul A
  refine ⟨?_, ?_, ?_⟩
  · refine (hlin.rpow_const (p := p) (Or.inl hu.ne')).congr_deriv ?_
    ring
  · refine ((hlin.rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul (p * A)).congr_deriv ?_
    rw [← Real.rpow_mul hu.le, show p - 1 - 1 = p * (-((J : ℝ) + 2) / J) by
      rw [hp]; field_simp; ring]
    linear_combination (A * t) ^ (p * (-((J : ℝ) + 2) / J)) * hc
  · show (p * A * (A * t) ^ (p - 1)) ^ 2 = _
    rw [← Real.rpow_mul hu.le, show p * (-2 / (J : ℝ)) = (p - 1) + (p - 1) by
      rw [hp]; field_simp; ring, Real.rpow_add hu]
    linear_combination ((A * t) ^ (p - 1)) ^ 2 * hc2
