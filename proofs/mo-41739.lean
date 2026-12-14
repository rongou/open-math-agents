import OMAStatements.S_mo_41739
import Mathlib

theorem OMA.W212.arccosDouble (c : ℝ) (hc : 0 ≤ c) :
    Real.arccos (2 * c ^ 2 - 1) = 2 * Real.arccos c := by
  rcases le_or_gt 1 c with h1 | h1
  · rw [Real.arccos_eq_zero.mpr h1, Real.arccos_eq_zero.mpr (by nlinarith)]
    ring
  · have hlo : -1 ≤ c := by linarith
    have hθ0 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
    have hθ1 : Real.arccos c ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hc
    have hcos : Real.cos (2 * Real.arccos c) = 2 * c ^ 2 - 1 := by
      rw [Real.cos_two_mul, Real.cos_arccos hlo h1.le]
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  have key : (∑ i, OMA.S_mo_41739.toSphere v i * OMA.S_mo_41739.toSphere w i) =
      2 * ‖OMA.S_mo_41739.inner2 v w‖ ^ 2 - 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [OMA.S_mo_41739.toSphere, OMA.S_mo_41739.inner2, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hv hw ⊢
    linear_combination (-((w 0).re * (w 0).re + (w 0).im * (w 0).im + ((w 1).re * (w 1).re +
      (w 1).im * (w 1).im))) * hv - hw
  unfold OMA.S_mo_41739.roundDist OMA.S_mo_41739.dFS
  rw [key, OMA.W212.arccosDouble _ (norm_nonneg _)]
