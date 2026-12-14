import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1
import Mathlib

-- Algebraicity passes from a real number to its complex cast.
theorem OMA.alg_cast (x : ℝ) (h : ¬ Transcendental ℚ x) : ¬ Transcendental ℚ (x : ℂ) := by
  unfold Transcendental at h ⊢
  rw [not_not] at h ⊢
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr h

-- exp (t log a) is the cast of the real power a ^ t.
theorem OMA.exp_cast (a t : ℝ) (ha : 0 < a) :
    Complex.exp ((t : ℂ) * (Real.log a : ℂ)) = ((a ^ t : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos ha, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H3 := by
  intro t h2 h3 i j
  have e2 : Complex.exp ((1 : ℂ) * (Real.log 2 : ℂ)) = ((2 : ℝ) : ℂ) := by
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  have e3 : Complex.exp ((1 : ℂ) * (Real.log 3 : ℂ)) = ((3 : ℝ) : ℂ) := by
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  have alg : ∀ q : ℚ, ¬ Transcendental ℚ ((q : ℝ)) := by
    intro q
    unfold Transcendental
    rw [not_not]
    exact isAlgebraic_algebraMap q
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [e2]
    exact OMA.alg_cast 2 (by simpa using alg 2)
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e3]
    exact OMA.alg_cast 3 (by simpa using alg 3)
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [OMA.exp_cast 2 t (by norm_num)]
    exact OMA.alg_cast _ h2
  · show ¬ Transcendental ℚ (Complex.exp ((t : ℂ) * (Real.log 3 : ℂ)))
    rw [OMA.exp_cast 3 t (by norm_num)]
    exact OMA.alg_cast _ h3
