import OMAStatements.S_mo_297087
import Mathlib

namespace OMA.MO297087

open OMA.S_mo_297087

open OMA.S_mo_297087

theorem pd_base (i j : Fin 2) (q : Coordinates 2) :
    partialDerivative (baseLengths i) j q = 0 := by
  unfold partialDerivative baseLengths
  simp

theorem pd_total (i j : Fin 3) (p : Coordinates 3) :
    partialDerivative (totalLengths i) j p = if i = 2 ∧ j = 0 then Real.exp (p 0) else 0 := by
  unfold partialDerivative totalLengths
  by_cases hi : i = 2
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · have h : ∀ t : ℝ, Function.update p j t 0 = p 0 :=
        fun t => Function.update_of_ne (Ne.symm hj) _ _
      simp [h, hj]
  · simp [hi]

theorem main' :
    Function.LeftInverse projection zeroSection ∧
    (∀ p, totalLengths 0 p = baseLengths 0 (projection p) ∧
      totalLengths 1 p = baseLengths 1 (projection p) ∧ 0 < totalLengths 2 p) ∧
    ∃ ψ : Coordinates 2 → Spinor, ContDiff ℝ ⊤ ψ ∧
      (∀ q, dirac baseLengths baseGamma ψ q = 0) ∧
      ∃ p, dirac totalLengths gamma (ψ ∘ projection) p ≠ 0 := by
  refine ⟨?_, ?_, fun _ => ![1, 0], contDiff_const, ?_, 0, ?_⟩
  · intro q
    ext i
    fin_cases i <;> simp [projection, zeroSection]
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [totalLengths, baseLengths]
    · simp [totalLengths, baseLengths]
    · simp [totalLengths, Real.exp_pos]
  · intro q
    simp [dirac, connectionCoefficient, frameBracket, pd_base]
  · intro h
    have h0 := congrFun h 0
    simp [dirac, connectionCoefficient, frameBracket, pd_total, Fin.sum_univ_three, gamma,
      totalLengths] at h0
    simp only [Matrix.vecHead, Matrix.vecTail, Function.comp] at h0
    norm_num [Complex.I_ne_zero] at h0

end OMA.MO297087

theorem OMA.solution : type_of% @OMA.S_mo_297087.main := by
  exact OMA.MO297087.main'
