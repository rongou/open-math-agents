import OMAStatements.S_mo_188931
import Mathlib
open MeasureTheory Complex
abbrev T := AddCircle (1 : ℝ)
noncomputable def e (k : ℤ) : T → ℂ := fourier k
noncomputable def a : T → ℂ := e 1 + e (-1)
noncomputable def wave (z : ℂ) : T → ℂ := a + z • e 0
lemma ce (k : ℤ) : Continuous (e k) := (fourier k).continuous
lemma cw (z : ℂ) : Continuous (wave z) := ((ce 1).add (ce (-1))).add (continuous_const.smul (ce 0))
lemma ie (k : ℤ) : Integrable (e k) AddCircle.haarAddCircle := (ce k).integrable_of_hasCompactSupport (.of_compactSpace _)
lemma coeff (z : ℂ) (k : ℤ) : fourierCoeff (wave z) k = ((if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) + z * (if k = 0 then 1 else 0) := by
  unfold wave a
  rw [fourierCoeff.add ((ie 1).add (ie (-1))) ((ie 0).smul z), fourierCoeff.add (ie 1) (ie (-1))]
  simp only [Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul, e, fourierCoeff_fourier, Pi.single_apply]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188931.main) := by
  intro H
  have lp (z : ℂ) : MemLp (wave z) 2 AddCircle.haarAddCircle := (cw z).memLp_of_hasCompactSupport (.of_compactSpace _)
  have pos (x:T) : ‖wave I x‖ = ‖wave (-I) x‖ := by
    have h : (starRingEnd ℂ) (wave I x) = wave (-I) x := by
      simp only [wave,a,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,fourier_neg,fourier_zero,mul_one,map_add,conj_conj,conj_I]; ring
    rw [←h,norm_conj]
  have mom (k : ℤ) : ‖fourierCoeff (wave I) k‖ = ‖fourierCoeff (wave (-I)) k‖ := by
    rw [coeff,coeff]; by_cases hk : k=0 <;> simp [hk]
  obtain ⟨c, -, hc⟩ := H _ _ (lp I) (lp (-I)) (Filter.Eventually.of_forall pos) mom
  have h : fourierCoeff (wave (-I)) = fourierCoeff (c • wave I) := fourierCoeff_congr_ae hc
  have h1 := congrFun h 1
  have h0 := congrFun h 0
  norm_num [fourierCoeff.const_smul, coeff] at h1 h0
  subst c
  have him := congrArg Complex.im h0
  norm_num at him
