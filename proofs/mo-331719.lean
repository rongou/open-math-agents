import OMAStatements.S_mo_331719
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have hF : HasFDerivAt F (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := (0:ℂ × ℂ))).prodMk ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0:ℂ × ℂ))).add ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0:ℂ × ℂ))).pow 2))
    refine h.congr_fderiv ?_
    ext v <;> simp
  have hφ : HasFDerivAt φ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := (0:ℂ × ℂ))).prodMk ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0:ℂ × ℂ))).sub ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0:ℂ × ℂ))).pow 2))
    refine h.congr_fderiv ?_
    ext v <;> simp
  refine ⟨?_, ?_, by simp [F], by simp [φ], hF.fderiv, hφ.fderiv, fun z => ⟨?_, ?_⟩⟩
  · simp only [F]; fun_prop
  · simp only [φ]; fun_prop
  · simp [F, φ]
  · simp [F, φ]
