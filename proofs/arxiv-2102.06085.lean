import OMAStatements.S_arxiv_2102_06085
import Mathlib

namespace OMA.P_arxiv_2102_06085

open MeasureTheory Set

lemma image_good_null (T : ℝ) (e : ℝ → ℝ) (B : Set ℝ)
    (h : ∀ t ∈ Set.Icc 0 T \ B, HasDerivWithinAt e 0 (Set.Icc 0 T) t) :
    volume (e '' (Set.Icc 0 T \ B)) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
  · intro x hx
    have h1 := ((h x hx).mono (Set.sdiff_subset : Set.Icc 0 T \ B ⊆ Set.Icc 0 T)).hasFDerivWithinAt
    simpa using h1
  · intro x _
    simp [ContinuousLinearMap.det]

lemma image_bad_null (T : ℝ) (θ : NNReal) (e : ℝ → ℝ) (B : Set ℝ) (C : NNReal)
    (hθ : 0 < θ) (hC : HolderOnWith C θ e (Set.Icc 0 T)) (hBs : B ⊆ Set.Icc 0 T)
    (hB : μH[(θ : ℝ)] B = 0) : volume (e '' B) = 0 := by
  rw [← hausdorffMeasure_real]
  have h1 := (hC.mono hBs).hausdorffMeasure_image_le hθ (d := 1) zero_le_one
  rw [mul_one, hB, mul_zero] at h1
  exact nonpos_iff_eq_zero.mp h1

theorem solution_main : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ _ ⟨C, hC⟩ _ hBs hB hd t ht
  have hcont : ContinuousOn e (Set.Icc 0 T) := hC.continuousOn hθ
  have hnull : volume (e '' Set.Icc 0 T) = 0 := by
    rw [← sdiff_union_of_subset hBs, image_union]
    exact measure_union_null (image_good_null T e B hd) (image_bad_null T θ e B C hθ hC hBs hB)
  have hu : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hv : volume (Set.uIcc (e 0) (e t)) = 0 :=
    measure_mono_null ((intermediate_value_uIcc (hcont.mono hu)).trans (image_mono hu)) hnull
  rw [Real.volume_interval] at hv
  have : |e t - e 0| = 0 := by
    simpa using hv
  linarith [abs_eq_zero.mp this]

end OMA.P_arxiv_2102_06085

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main :=
  OMA.P_arxiv_2102_06085.solution_main
