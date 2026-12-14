import OMAStatements.S_mo_201128
import Mathlib

open OMA.S_mo_201128 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_201128.main := by
  intro f M L hM hL hf hp
  let D := L / f M
  have hD : 0 < D := div_pos hL hf
  have hnD : ∀ᵐ t : ℝ ∂volume, t ≠ D := by simp [ae_iff]
  have he : (fun t => fullLoad M D t * f (fullLoad M D t)) =ᵐ[volume.restrict (Set.Ioc 0 D)] (fun _ => M * f M) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := D)), ae_restrict_of_ae (s := Set.Ioc 0 D) hnD] with t ht hn
    simp [fullLoad, ht.1, lt_of_le_of_ne ht.2 hn]
  constructor
  · change Transport f M L D (fullLoad M D)
    refine ⟨hD, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fullLoad]
    · simp [fullLoad]
    · intro t ht
      by_cases hi : t ∈ Set.Ioo 0 D <;> simp [fullLoad, hi, hM.le]
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le]
      exact Integrable.congr (integrableOn_const (s := Set.Ioc 0 D) (μ := volume) (C := M * f M) (measure_Ioc_lt_top.ne)) he.symm
    · rw [intervalIntegral.integral_of_le hD.le, integral_congr_ae he]
      simp [hD.le, D] <;> field_simp <;> ring
  · intro T w hw
    obtain ⟨hT, _, _, hb, hi, heq⟩ := hw
    have h := intervalIntegral.integral_mono_on hT.le hi (intervalIntegrable_const (b := T)) (fun t ht => hp _ (hb t ht))
    rw [heq, intervalIntegral.integral_const] at h
    have h' : M * L ≤ T * (M * f M) := by simpa [smul_eq_mul] using h
    apply (div_le_iff₀ hf).2
    have hbound : M * L ≤ M * (T * f M) := by
      nlinarith [h']
    exact le_of_mul_le_mul_left hbound hM
