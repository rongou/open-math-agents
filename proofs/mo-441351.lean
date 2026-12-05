import OMAStatements.S_mo_441351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  have hobs : OMA.S_mo_441351.observation (fun x => -x) 0 = fun _ => (0 : ℝ) := by
    funext g
    simp [OMA.S_mo_441351.observation]
  have h := (hK (Set.Icc 0 1) measurableSet_Icc).2
  rw [hobs, MeasureTheory.Measure.map_const, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_dirac, Real.volume_Icc, Real.volume_univ] at h
  rcases eq_or_ne (K 0 (Set.Icc 0 1)) 0 with h0 | h0
  · rw [h0] at h
    simp at h
  · rw [smul_eq_mul, ENNReal.top_mul h0] at h
    simp at h
