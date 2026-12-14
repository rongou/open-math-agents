import OMAStatements.S_mo_231932
import Mathlib

open OMA.S_mo_231932


theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have hq : (0:ℝ) < 1 - p := by linarith
  have hp0 := hp.ne'
  have hq0 := hq.ne'
  refine ⟨fun x hx0 hx1 => ?_, fun b u hu0 hu1 => ?_⟩
  · unfold enc dec
    by_cases hxp : x < p
    · rw [if_pos hxp]
      refine ⟨div_nonneg hx0 hp.le, (div_lt_one hp).mpr hxp, ?_⟩
      simp
      field_simp
    · rw [if_neg hxp]
      push_neg at hxp
      refine ⟨div_nonneg (by linarith) hq.le, (div_lt_one hq).mpr (by linarith), ?_⟩
      simp
      field_simp
      ring
  · cases b
    · have h2 : (1-p)*u < 1 - p := by nlinarith
      have := mul_nonneg hq.le hu0
      refine ⟨by simp [dec]; linarith, by simp [dec]; linarith, ?_⟩
      simp [enc, dec]
      rw [if_neg (by linarith)]
      field_simp
    · have h2 : p*u < p := by nlinarith
      refine ⟨mul_nonneg hp.le hu0, by simp [dec]; linarith, ?_⟩
      simp [enc, dec, h2, hp0]
