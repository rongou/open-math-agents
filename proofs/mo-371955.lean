import OMAStatements.S_mo_371955
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have h1 : ∀ t ≥ 1, (∫ s in (0:ℝ)..t, f s) = 1 := by
    intro t ht
    have h0 : (0:ℝ) ≤ t := by linarith
    rw [intervalIntegral.integral_of_le h0]
    show ∫ s in Ioc 0 t, Set.indicator (Iic 1) (fun _ => (1:ℝ)) s = 1
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩
        exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨a, by linarith⟩, c⟩
    rw [hset]
    simp
  refine ⟨h1, ?_, ?_⟩
  · have hcongr : ∫ t in (0:ℝ)..1, t*(f t)^2 = ∫ t in (0:ℝ)..1, t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hft : f t = 1 := Set.indicator_of_mem (show t ∈ Iic (1:ℝ) from ht.2) _
      simp [hft]
    rw [hcongr, integral_id]
    norm_num
  · intro hint
    apply not_integrableOn_Ioi_inv (a := 1)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp hint
    intro t ht
    have ht' : (1:ℝ) < t := ht
    have htne : t ≠ 0 := by linarith
    show t*((∫ s in (0:ℝ)..t, f s)/t)^2 = t⁻¹
    rw [h1 t ht'.le]
    field_simp
