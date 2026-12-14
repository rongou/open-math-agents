import OMAStatements.S_mo_114075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114075.main := by
  intro a b hab f hf
  refine ⟨fun x => ∫ t in a..x, f t, by simp, ?_, ?_⟩
  · have hi : IntervalIntegrable f MeasureTheory.volume a b :=
      (hf.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    have := intervalIntegral.continuousOn_primitive_interval' hi (Set.left_mem_uIcc)
    rwa [Set.uIcc_of_le hab.le] at this
  · intro x hx
    have hi : IntervalIntegrable f MeasureTheory.volume a x :=
      ContinuousOn.intervalIntegrable (hf.mono (by
        rw [Set.uIcc_of_le hx.1.le]; exact Set.Icc_subset_Icc le_rfl hx.2.le))
    have hc : ContinuousAt f x := hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_hasDerivAt_right hi
      ((hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx) hc
