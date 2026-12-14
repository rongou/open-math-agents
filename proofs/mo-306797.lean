import OMAStatements.S_mo_306797
import Mathlib

open OMA.S_mo_306797 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  refine h 1 0 one_pos ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun g : ModularForm _ 0 => g UpperHalfPlane.I) h0
    simp at h1
  · intro n
    rw [ModularForm.one_coe_eq_one, UpperHalfPlane.qExpansion_one, PowerSeries.coeff_one]
    by_cases hn : n = 0 <;> simp [hn]
  · refine ⟨1, fun p _ hp => ?_⟩
    simp [hp.ne_zero]
