import OMAStatements.S_mo_381732
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨fun x y hx hy => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i), ?_⟩
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨Pi.single ⟨0, by omega⟩ 1, Pi.single ⟨1, by omega⟩ 1, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · by_cases h : i = ⟨0, by omega⟩ <;> simp [Pi.single_apply, h]
  · by_cases h : i = ⟨1, by omega⟩ <;> simp [Pi.single_apply, h]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply]
  · simp [OMA.S_mo_381732.dot, Pi.single_apply, hne]
