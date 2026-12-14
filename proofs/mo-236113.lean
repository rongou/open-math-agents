import OMAStatements.S_mo_236113
import Mathlib

namespace OMA.MO236113

open OMA.S_mo_236113

open OMA.S_mo_236113

theorem main' : 
    ∀ (K : Type) [Field K] [IsAlgClosed K],
      Infinite K ∧
      (∀ p : Polynomial K, p.Splits) ∧
      (∀ p : Polynomial K, p.degree ≠ 0 → ∃ x : K, p.IsRoot x)
    := by
  intro K _ _
  exact ⟨inferInstance, fun p => IsAlgClosed.splits p, fun p hp => IsAlgClosed.exists_root p hp⟩

end OMA.MO236113

theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  exact OMA.MO236113.main'
