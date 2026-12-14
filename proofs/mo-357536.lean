import OMAStatements.S_mo_357536
import Mathlib

open OMA.S_mo_357536

theorem OMA.solution : type_of% @OMA.S_mo_357536.main := by
  intro n v w
  apply le_antisymm <;>
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  · refine ⟨?_, Submodule.subset_span (by simp)⟩
    have hv : v = (v + w) - w := by abel
    rw [hv]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact ⟨Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)),
      Submodule.subset_span (by simp)⟩