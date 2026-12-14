import OMAStatements.S_mo_89101
import Mathlib
open OMA.S_mo_89101
theorem OMA.solution : type_of% @OMA.S_mo_89101.main := by
  intro R _ I
  have b (T : Term R) : (boundary T).range = T.cycles := by simp [boundary, Finsupp.range_linearCombination]
  refine ⟨fun n => ?_, I.mkQ_surjective, by rw [Submodule.ker_mkQ]; exact b (start I), fun n => b _⟩
  cases n
  · exact inferInstanceAs (Module.Free R R)
  · exact inferInstanceAs (Module.Free R (_ →₀ R))

