import OMAStatements.S_mo_272554
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_272554.main := by
  intro X D _ _ _ _ x
  have h (f : C(X, D)) : f = .const X (f x) := ContinuousMap.ext fun y => PreconnectedSpace.constant inferInstance f.continuous
  exact ⟨h, fun f g => ⟨fun ⟨H⟩ => by simpa using PreconnectedSpace.constant inferInstance (f := fun t => H (t, x)) (by fun_prop) (x := 0) (y := 1), fun e => by rw [h f, h g, e]⟩, fun d => ⟨.const X d, rfl⟩⟩

