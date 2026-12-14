import OMAStatements.S_mo_292654
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_292654.main := by
  intro R _ _
  have form (f : R ≃ₗ[R] R) x : f x = x * f 1 := by simpa using f.map_smul x 1
  refine ⟨fun f => ?_, fun u => ⟨.smulOfUnit u, fun _ => rfl⟩, fun f => ⟨fun h => ⟨f 0, fun x => by simpa using h x 0, fun b hb => by simpa using (hb 0).symm⟩, fun ⟨b, hb, _⟩ a x => by simp [hb, add_assoc]⟩, fun f => ⟨fun h x => by simpa using h x 0, fun h a x => by simp [h]⟩, .addRight 1, fun _ _ => by simp [add_assoc], by simp⟩
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one (f.symm 1) (by simpa using (form f.symm (f 1)).symm)
  exact ⟨u, fun x => by rw [form, hu, mul_comm], fun v hv => Units.ext (by simpa [hu] using (hv 1).symm)⟩
