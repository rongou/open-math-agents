import OMAStatements.S_mo_58014
open OMA.S_mo_58014
theorem OMA.solution : type_of% @OMA.S_mo_58014.main := fun P _ _ => by
  classical
  let e := Fintype.equivFin P
  refine ⟨⟨.ofMapLEIff (fun x => {i | e.symm i ≤ x}) fun x y => ⟨fun h => by simpa using @h (e x) (by simp), fun h i hi => hi.trans h⟩⟩, fun k => ⟨fun ⟨e⟩ => ⟨fun i x => if i ∈ e x then 1 else 2, fun x y => ?_⟩,
    fun ⟨c, h⟩ => ⟨.ofMapLEIff (fun x => {i | ∃ a, c i a = 1 ∧ a ≤ x}) fun x y => ⟨fun s => by_contra fun n => let ⟨i, u, v⟩ := (h x y).1 n; let ⟨a, w, z⟩ := s ⟨x, u, le_rfl⟩; (h a y).2 ⟨i, w, v⟩ z, fun s i ⟨a, u, v⟩ => ⟨a, u, v.trans s⟩⟩⟩⟩⟩
  rw [← e.le_iff_le]; change ¬ e x ⊆ e y ↔ _; simp; exact not_congr e.le_iff_le.symm |>.trans Set.not_subset
