import OMAReductions.R_BusyBeaver_BB_4_R1

/-! The four-state champion halts after 107 transitions. -/
-- Credit: @steveDOTdigital

open Turing BusyBeaver

private def champion : Machine (Fin 2) (Fin 4) := fun q s =>
  match q.val, s.val with
  | 0, 0 => some (some 1, ⟨1, .right⟩)
  | 0, _ => some (some 1, ⟨1, .left⟩)
  | 1, 0 => some (some 0, ⟨1, .left⟩)
  | 1, _ => some (some 2, ⟨0, .left⟩)
  | 2, 0 => some (none, ⟨1, .right⟩)
  | 2, _ => some (some 3, ⟨1, .left⟩)
  | _, 0 => some (some 3, ⟨1, .right⟩)
  | _, _ => some (some 0, ⟨0, .right⟩)

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1.H1 := by
  have stop : champion.multiStep (Machine.init []) 108 = none := rfl
  refine ⟨⟨Fin 2, Fin 4, inferInstance, Fintype.card_fin _, inferInstance,
    inferInstance, Fintype.card_fin _, inferInstance, champion,
    (Machine.isHalting_iff_exists_haltsAt _).2 ⟨107, stop⟩⟩, ?_⟩
  exact Machine.haltingNumber_def _ _ ⟨_, rfl⟩ stop
