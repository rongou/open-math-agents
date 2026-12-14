import OMAStatements.S_mo_180689

open OMA.S_mo_180689

namespace OMA.P_mo_180689

lemma feas_all (y : Fin 1 → ℝ) :
    y ∈ feasible (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 := fun i => i.elim0

end OMA.P_mo_180689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180689.main) := by
  intro h
  obtain ⟨v, hv, -⟩ := h 0 1 0 0 0
    ⟨0, OMA.P_mo_180689.feas_all 0, fun y _ => by simp⟩
  rw [mem_extremePoints_iff_left] at hv
  have h1 := hv.2 (v - 1) (OMA.P_mo_180689.feas_all _) (v + 1)
    (OMA.P_mo_180689.feas_all _) (mem_openSegment_sub_add v 1)
  have h2 : (1 : Fin 1 → ℝ) = 0 := by
    have := congrArg (fun w => v - w) h1
    simpa using this
  have h3 := congrFun h2 0
  simp at h3
