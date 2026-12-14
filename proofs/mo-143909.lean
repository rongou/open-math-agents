import OMAStatements.S_mo_143909

open OMA.S_mo_143909

theorem OMA.solution : type_of% @OMA.S_mo_143909.main := by
  intro G inst
  classical
  constructor
  · intro h a b
    obtain ⟨c, n, m, rfl, rfl⟩ := h a b
    exact zpow_mul_comm c n m
  constructor
  · intro h H hH
    obtain ⟨s, rfl⟩ := hH
    have aux : ∀ t : Finset G, ∃ c : G, ∀ x ∈ t, x ∈ Subgroup.zpowers c := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        exact ⟨1, by simp⟩
      | insert a t hat ih =>
        obtain ⟨c, hc⟩ := ih
        obtain ⟨d, n, m, ha, hd⟩ := h a c
        refine ⟨d, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Subgroup.mem_zpowers_iff.mpr ⟨n, ha.symm⟩
        · exact Subgroup.zpowers_le_of_mem
            (Subgroup.mem_zpowers_iff.mpr ⟨m, hd.symm⟩) (hc x hx)
    obtain ⟨c, hc⟩ := aux s
    apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers c)
    exact (Subgroup.closure_le _).mpr (fun x hx => hc x hx)
  · intro h a b
    let s : Finset G := {a, b}
    let H := Subgroup.closure (↑s : Set G)
    have hH : H.FG := ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp (h H hH)
    have ha : a ∈ H := Subgroup.subset_closure (by simp [s])
    have hb : b ∈ H := Subgroup.subset_closure (by simp [s])
    rw [← hc] at ha hb
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨c, n, m, hn.symm, hm.symm⟩
