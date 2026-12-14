import OMAStatements.S_mo_447887
 theorem OMA.solution : type_of% @OMA.S_mo_447887.main := by
  intro G _ h c hc
  let U : Subgroup G :=
    { carrier := {x | ∃ n, x ∈ c n}
      one_mem' := ⟨0, (c 0).one_mem⟩
      mul_mem' := by
        rintro a b ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨max i j, (c (max i j)).mul_mem (hc (le_max_left _ _) hi) (hc (le_max_right _ _) hj)⟩
      inv_mem' := by
        rintro a ⟨i, hi⟩
        exact ⟨i, (c i).inv_mem hi⟩ }
  have hfg : U.FG := by
    obtain ⟨n, f, hf, _⟩ := (h U).out
    exact (Group.fg_iff_subgroup_fg U).mp (Group.fg_of_surjective hf)
  obtain ⟨s, hs, hfin⟩ := U.fg_iff.mp hfg
  have hbound : ∀ t : Set G, t.Finite → t ⊆ U → ∃ N, t ⊆ c N := by
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | @insert a t ha ht ih =>
      intro hsub
      obtain ⟨i, hi⟩ := hsub (Set.mem_insert a t)
      obtain ⟨j, hj⟩ := ih (fun x hx => hsub (Set.mem_insert_of_mem a hx))
      refine ⟨max i j, ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · exact hc (le_max_left _ _) hi
      · exact hc (le_max_right _ _) (hj hx)
  obtain ⟨N, hN⟩ := hbound s hfin (by rw [← hs]; exact Subgroup.subset_closure)
  have hUN : U ≤ c N := by rw [← hs]; exact (Subgroup.closure_le _).mpr hN
  refine ⟨N, fun n hn => le_antisymm ?_ (hc hn)⟩
  intro x hx
  exact hUN ⟨n, hx⟩
