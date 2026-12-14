import OMAStatements.S_mo_352931

open OMA.S_mo_352931

theorem OMA.solution : type_of% @OMA.S_mo_352931.main := by
  intro V _ hV
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hV
  haveI : Nonempty V := ⟨a⟩
  refine ⟨SimpleGraph.connected_top, ?_⟩
  intro u v huv
  simp only [SimpleGraph.top_adj] at huv ⊢
  by_contra h
  push_neg at h
  have key : ∀ w, w = u ∨ w = v := by
    intro w
    by_cases hw : u = w
    · exact Or.inl hw.symm
    · exact Or.inr (h w hw).symm
  rcases key a with rfl | rfl <;> rcases key b with rfl | rfl <;>
    rcases key c with rfl | rfl <;> simp_all
