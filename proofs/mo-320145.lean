import OMAStatements.S_mo_320145

open OMA.S_mo_320145

theorem OMA.solution : type_of% @OMA.S_mo_320145.main := by
  refine ⟨⟨Polynomial.X ^ 2, by simp, {-1, 0, 1}, by decide, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro d ⟨P, hP, S, hS, h⟩
    by_contra hd
    have : d = 0 := by omega
    subst this
    have h0 : P = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S
        (fun x hx => by have := h x hx; omega) (by omega)
    simp [h0] at hP
