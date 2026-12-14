import OMAStatements.S_mo_487411

open OMA.S_mo_487411

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  refine ⟨{ toFun := fun e => e • (1 : T), map_one' := one_smul E 1, map_mul' := ?_ },
    fun e => rfl, ?_⟩
  · intro e f
    show (e * f) • (1 : T) = e • (1 : T) * f • (1 : T)
    have h0 := h e f 1 1
    rw [mul_one] at h0
    exact h0.symm
  · intro x hx
    obtain ⟨e, rfl⟩ := MonoidHom.mem_range.mp hx
    rw [Subgroup.mem_center_iff]
    intro g
    show g * (e • (1 : T)) = (e • (1 : T)) * g
    have h1 := h 1 e g 1
    have h2 := h e 1 1 g
    rw [one_smul, one_mul, mul_one] at h1
    rw [one_smul, one_mul, mul_one] at h2
    rw [h1, h2]
