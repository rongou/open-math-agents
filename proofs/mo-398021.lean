import OMAStatements.S_mo_398021

open OMA.S_mo_398021

theorem OMA.solution : type_of% @OMA.S_mo_398021.main := by
  intro n m g p S _
  constructor
  · intro h
    refine ⟨p, fun x hx => ?_⟩
    rw [MvPolynomial.eval_mul]
    exact mul_self_pos.mpr (h x hx)
  · rintro ⟨q, hq⟩ x hx h0
    have := hq x hx
    rw [MvPolynomial.eval_mul, h0, zero_mul] at this
    exact lt_irrefl _ this
