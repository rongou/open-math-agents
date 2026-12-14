import OMAStatements.S_mo_44807
open Polynomial
-- S = {0}: an invariant p is constant off 0, hence constant by eq_of_infinite_eval_eq, so p 1 = p 0 = 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44807.main) := by
  intro h
  obtain ⟨p, hp, hz⟩ := (h {0} ⟨X, X_ne_zero, not_isUnit_X, by ext; simp⟩).1 (by simp)
  have := eq_of_infinite_eval_eq p (C (p.eval 1)) ((Set.finite_singleton 0).infinite_compl.mono fun c (hc : c ≠ 0) => by simpa using hp (Units.mk0 c hc) 1 1)
  have h0 := hz.subset rfl
  rw [this] at h0
  exact one_ne_zero (hz.superset (by simpa using h0))

