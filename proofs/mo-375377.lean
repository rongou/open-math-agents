import OMAStatements.S_mo_375377

open OMA.S_mo_375377

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  refine ⟨fun V _ _ _ => (Module.bijective_dual_eval ℂ V).2, ?_⟩
  intro hs
  have hb : Function.Bijective (Module.Dual.eval ℂ (ℕ →₀ ℂ)) :=
    ⟨(Finsupp.basisSingleOne (R := ℂ) (ι := ℕ)).eval_injective, hs⟩
  haveI : Module.IsReflexive ℂ (ℕ →₀ ℂ) := ⟨hb⟩
  have h1 : Module.rank ℂ (ℕ →₀ ℂ) < Cardinal.aleph0 := Module.rank_lt_aleph0 ℂ _
  rw [rank_finsupp_self, Cardinal.lift_id, Cardinal.mk_nat] at h1
  exact lt_irrefl _ h1
