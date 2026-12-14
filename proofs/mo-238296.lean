import OMAStatements.S_mo_238296
open OMA.S_mo_238296
-- Any embedding I x N into N works as the constant; all identities except the
-- relabel one hold by rfl, closed uniformly by repeat (intros; constructor).
theorem OMA.solution : type_of% @OMA.S_mo_238296.main := by
  refine ⟨fun _ _ => ⟨(nonempty_embedding_nat _).some, ?_⟩, fun _ _ x _ h => Equiv.ext fun i => (Prod.mk.inj ((x 0).2 (congrArg (· (i, 0)) (h 0)))).1, ?_⟩ <;> repeat' (intros; constructor)
