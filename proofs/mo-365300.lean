import OMAStatements.S_mo_365300

-- The constant map T f = 1 is compatible (unit, nonvanishing, multiplicative) but no pullback:
-- every pullback sends 0 to 0, while T sends 0 to 1 (compare at any point of P).
theorem OMA.solution : type_of% @OMA.S_mo_365300.main := fun _ _ => ⟨fun _ => ⟨rfl, fun _ hf _ => hf _, fun _ _ => rfl⟩, fun _ => 1, ⟨rfl, fun _ _ _ => one_ne_zero, fun _ _ => ContMDiffMap.ext fun _ => (mul_one _).symm⟩, fun _ he => one_ne_zero (DFunLike.congr_fun (congrFun he 0) (Classical.choice ‹_›))⟩
