import OMAStatements.S_mo_136258

-- Problem: mo-136258
-- Statement: statements/mo-136258.lean (declaration OMA.S_mo_136258.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_136258.main := by
  intro D E _ _ i j k h
  refine ⟨fun s t => match s with
    | .ofNat n => i n t
    | .negSucc 0 => AddMonoidHom.id _
    | .negSucc (_ + 1) => AddMonoidHom.id _,
    fun s t => match s with
    | .ofNat n => j n t
    | .negSucc _ => 0,
    fun s t => match s with
    | .ofNat n => k n t
    | .negSucc _ => 0,
    fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ => rfl,
    fun _ _ => rfl,
    fun s t => ?_⟩
  cases s with
  | ofNat n => exact h n t
  | negSucc m =>
    cases m <;> exact ⟨by ext x; exact ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩,
      by ext x; exact ⟨fun _ => rfl, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
      by ext x; exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨PUnit.unit, hx.symm⟩⟩⟩
