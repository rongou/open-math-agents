import OMAStatements.S_mo_460203

open OMA.S_mo_460203

private def leftArm {α β : Type} : α ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

@[simp] private theorem leftArm_map {α β γ δ : Type} (f : α → γ) (g : β → δ)
    (s : α ⊕ β) : leftArm (Sum.map f g s) = leftArm s := by
  cases s <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor
  · intro η hη
    have hL : leftArm (η 0 1 0 (fun _ => .inl 0)) = true := by
      cases η 0 1 0 (fun _ => .inl 0) with
      | inl _ => rfl
      | inr f => exact (f id).elim0
    have hR : leftArm (η 0 0 1 (fun _ => .inr 0)) = false := by
      cases η 0 0 1 (fun _ => .inr 0) with
      | inl f => exact (f id).elim0
      | inr _ => rfl
    have hl : leftArm (η 0 1 1 (fun _ => .inl 0)) = true := by
      simpa [hL] using congrArg leftArm (hη.2.2 0 1 0 1 Fin.elim0 (fun _ => .inl 0))
    have hr : leftArm (η 0 1 1 (fun _ => .inr 0)) = false := by
      simpa [hR] using congrArg leftArm (hη.2.1 0 0 1 1 Fin.elim0 (fun _ => .inr 0))
    have hl' : leftArm (η 1 1 1 (fun _ => .inl 0)) = true := by
      simpa [hl] using congrArg leftArm (hη.1 0 1 1 1 Fin.elim0 (fun _ => .inl 0))
    have hr' : leftArm (η 1 1 1 (fun _ => .inr 0)) = false := by
      simpa [hr] using congrArg leftArm (hη.1 0 1 1 1 Fin.elim0 (fun _ => .inr 0))
    have same : (fun _ : Fin 1 → Fin 0 => (Sum.inl 0 : Fin 1 ⊕ Fin 1)) =
        (fun _ => .inr 0) := by
      funext f
      exact (f 0).elim0
    rw [same, hr'] at hl'
    contradiction
  · intro η hη
    have hL : leftArm (η 1 1 0 (fun _ => .inl 0)) = true := by
      cases η 1 1 0 (fun _ => .inl 0) with
      | inl _ => rfl
      | inr f => exact (f id).elim0
    have hR : leftArm (η 0 1 1 (fun _ => .inr 0)) = false := by
      cases η 0 1 1 (fun _ => .inr 0) with
      | inl f => exact (f Fin.elim0).elim0
      | inr _ => rfl
    have hl : leftArm (η 1 1 1 (fun _ => .inl 0)) = true := by
      simpa [hL] using congrArg leftArm (hη.2.2 1 1 0 1 Fin.elim0 (fun _ => .inl 0))
    have hr : leftArm (η 1 1 1 (fun _ => .inr 0)) = false := by
      simpa [hR] using congrArg leftArm (hη.1 0 1 1 1 Fin.elim0 (fun _ => .inr 0))
    let g : (Fin 1 → Fin 2) → Fin 1 ⊕ Fin 1 := fun f =>
      if f 0 = 0 then .inl 0 else .inr 0
    have hl' : true = leftArm (η 1 2 1 g) := by
      simpa [g, Function.comp_def, hl] using congrArg leftArm (hη.2.1 1 1 2 1 (fun _ => 0) g)
    have hr' : false = leftArm (η 1 2 1 g) := by
      simpa [g, Function.comp_def, hr, show (1 : Fin 2) ≠ 0 by decide] using
        congrArg leftArm (hη.2.1 1 1 2 1 (fun _ => 1) g)
    rw [← hl'] at hr'
    contradiction
