import OMAStatements.S_mo_419778
open OMA.S_mo_419778
theorem OMA.solution : type_of% @OMA.S_mo_419778.main := by
  intro D E C ⟨v, hv⟩ ⟨z, hz⟩ hs st
  obtain ⟨s, h⟩ := hs v
  have e : closure E C v = closure E C s := by
    ext a; exact ⟨fun _ => .inr fun T _ t u => t a v (hv a) (u v ((h v).2 rfl)), fun _ => .inr fun T _ _ u => u a (hv a)⟩
  have := st v s (by unfold GraphIso; rw [e]; exact ⟨.refl _, fun _ _ => .rfl⟩)
  subst this; exact hz z ((h z).1 (hv z) ▸ hv z)
