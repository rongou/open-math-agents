import OMAStatements.S_mo_501071

theorem OMA.solution : type_of% @OMA.S_mo_501071.main := by
  intro G r ⟨e⟩
  have h1 : Quot.mk r (1 : G →* G) = Quot.mk r (MonoidHom.id G) := by
    apply e.injective
    rfl
  have hlift : ∀ φ₁ φ₂ : G →* G, r φ₁ φ₂ → φ₁ = φ₂ := by
    intro φ₁ φ₂ ⟨g, hg⟩
    ext γ
    have h := hg γ
    have hc : φ₂ γ * g = g * φ₂ γ := @mul_comm (Multiplicative (ZMod 2)) _ (φ₂ γ) g
    exact @mul_left_cancel (Multiplicative (ZMod 2)) _ _ g (φ₁ γ) (φ₂ γ) (h.trans hc)
  have heq : (1 : G →* G) = MonoidHom.id G := by
    let f : Quot r → (G →* G) := Quot.lift id hlift
    exact congrArg f h1
  have hval := congrArg (fun φ : G →* G => φ (Multiplicative.ofAdd (1 : ZMod 2))) heq
  change (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) at hval
  have h01 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd hval
  exact zero_ne_one h01
