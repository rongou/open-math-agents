import OMAStatements.S_mo_116544

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ h0 h1 hfun hhom
  have hpow : ∀ x : ℕ, φ x (2 ^ x) := by
    intro x
    induction x with
    | zero => exact h0
    | succ n ih => exact hhom n 1 (2 ^ n) 2 ih h1
  have hiff : ∀ x y : ℕ, φ x y ↔ y = 2 ^ x := by
    intro x y
    constructor
    · intro hxy
      exact hfun x y (2 ^ x) hxy (hpow x)
    · rintro rfl
      exact hpow x
  refine ⟨hiff, fun x₁ x₂ y₁ y₂ hle h₁ h₂ => ?_⟩
  rw [(hiff x₁ y₁).mp h₁, (hiff x₂ y₂).mp h₂]
  exact Nat.pow_le_pow_right (by decide) hle
