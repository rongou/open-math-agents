import OMAStatements.S_mo_456606

theorem OMA.solution : type_of% @OMA.S_mo_456606.main := by
  intro μ₁ σ₁ ρ hμ₁ hσ₁ hσ₁' hρ hρ' μ₂ x
  have hμ₂ : Differentiable ℝ μ₂ :=
    hμ₁.add (((differentiable_const (1 / 2 : ℝ)).mul hσ₁).mul hσ₁')
  have h1 : Differentiable ℝ (fun y => μ₂ y * ρ y) := hμ₂.mul hρ
  have hσρ : Differentiable ℝ (fun y => σ₁ y * ρ y) := hσ₁.mul hρ
  have hderiv_σρ : ∀ y, deriv (fun z => σ₁ z * ρ z) y = deriv σ₁ y * ρ y + σ₁ y * deriv ρ y := by
    intro y
    exact deriv_mul (hσ₁ y) (hρ y)
  have hderiv_sq : ∀ y, deriv (fun z => σ₁ z ^ 2 * ρ z) y =
      deriv σ₁ y * (σ₁ y * ρ y) + σ₁ y * deriv (fun z => σ₁ z * ρ z) y := by
    intro y
    have hEq : (fun z => σ₁ z ^ 2 * ρ z) = (fun z => σ₁ z * (σ₁ z * ρ z)) := by
      ext z; ring
    rw [hEq]
    exact deriv_mul (hσ₁ y) (hσρ y)
  have h2 : Differentiable ℝ (deriv (fun z => σ₁ z ^ 2 * ρ z)) := by
    have hEq : deriv (fun z => σ₁ z ^ 2 * ρ z) =
        fun y => deriv σ₁ y * (σ₁ y * ρ y) + σ₁ y * (deriv σ₁ y * ρ y + σ₁ y * deriv ρ y) := by
      ext y
      rw [hderiv_sq y, hderiv_σρ y]
    rw [hEq]
    exact (hσ₁'.mul hσρ).add (hσ₁.mul ((hσ₁'.mul hρ).add (hσ₁.mul hρ')))
  have hFunEq :
      (fun y => -(μ₂ y * ρ y) + (1 / 2 : ℝ) * deriv (fun z => σ₁ z ^ 2 * ρ z) y) =
      (fun y => -μ₁ y * ρ y + (1 / 2 : ℝ) * σ₁ y * deriv (fun z => σ₁ z * ρ z) y) := by
    ext y
    rw [hderiv_sq y]
    dsimp only [μ₂]
    ring
  rw [← hFunEq]
  have hFinal : HasDerivAt
      (fun y => -(μ₂ y * ρ y) + (1 / 2 : ℝ) * deriv (fun z => σ₁ z ^ 2 * ρ z) y)
      (-deriv (fun y => μ₂ y * ρ y) x + (1 / 2 : ℝ) * deriv (deriv (fun z => σ₁ z ^ 2 * ρ z)) x) x :=
    ((h1 x).hasDerivAt.neg).add ((h2 x).hasDerivAt.const_mul (1 / 2 : ℝ))
  exact hFinal.deriv.symm
