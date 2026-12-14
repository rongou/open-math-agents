import Mathlib

namespace OMA.S_mo_313259

/-- A closed 2-dimensional differential calculus over ℝ (modeling the de Rham complex
of a closed oriented surface S, where Ω²(S) ≅ Ω⁰(S) via the Hodge star). -/
structure ClosedTwoCycle (A Ω1 Ω2 : Type)
    [CommRing A] [Algebra ℝ A]
    [AddCommGroup Ω1] [Module ℝ Ω1] [Module A Ω1]
    [AddCommGroup Ω2] [Module ℝ Ω2] [Module A Ω2] where
  d0 : A →ₗ[ℝ] Ω1
  d1 : Ω1 →ₗ[ℝ] Ω2
  wedge : Ω1 →ₗ[ℝ] Ω1 →ₗ[ℝ] Ω2
  int : Ω2 →ₗ[ℝ] ℝ
  d0_mul : ∀ f g : A, d0 (f * g) = f • d0 g + g • d0 f
  d1_smul : ∀ (f : A) (ω : Ω1), d1 (f • ω) = wedge (d0 f) ω + f • d1 ω
  d1_d0 : ∀ f : A, d1 (d0 f) = 0
  wedge_antisymm : ∀ ω η : Ω1, wedge ω η = -wedge η ω
  wedge_smul_left : ∀ (f : A) (ω η : Ω1), wedge (f • ω) η = f • wedge ω η
  wedge_smul_right : ∀ (f : A) (ω η : Ω1), wedge ω (f • η) = f • wedge ω η
  int_d1 : ∀ ω : Ω1, int (d1 ω) = 0

/-- The trilinear functional τ(f, g, h) = ∫ f (dg ∧ dh), corresponding under the Hodge star
isomorphism * : Ω⁰(S) → Ω²(S) to ∫ (*α)(d*β)(d*γ). -/
def tau {A Ω1 Ω2 : Type}
    [CommRing A] [Algebra ℝ A]
    [AddCommGroup Ω1] [Module ℝ Ω1] [Module A Ω1]
    [AddCommGroup Ω2] [Module ℝ Ω2] [Module A Ω2]
    (C : ClosedTwoCycle A Ω1 Ω2) (f g h : A) : ℝ :=
  C.int (f • C.wedge (C.d0 g) (C.d0 h))

/-- The trilinear map τ is a 2-cyclic cocycle: it is cyclically invariant and satisfies
the Hochschild 2-cocycle condition bτ = 0. -/
theorem main :
    ∀ (A Ω1 Ω2 : Type)
      [CommRing A] [Algebra ℝ A]
      [AddCommGroup Ω1] [Module ℝ Ω1] [Module A Ω1]
      [AddCommGroup Ω2] [Module ℝ Ω2] [Module A Ω2]
      (C : ClosedTwoCycle A Ω1 Ω2),
      (∀ f g h : A, tau C g h f = tau C f g h) ∧
      (∀ a₀ a₁ a₂ a₃ : A,
        tau C (a₀ * a₁) a₂ a₃ - tau C a₀ (a₁ * a₂) a₃ +
        tau C a₀ a₁ (a₂ * a₃) - tau C (a₃ * a₀) a₁ a₂ = 0) := by
  sorry

end OMA.S_mo_313259
