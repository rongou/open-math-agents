import Mathlib

namespace OMA.S_mo_320087

/-- Meridional principal curvature of the toroidal rim `T_a` of the squashed sphere `Γ_a`. -/
noncomputable def kappa1 (a : ℝ) : ℝ := a

/-- Latitudinal principal curvature of the toroidal rim `T_a` at meridional angle `φ`. -/
noncomputable def kappa2 (a φ : ℝ) : ℝ := Real.cos φ / (a + a⁻¹ * Real.cos φ)

/-- Gauss curvature `K = κ₁ κ₂` of the toroidal rim `T_a` at meridional angle `φ`. -/
noncomputable def gaussCurv (a φ : ℝ) : ℝ := kappa1 a * kappa2 a φ

/-- Mean curvature `H = (κ₁ + κ₂) / 2` of the toroidal rim `T_a` at meridional angle `φ`. -/
noncomputable def meanCurv (a φ : ℝ) : ℝ := (kappa1 a + kappa2 a φ) / 2

/-- Counterexample family of squashed spheres `Γ_a` (`a ≥ 1`) to a quantitative upper bound
on mean curvature in terms of curvature and injectivity radius: for every `c > 0`, there
exists `a ≥ 1` such that the Gauss curvature on the toroidal rim `T_a` satisfies
`0 ≤ K(a, φ) ≤ 2` for all `φ ∈ [-π/2, π/2]`, while the mean curvature at the outer equator
exceeds `c * max 2 a⁻¹`. -/
theorem main :
    ∀ c : ℝ, 0 < c →
      ∃ a : ℝ, 1 ≤ a ∧
        (∀ φ : ℝ, -(Real.pi / 2) ≤ φ → φ ≤ Real.pi / 2 →
          0 ≤ gaussCurv a φ ∧ gaussCurv a φ ≤ 2) ∧
        c * max 2 a⁻¹ < meanCurv a 0 := by
  sorry

end OMA.S_mo_320087
