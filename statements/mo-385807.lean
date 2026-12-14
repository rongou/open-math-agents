import Mathlib

namespace OMA.S_mo_385807

/-- Given a conjugation `C` (an involutive conjugate-linear map) on a complex vector space `H`,
a complex-linear creation operator `adag : H →ₗ[ℂ] V`, and a conjugate-linear annihilation
operator `a : H →ₛₗ[starRingEnd ℂ] V`:
1. Every `f : H` decomposes uniquely as `f = f₁ + I • f₂` with `C f₁ = f₁` and `C f₂ = f₂`.
2. Extending `φ(g) = (√2)⁻¹ • (adag g + a g)` from the `C`-real subspace `{g | C g = g}` to `H`
   by complex linearity `φ(f₁ + I • f₂) = φ(f₁) + I • φ(f₂)` yields
   `φ(f) = (√2)⁻¹ • (adag f + a (C f))`. -/
theorem main :
    ∀ {H V : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
      (C : H →ₛₗ[starRingEnd ℂ] H),
      (∀ f : H, C (C f) = f) →
      ∀ (adag : H →ₗ[ℂ] V) (a : H →ₛₗ[starRingEnd ℂ] V) (f : H),
        ∃! p : H × H,
          C p.1 = p.1 ∧ C p.2 = p.2 ∧ f = p.1 + Complex.I • p.2 ∧
          ((Real.sqrt 2 : ℂ)⁻¹) • (adag p.1 + a p.1) +
            Complex.I • (((Real.sqrt 2 : ℂ)⁻¹) • (adag p.2 + a p.2)) =
            ((Real.sqrt 2 : ℂ)⁻¹) • (adag f + a (C f)) := by
  sorry

end OMA.S_mo_385807
