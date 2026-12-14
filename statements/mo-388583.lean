import Mathlib

namespace OMA.S_mo_388583

/-- For even `N = 2 * m`, away from the poles of the Gamma function, the transcendental
equation with Gamma functions from MO 388583 reduces to an explicit rational equation in `γ`. -/
theorem main :
    ∀ (a b c γ : ℂ) (m : ℕ),
      (∀ k : ℕ, 1 + Complex.I * c / a - γ ≠ -(k : ℂ)) →
      (∀ k : ℕ, 1 - Complex.I * c / a - γ ≠ -(k : ℂ)) →
      ((Complex.Gamma (1 - Complex.I * c / a - γ) *
          Complex.Gamma (1 + Complex.I * c / a + (2 * m : ℂ) / 2 - γ)) /
        (Complex.Gamma (1 + Complex.I * c / a - γ) *
          Complex.Gamma (1 - Complex.I * c / a + (2 * m : ℂ) / 2 - γ)) -
        ((a * γ + b - Complex.I * c / 2) *
          ((a * γ + b - Complex.I * c / 2 - 1) / (a * γ + b + Complex.I * c / 2 - 1)) ^ (2 * m)) /
        (a * γ + b + Complex.I * c / 2) = 0 ↔
      (∏ k ∈ Finset.range m, (1 + Complex.I * c / a - γ + (k : ℂ))) /
        (∏ k ∈ Finset.range m, (1 - Complex.I * c / a - γ + (k : ℂ))) -
        ((a * γ + b - Complex.I * c / 2) *
          ((a * γ + b - Complex.I * c / 2 - 1) / (a * γ + b + Complex.I * c / 2 - 1)) ^ (2 * m)) /
        (a * γ + b + Complex.I * c / 2) = 0) := by
  sorry

end OMA.S_mo_388583
