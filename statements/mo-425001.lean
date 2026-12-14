import Mathlib

/-!
# Approximating an infinite family of holomorphic functions by polynomials in relative error

Source: https://mathoverflow.net/questions/425001
Credit: @marcusbuffett

The proposed generalization replaces the linear dependence on the parameter
by joint holomorphy. Even for one complex parameter and a uniform upper bound
on the degrees, the two-sided relative estimate on the compact set can fail.
-/

namespace OMA.S_mo_425001

theorem main :
    ¬ ∀ (V U : Set ℂ) (e : ℕ), IsOpen V → Bornology.IsBounded V → IsConnected V →
      IsCompact U → U ⊆ V → 0 < e →
      ∀ f : ℂ × (Fin e → ℂ) → ℂ, AnalyticOnNhd ℂ f (V ×ˢ Set.univ) →
        ∃ (m : ℕ) (c₁ c₂ : ℝ) (Q : (Fin e → ℂ) → Polynomial ℂ),
          0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ p, (Q p).natDegree ≤ m) ∧
            ∀ z ∈ U, ∀ p,
              c₁ * ‖(Q p).eval z‖ ≤ ‖f (z, p)‖ ∧ ‖f (z, p)‖ ≤ c₂ * ‖(Q p).eval z‖ := by
  sorry

end OMA.S_mo_425001
