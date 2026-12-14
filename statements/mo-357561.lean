import Mathlib

namespace OMA.S_mo_357561

/-- The `m`-th iterated integral (degree-`m` term of the Kontsevich integral / Chen series)
of a 1-form `ω : ℝ → A` from `a` to `b`. -/
noncomputable def iteratedIntegral {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (ω : ℝ → A) (a : ℝ) : ℕ → ℝ → A
  | 0, _ => 1
  | m + 1, b => ∫ t in a..b, iteratedIntegral ω a m t * ω t

/-- Multiplicativity of the Kontsevich / Chen iterated integral under composition of tangles
(splitting the interval `[a, c]` at `b`):
`Z(T₁ • T₂) = Z(T₁) Z(T₂)` in every degree `m`. -/
theorem main :
    ∀ {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
      (ω : ℝ → A) (_ : Continuous ω) (a b c : ℝ) (m : ℕ),
      iteratedIntegral ω a m c =
        ∑ k ∈ Finset.range (m + 1),
          iteratedIntegral ω a k b * iteratedIntegral ω b (m - k) c := by
  sorry

end OMA.S_mo_357561
