import Mathlib

namespace OMA.S_mo_452689

theorem main :
    ∀ {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J : H →L[ℝ] E), IsCompactOperator J →
    ∃ (T : H →L[ℝ] H) (L : E →L[ℝ] H),
      IsCompactOperator T ∧
      (∀ φ ψ : H, inner ℝ (T φ) ψ = inner ℝ (J φ) (J ψ)) ∧
      (∀ e : E, ∀ ψ : H, inner ℝ (L e) ψ = - inner ℝ e (J ψ)) ∧
      (∀ (h : E) (φ : H),
        (∀ ψ : H, inner ℝ φ ψ = inner ℝ (J φ - h) (J ψ)) →
        φ = T φ + L h) := by
  sorry

end OMA.S_mo_452689
