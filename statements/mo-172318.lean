import Mathlib

namespace OMA.S_mo_172318

/-- Counterexample to uniform `L^∞` boundedness of the normalized convolution
`ψ_n = (A_n * f_n) / (1 + ∫ f_n)` under uniform `L^∞_loc`, uniform subquadratic
local `L^1` growth, and finite second moment hypotheses (MathOverflow 172318). -/
theorem main :
    ∃ (A : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n x, 0 ≤ A n x) ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ n x, |x| ≤ R → A n x ≤ M) ∧
      (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ K : ℝ, ∀ ξ : ℝ, K ≤ |ξ| → ∀ n : ℕ,
          (∫ y in Set.Icc (-R) R, A n (ξ - y)) / (1 + ξ ^ 2) ≤ ε) ∧
      MeasureTheory.Integrable f MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun x => (1 + x ^ 2) * f x) MeasureTheory.volume ∧
      (∀ C : ℝ, ∃ n : ℕ,
        C < (∫ y, A n (-y) * f y) / (1 + ∫ y, f y)) := by
  sorry

end OMA.S_mo_172318
