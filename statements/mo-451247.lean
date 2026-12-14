import Mathlib

namespace OMA.S_mo_451247

/-- For any linear diffeomorphism `A ∈ GL_n(ℝ)` (`n ≥ 1`), the induced cotangent lift
`f^*(x, p) = (A⁻¹ x, Aᵀ p)` on `T^* ℝ^n = ℝ^n × ℝ^n` is never ergodic with respect to
Lebesgue measure: there exists a measurable `f^*`-invariant set `S` with both `S` and `Sᶜ`
having positive Lebesgue measure. -/
theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (A : Matrix.GeneralLinearGroup (Fin n) ℝ),
      let T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
        fun q => ((A⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec q.1,
                  (A : Matrix (Fin n) (Fin n) ℝ).transpose.mulVec q.2)
      ∃ S : Set ((Fin n → ℝ) × (Fin n → ℝ)),
        MeasurableSet S ∧
        T ⁻¹' S = S ∧
        MeasureTheory.volume S ≠ 0 ∧
        MeasureTheory.volume Sᶜ ≠ 0 := by
  sorry

end OMA.S_mo_451247
