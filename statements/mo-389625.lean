import Mathlib

/-!
# Homogeneous Sobolev norm of order -1 for signed measures

Question URL: https://mathoverflow.net/questions/389625
Answer URL: https://mathoverflow.net/a/389644

Asker: MathOverflow user (question 389625).
Answerer: MathOverflow user (answer 389644).

The question asks about the dual homogeneous Sobolev norm
`‖ν‖_{Ḣ⁻¹(Ω)} = sup { |∫_Ω h dν| : h ∈ C¹(Ω), ∫_Ω ‖∇h(x)‖² dx ≤ 1 }`
for a signed measure `ν` on `Ω ⊆ ℝ^d`, and why it is finite only for measures
having zero total mass.

We represent a finite signed measure on `ℝ^d` by its Jordan decomposition
`ν = ν₊ - ν₋` (a pair of finite measures) and prove the answer's theorem:
if `‖ν‖_{Ḣ⁻¹(Ω)} < ∞`, then `ν` has zero total mass on `Ω`, i.e.
`(ν₊ Ω).toReal = (ν₋ Ω).toReal`.
-/

namespace OMA.S_mo_389625

open MeasureTheory

/-- Dual homogeneous Sobolev `Ḣ⁻¹(Ω)` norm of a finite signed measure `ν₊ - ν₋`
over `C¹` test functions `h : ℝ^d → ℝ` with `∫_Ω ‖∇h‖² ≤ 1`. -/
noncomputable def hMinusOneNorm {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) : ENNReal :=
  ⨆ (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (_ : ContDiff ℝ 1 h ∧ ∫ x in Ω, ‖fderiv ℝ h x‖ ^ 2 ≤ 1),
    ENNReal.ofReal |(∫ x in Ω, h x ∂μ₁) - (∫ x in Ω, h x ∂μ₂)|

theorem main :
    ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d)))
      [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      hMinusOneNorm Ω μ₁ μ₂ ≠ ⊤ → (μ₁ Ω).toReal = (μ₂ Ω).toReal := by
  sorry

end OMA.S_mo_389625
