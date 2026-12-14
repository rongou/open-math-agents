import Mathlib

namespace OMA.S_mo_214397

/-- Concentration of spectral norm about the spectral norm of the entrywise mean:
finite entry variances give a variance-sum tail bound, without independence or
symmetry. In particular this applies to the independent symmetric nonnegative
matrices of https://mathoverflow.net/questions/214397. The double sum counts
each off-diagonal variance twice in the symmetric case. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n : ℕ) (X : Ω → Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, MeasureTheory.MemLp (fun ω => X ω i j) 2 μ) →
    ∀ t : ℝ, 0 < t →
    μ.real {ω | t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (fun i j => ∫ ω, X ω i j ∂μ)‖|} ≤
    (∑ i, ∑ j, ProbabilityTheory.variance (fun ω => X ω i j) μ) / t ^ 2 := by sorry

end OMA.S_mo_214397
