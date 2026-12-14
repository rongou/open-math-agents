import Mathlib

/-! # Inadmissibility of Simpson's rule
https://mathoverflow.net/questions/130289

The proposed uniform decision-theoretic domination, for the ordinary three-point
Simpson rule on continuous paths. Nonnegative losses allow infinite risks.
-/
namespace OMA.S_mo_130289
open MeasureTheory
abbrev PathSpace := C(Set.Icc (0 : ℝ) 1, ℝ)
abbrev DataSpace := ℝ × ℝ × ℝ
noncomputable instance pathMeasurableSpace : MeasurableSpace PathSpace := borel PathSpace
noncomputable def obs (f : PathSpace) : DataSpace :=
  (f ⟨0, by constructor <;> norm_num⟩, f ⟨1/2, by constructor <;> norm_num⟩,
   f ⟨1, by constructor <;> norm_num⟩)
noncomputable def area (f : PathSpace) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 (by norm_num) t)
noncomputable def simpson (d : DataSpace) : ℝ := (d.1 + 4*d.2.1 + d.2.2)/6
noncomputable def risk (μ : Measure PathSpace) (L : ℝ → ℝ) (g : DataSpace → ℝ) :=
  ∫⁻ f, ENNReal.ofReal (L (area f - g (obs f))) ∂μ

theorem main : ∀ L : ℝ → ℝ, ConvexOn ℝ Set.univ L → (∀ x, 0 ≤ L x) →
    ∃ g : DataSpace → ℝ, Measurable g ∧
      (∀ μ : Measure PathSpace, IsProbabilityMeasure μ → risk μ L g ≤ risk μ L simpson) ∧
      ∃ μ : Measure PathSpace, IsProbabilityMeasure μ ∧ risk μ L g < risk μ L simpson := by sorry
end OMA.S_mo_130289
