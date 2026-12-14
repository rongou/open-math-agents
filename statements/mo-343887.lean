import Mathlib

/-!
# Disintegration of a push forward measure

Source: https://mathoverflow.net/questions/343887
Credit: @jaredwilder

READING CHOICES:
- The original question considers γ = f_*μ and asks how the conditional
  measures after disintegrating γ along h relate to a disintegration of μ.
- We represent the disintegration at y by Mathlib's conditional distribution
  kernel condDistrib id h, unique almost everywhere for the base pushforward.
- Its exact general answer is to disintegrate μ along h ∘ f, then push each
  conditional measure forward by f.
- The equality holds almost everywhere for the measure (h∘f)_*μ; disintegrations
  are not uniquely specified on null sets.
- We state the general Standard Borel theorem. This covers the question's
  finite-dimensional real Borel spaces and graph maps f=(id,T).
- f and h are measurable, μ is a probability measure. No bijectivity or
  invertibility is assumed for f.
-/
namespace OMA.S_mo_343887

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (α β γ : Type)
      [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
      [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
      [MeasurableSpace γ]
      (μ : Measure α) [IsProbabilityMeasure μ]
      (f : α → β) (h : β → γ),
      Measurable f → Measurable h →
      letI : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
      condDistrib id h (μ.map f) =ᵐ[μ.map (h ∘ f)]
        (condDistrib id (h ∘ f) μ).map f := by
  sorry

end OMA.S_mo_343887
