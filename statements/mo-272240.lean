import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Basic

/-!
# Non-closedness of the minimal Martin boundary

Source: https://mathoverflow.net/questions/272240
Credit: @yhay81

The question asks when the minimal Martin boundary `∂_M^min Γ` is closed in the
Martin boundary `∂_M Γ`, and whether there are examples where it is not closed.
Answer 1 proves a general criterion for non-closedness (applied to amenable
groups with non-constant bounded harmonic functions, such as the lamplighter
group): if the Martin representation map `rep : Measure X → (Γ → ℝ)` is
normalized at `1` on probability measures, `Γ`-equivariant under pushforward,
and injective on probability measures supported on `M`, and if there is a
non-`Γ`-invariant probability measure `ν` supported on `M` representing the
constant function `1` together with a `Γ`-invariant probability measure `ν'`
supported on `closure M`, then `M` is not closed in `X`.
-/

open MeasureTheory

namespace OMA.S_mo_272240

theorem main :
    ∀ (Γ X : Type) [Group Γ] [TopologicalSpace X] [MeasurableSpace X] [MulAction Γ X]
      (M : Set X) (rep : Measure X → Γ → ℝ)
      (ν ν' : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'],
      (∀ (μ : Measure X), IsProbabilityMeasure μ → rep μ 1 = 1) →
      (∀ (g : Γ) (μ : Measure X) (γ : Γ), rep (μ.map (fun x => g • x)) γ = rep μ (g⁻¹ * γ)) →
      (∀ (μ₁ μ₂ : Measure X), IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
        μ₁ Mᶜ = 0 → μ₂ Mᶜ = 0 → rep μ₁ = rep μ₂ → μ₁ = μ₂) →
      ν Mᶜ = 0 →
      rep ν = (fun _ => 1) →
      (∃ g : Γ, ν.map (fun x => g • x) ≠ ν) →
      ν' (closure M)ᶜ = 0 →
      (∀ g : Γ, ν'.map (fun x => g • x) = ν') →
      ¬ IsClosed M := by
  sorry

end OMA.S_mo_272240
