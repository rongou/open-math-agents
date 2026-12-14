import Mathlib

/-! # Interpolation of embedded Hilbert spaces and intersection
Source: https://mathoverflow.net/questions/383283 -/

namespace OMA.S_mo_383283

open Set Filter

def strip : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1}
def interiorStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

/-- The underlying set of the Calderón complex interpolation space for a nested couple.
The two boundary traces are continuous and vanish at infinity in their respective endpoint
norms, and the function is bounded and continuous on the strip in the weaker norm. -/
def interpolation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (i : F →L[ℂ] E) (θ : ℝ) : Set E :=
  {x | ∃ (f : ℂ → E) (g : ℝ → F),
      ContinuousOn f strip ∧ DifferentiableOn ℂ f interiorStrip ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip, ‖f z‖ ≤ C) ∧
      Continuous g ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖g t‖ ≤ C) ∧
      (∀ t : ℝ, f (1 + t * Complex.I) = i (g t)) ∧
      Tendsto (fun t : ℝ => f (t * Complex.I)) (cocompact ℝ) (nhds 0) ∧
      Tendsto g (cocompact ℝ) (nhds 0) ∧ f θ = x}

/-- The inclusion between the intersections, with their respective endpoint norms. -/
def intersectionInclusion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (i : F →L[ℂ] E) (X : Submodule ℂ E) :
    X.comap i.toLinearMap →L[ℂ] X :=
  i.restrict (fun _ hx => hx)

/-- Identify the weaker endpoint with its image in the ambient space and take `X` there to
mean its intersection with that endpoint. A bounded projection onto this intersection that
restricts to a bounded operator on the stronger endpoint suffices for the identity. -/
theorem main :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (i : F →L[ℂ] E), Function.Injective i → ∀ (X : Submodule ℂ E)
      (P : E →L[ℂ] E) (Q : F →L[ℂ] F),
      (∀ x, P x ∈ X) → (∀ x ∈ X, P x = x) → (∀ y, P (i y) = i (Q y)) →
      ∀ θ : ℝ, 0 < θ → θ < 1 →
        X.subtypeL '' interpolation (intersectionInclusion i X) θ =
          (X : Set E) ∩ interpolation i θ := by sorry

end OMA.S_mo_383283
