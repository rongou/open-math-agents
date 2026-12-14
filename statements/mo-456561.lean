import Mathlib

/-!
# Is it always possible to find a conjugate optical function?

Source: https://mathoverflow.net/questions/456561
Asked by Chris. Lean statement credit @evnsnclr.

Does every optical function on an open domain of a globally hyperbolic spacetime
admit an optical function on that same domain whose gradient has strictly
negative metric pairing with the given gradient?

The question's sentence about a subset of a globally hyperbolic spacetime
allows any open domain, including the whole spacetime. The smooth manifold
and smooth functions are the usual conventions for the spacetime and
foliation in the opening paragraph. The spacetime is connected, Hausdorff,
second countable, time oriented, and without boundary, with at least one
spatial dimension. Global hyperbolicity is expressed by a smooth Cauchy
temporal function on the ambient spacetime. Future causal curves are
locally Lipschitz with future causal nonzero velocity almost everywhere.
An inextendible curve has neither a past nor a future endpoint in the
spacetime, with its open parameter interval reparametrized by the real line.

Optical gradients are nowhere zero, as intended by the opening description
of foliations and by the later pairing of the given gradient with a null
field to obtain a negative constant. The negative sign in the displayed
inequality uses the convention of one negative metric direction.

Not stated here: gradient realizability for a preselected vector field
with pairing equal to minus two. The displayed strict inequality defines
the conjugate function in the central existence question.

Controls. In flat dimensions 2, 3, and 4, the computed self-pairings of
the gradients of t minus x and t plus x are both zero and their cross
pairing is minus two. For the metric with line element
−2 ds dr + (1 − cos x) ds² + dx² + dy² on the product of two real lines
and a flat two-torus, u = s has gradient −∂ᵣ. As a check on the global
obstruction, on the parameter interval [−6, 6] a null characteristic
crossing x = π at s = 0 with x velocity √2 and constant y has transverse
action about 5.654519. Routing between the same transverse endpoints via
x = 0, with one unit of parameter time on each connecting arc and the
rest at x = 0, has action about 0.003854. Here the action density is
half the sum of squared transverse speed and 1 − cos x.
-/

namespace OMA.S_mo_456561

open scoped Manifold ContDiff Topology
open Filter MeasureTheory

universe u v

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold (𝓘(ℝ, E)) ∞ M]

/-- A smooth metric of index one with a choice of time orientation. -/
structure SpacetimeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M] where
  form (p : M) : TangentSpace (𝓘(ℝ, E)) p →L[ℝ] TangentSpace (𝓘(ℝ, E)) p →L[ℝ] ℝ
  symmetric (p : M) (X Y : TangentSpace (𝓘(ℝ, E)) p) : form p X Y = form p Y X
  smooth : ContMDiff (𝓘(ℝ, E)).tangent (𝓘(ℝ, ℝ)) ∞
    (fun X : TangentBundle (𝓘(ℝ, E)) M => form X.1 X.2 X.2)
  timeField (p : M) : TangentSpace (𝓘(ℝ, E)) p
  timeFieldContinuous : Continuous (fun p : M => (⟨p, timeField p⟩ :
    TangentBundle (𝓘(ℝ, E)) M))
  timelike (p : M) : form p (timeField p) (timeField p) < 0
  positiveOrthogonal (p : M) (X : TangentSpace (𝓘(ℝ, E)) p) :
    X ≠ 0 → form p X (timeField p) = 0 → 0 < form p X X

def FutureCausal (g : SpacetimeMetric E M) (p : M)
    (X : TangentSpace (𝓘(ℝ, E)) p) : Prop :=
  g.form p X X ≤ 0 ∧ g.form p X (g.timeField p) < 0

def FutureCausalCurve (g : SpacetimeMetric E M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧
    (∀ t : ℝ, ∃ (K : NNReal) (s : Set ℝ), s ∈ 𝓝 t ∧
      LipschitzOnWith K (fun r => extChartAt (𝓘(ℝ, E)) (γ t) (γ r)) s) ∧
    ∀ᵐ t ∂(volume : Measure ℝ),
      MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t ∧
      FutureCausal g (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) γ t 1)

def GloballyHyperbolic (g : SpacetimeMetric E M) : Prop :=
  ∃ τ : M → ℝ, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ τ ∧
    (∀ (p : M) (X : TangentSpace (𝓘(ℝ, E)) p),
      FutureCausal g p X → 0 < (show ℝ from mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) τ p X)) ∧
    ∀ γ : ℝ → M, FutureCausalCurve g γ →
      (¬ ∃ p : M, Tendsto γ atBot (𝓝 p)) →
      (¬ ∃ p : M, Tendsto γ atTop (𝓝 p)) →
      Function.Surjective (τ ∘ γ)

/-- A field of nonzero null gradients on the domain of a smooth function. -/
def OpticalGradient (g : SpacetimeMetric E M) (U : Set M) (f : M → ℝ)
    (G : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p) : Prop :=
  ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f U ∧
    ∀ p ∈ U, G p ≠ 0 ∧ g.form p (G p) (G p) = 0 ∧
      ∀ X : TangentSpace (𝓘(ℝ, E)) p,
        g.form p (G p) X = mfderivWithin (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) f U p X

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M],
      1 < Module.finrank ℝ E →
      ∀ g : SpacetimeMetric E M, GloballyHyperbolic g →
      ∀ U : Set M, IsOpen U →
      ∀ (u : M → ℝ) (Gu : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p),
        OpticalGradient g U u Gu →
        ∃ (v : M → ℝ) (Gv : ∀ p : M, TangentSpace (𝓘(ℝ, E)) p),
          OpticalGradient g U v Gv ∧ ∀ p ∈ U, g.form p (Gv p) (Gu p) < 0 := by
  sorry

end

end OMA.S_mo_456561
