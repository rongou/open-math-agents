import Mathlib

namespace OMA.S_mo_447353

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory ProbabilityTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure IsStandardBrownian
    {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (B : ℝ≥0 → Ω → Plane) : Prop where
  adapted : Adapted ℱ B
  continuousPaths : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)
  startsAtZero : ∀ᵐ ω ∂P, B 0 ω = 0
  increments : ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω ↦ B t ω - B s ω)
      (multivariateGaussian 0 (((t : ℝ) - (s : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P

structure IsDiffusion
    {Ω : Type*} [m : MeasurableSpace Ω] {Λ : Set Plane}
    (ℱ : Λ → Filtration ℝ≥0 m) (P : Λ → Measure Ω)
    (X : ℝ≥0 → Ω → Λ) (f : Λ → Plane) : Prop where
  probability : ∀ x, IsProbabilityMeasure (P x)
  startsAt : ∀ x, ∀ᵐ ω ∂P x, X 0 ω = x
  adapted : ∀ x, Adapted (ℱ x) X
  continuousPaths : ∀ ω, Continuous (fun t ↦ X t ω)
  solvesSDE : ∀ x, ∃ B : ℝ≥0 → Ω → Plane, IsStandardBrownian (ℱ x) (P x) B ∧
    ∀ᵐ ω ∂P x, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ ↦ f (X s.toNNReal ω)) volume 0 (t : ℝ) ∧
      (X t ω : Plane) = (x : Plane) + (∫ s in (0 : ℝ)..(t : ℝ), f (X s.toNNReal ω)) + B t ω
  strongMarkov : ∃ K : ℝ≥0 → Kernel Λ Λ,
    (∀ x t, HasLaw (X t) (K t x) (P x)) ∧
    ∀ x (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (ℱ x) τ),
      (∀ᵐ ω ∂P x, τ ω < ⊤) →
      ∀ (t : ℝ≥0) (g : Λ → ℝ), Measurable g → (∃ M : ℝ, ∀ y, ‖g y‖ ≤ M) →
        (P x)[(fun ω ↦ g (X ((τ ω).untopD 0 + t) ω)) | hτ.measurableSpace]
          =ᵐ[P x] fun ω ↦ ∫ y, g y ∂K t (stoppedValue X τ ω)

noncomputable def circleHit
    {Ω : Type*} {Λ : Set Plane} (X : ℝ≥0 → Ω → Λ) (x : Λ) (r : ℝ) :
    Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω ↦ (X t ω : Plane)) (Metric.sphere (x : Plane) r) 0

def IsLocalMartingale
    {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ σ P ∧
    ∀ n, Martingale (stoppedProcess Y (σ n)) ℱ P

/--
Serguei Popov, https://mathoverflow.net/questions/447353

If a continuous real function on an open subset of the plane equals its expected value at
the first hit of each sufficiently small circle centred at the starting point of
the diffusion, is the function evaluated along the diffusion a local martingale?

* The opening sentence specifies a diffusion living on Λ. We use the usual
  time-homogeneous strong Markov family, with continuous paths in Λ for all
  nonnegative times. We take the continuous-path version of X so that first
  hits can be defined pathwise. The displayed SDE is interpreted in integral
  form on each bounded time interval. Standard planar Brownian motion has
  independent increments relative to the solution filtration and covariance
  equal to the length of the increment interval times the Euclidean identity.
* The first paragraph conditions on X₀ = x for all x in Λ. We use the law P x
  of the family started at x, including at points of zero probability under
  other initial laws. The conclusion is under each of these laws in its
  diffusion filtration.
* The same paragraph says all small enough positive radii and defines the
  stopping time by the circumference centred at x. The threshold may depend
  on x and can be shrunk so the closed balls lie in Λ by openness. The stopped
  expectation presupposes an almost surely finite hit.
* The last sentence asks for a local martingale. We use an almost surely
  increasing sequence of stopping times tending to infinity with each
  stopped process a martingale.

Controls. For zero drift, averaged u² − v² and u² + v² over 4096 equally spaced
angles about (1, 2), at radii 0.125 and 0.5. Subtracting the centre value gave
zero for the harmonic function and r² for the other, to within 10⁻¹²,
as predicted by the uniform Brownian exit distribution.
-/
theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {Λ : Set Plane} (hΛ : IsOpen Λ)
    (ℱ : Λ → Filtration ℝ≥0 m) (P : Λ → Measure Ω)
    (X : ℝ≥0 → Ω → Λ) (f : Λ → Plane) (h : Λ → ℝ)
    (hX : IsDiffusion ℱ P X f) (hh : Continuous h)
    (hmean : ∀ x : Λ, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (x : Plane) δ ⊆ Λ ∧
      ∀ r : ℝ, 0 < r → r < δ →
        (∀ᵐ ω ∂P x, circleHit X x r ω < ⊤) ∧
        Integrable (fun ω ↦ h (stoppedValue X (circleHit X x r) ω)) (P x) ∧
        (∫ ω, h (stoppedValue X (circleHit X x r) ω) ∂P x) = h x),
    ∀ x : Λ, IsLocalMartingale (ℱ x) (P x) (fun t ω ↦ h (X t ω)) := by
  sorry

end OMA.S_mo_447353
