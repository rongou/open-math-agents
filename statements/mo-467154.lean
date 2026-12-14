import Mathlib

open scoped ContDiff Manifold NNReal

namespace OMA.S_mo_467154

section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev MetricField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ

def ContDiffHolderOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ k f s ∧
    ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∧
      ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) U

noncomputable def chartVelocity (e : PartialEquiv M E) (x w : E) :
    TangentSpace 𝓘(ℝ, E) (e.symm x) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : E => e.symm y) x w

noncomputable def metricInChart (g : MetricField E M) (q : M) (x u w : E) : ℝ :=
  let e := extChartAt 𝓘(ℝ, E) q
  g (e.symm x) (chartVelocity e x u) (chartVelocity e x w)

def IsHolderRiemannianMetric (α : ℝ≥0) (g : MetricField E M) : Prop :=
  (∀ p v w, g p v w = g p w v) ∧
  (∀ p v, v ≠ 0 → 0 < g p v v) ∧
  ∀ (q : M) (u w : E),
    ContDiffHolderOn 2 α (fun x => metricInChart g q x u w)
      (extChartAt 𝓘(ℝ, E) q).target

/-- The geodesic equation in a chart, with the Christoffel term paired against each test vector. -/
def GeodesicEquation (g : MetricField E M) (q : M) (x v a : E) : Prop :=
  ∀ w : E,
    2 * metricInChart g q x a w
      + 2 * (fderiv ℝ (fun y => metricInChart g q y v w) x) v
      - (fderiv ℝ (fun y => metricInChart g q y v v) x) w = 0

def IsTimeOneGeodesic (g : MetricField E M) (p : M) (v : TangentSpace 𝓘(ℝ, E) p)
    (γ : ℝ → M) : Prop :=
  ∃ l r : ℝ, l < 0 ∧ 1 < r ∧
    γ 0 = p ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 1 = v ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ (Set.Ioo l r) ∧
    ∀ t ∈ Set.Ioo l r, ∀ q : M, γ t ∈ (extChartAt 𝓘(ℝ, E) q).source →
      let x : ℝ → E := fun s => extChartAt 𝓘(ℝ, E) q (γ s)
      GeodesicEquation g q (x t) (deriv x t) (deriv (deriv x) t)

def ContMDiffOneHolderOn (α : ℝ≥0) (f : M → M) (s : Set M) : Prop :=
  IsOpen s ∧ ∀ p ∈ s,
    let sourceChart := extChartAt 𝓘(ℝ, E) p
    let targetChart := extChartAt 𝓘(ℝ, E) (f p)
    ∃ V : Set E, IsOpen V ∧ sourceChart p ∈ V ∧ V ⊆ sourceChart.target ∧
      Set.MapsTo (fun x => sourceChart.symm x) V s ∧
      Set.MapsTo (fun x => f (sourceChart.symm x)) V targetChart.source ∧
      ContDiffHolderOn 1 α (fun x => targetChart (f (sourceChart.symm x))) V

/--
Sean, https://mathoverflow.net/questions/467154

For a C^(2,α) Riemannian metric with 0 < α < 1, the time-one exponential map
is C^(1,α) in the base point wherever it is defined.

The phrase Riemannian metric uses the usual Hausdorff second-countable smooth
finite-dimensional manifold without boundary, and C^(k,α) means locally
α-Hölder kth derivatives in smooth charts. Testing the metric on all pairs
of constant coordinate vectors recovers its coefficients in any finite basis.
The phrase as the point p varies is expressed by keeping the velocity
coordinates fixed in any smooth chart while varying the base point. The
inverse chart derivative converts these coordinates to a tangent vector.

The sentence defining exp by the geodesic equation gives its value at time one
from the initial position and velocity. The equation is lowered with the metric
and tested against every coordinate vector, using symmetry in the two velocity
slots. Its domain consists of initial data with a solution on an open interval
containing [0,1]. The total function in the statement represents the exponential
on that domain.

Numeric controls used the real line with metrics dx² and exp(2x) dx². At
base point 0.4 and velocities −0.75, 0 and 1.2, central differences of
the explicit curves gave lowered equation residuals below 7 × 10⁻⁷ at
times 0, 0.25, 0.75 and 1. The time-one values in the respective flat
coordinates x and exp(x) agreed with the straight-line values within
5 × 10⁻¹⁶. The base-point derivatives agreed with 1 within 2 × 10⁻¹³.
For exp(2x) dx², the velocities −1.5, −1 and −0.75 reach the missing
flat-coordinate endpoint at times 2/3, 1 and 4/3, respectively, so only
the last belongs to the time-one domain.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (g : MetricField E M), IsHolderRiemannianMetric α g →
    ∃ exp : TangentBundle 𝓘(ℝ, E) M → M,
      (∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p) (γ : ℝ → M),
        IsTimeOneGeodesic g p v γ → exp ⟨p, v⟩ = γ 1) ∧
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ w : E,
        let v : (p : M) → TangentSpace 𝓘(ℝ, E) p :=
          fun p => chartVelocity e.toPartialEquiv (e p) w
        ContMDiffOneHolderOn (E := E) α (fun p => exp ⟨p, v p⟩)
          {p ∈ e.source | ∃ γ, IsTimeOneGeodesic g p (v p) γ} := by
  sorry

end

end OMA.S_mo_467154
