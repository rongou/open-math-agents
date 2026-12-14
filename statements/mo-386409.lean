import Mathlib

namespace OMA.S_mo_386409

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]

abbrev Metric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)

def speedSquared (g : Metric E M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let v := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t 1
  g.inner (γ t) v v

def energy (g : Metric E M) (γ : ℝ → M) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, speedSquared g γ t

def length (g : Metric E M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (speedSquared g γ t)

def IsFixedEndpointVariation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (γ : ℝ → M) (V : P × ℝ → M) : Prop :=
  ∃ U : Set P, IsOpen U ∧ (0 : P) ∈ U ∧
    ContMDiffOn 𝓘(ℝ, P × ℝ) 𝓘(ℝ, E) ∞ V (U ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, V (0, t) = γ t) ∧
    (∀ p ∈ U, V (p, 0) = γ 0 ∧ V (p, 1) = γ 1)

def IsGeodesic (g : Metric E M) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc 0 1) ∧
    ∀ V : ℝ × ℝ → M, IsFixedEndpointVariation (E := E) γ V →
      deriv (fun s : ℝ => energy g (fun t => V (s, t))) 0 = 0

def HasNegativeVariation (g : Metric E M) (γ : ℝ → M) (n : ℕ) : Prop :=
  ∃ V : (Fin n → ℝ) × ℝ → M, IsFixedEndpointVariation (E := E) γ V ∧
    ∀ v : Fin n → ℝ, v ≠ 0 →
      iteratedFDeriv ℝ 2 (fun p : Fin n → ℝ => energy g (fun t => V (p, t)))
        0 (fun _ => v) < 0

def morseIndex (g : Metric E M) (γ : ℝ → M) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : HasNegativeVariation g γ n), (n : ℝ≥0∞)

/--
MathOverflow 386409, asked by user142700.
https://mathoverflow.net/questions/386409

For each compact Riemannian manifold with its metric fixed, there is a positive
constant bounding the Morse index of every geodesic segment by that constant
times its length.

The opening sentence uses the usual smooth finite-dimensional Riemannian
manifold without boundary. The phrase depending only on M refers to the fixed
pair (M, g) in that sentence. Geodesic segments are affinely parametrized on
[0, 1] and characterized as stationary points of the energy with endpoints
fixed. This parametrization includes constant segments and leaves length and
index invariant under affine reparametrization. The question identifies the
index with the count of conjugate points with multiplicity. This selects the
fixed-endpoint Morse index, in which an endpoint conjugacy contributes nullity.
At a stationary curve the index is the supremum of dimensions of smooth
finite-parameter fixed-endpoint variations with negative definite energy
Hessian. Stationarity makes this Hessian depend only on the first parameter
derivatives, and the exponential map realizes any finite family of smooth
fields vanishing at both endpoints as such derivatives. Smooth fields are
dense in the space of fixed-endpoint Sobolev variations, so they detect every
finite negative dimension. The extended nonnegative real supremum also
represents an unbounded index. The parenthetical offer of genericity is
optional, so the metric is arbitrary.

For a round unit two-sphere, the normal Dirichlet eigenvalues at positive
length L are (kπ/L)^2 - 1 for k ≥ 1. Their numerical negative counts at
L = π and L = 3π/2 are zero and one, matching the counts of conjugate times
strictly before the endpoint. The constant curve has nonnegative energy
Hessian and index zero by the energy minimum.
-/
theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M],
      ∀ g : Metric E M, ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ → M, IsGeodesic g γ →
        morseIndex g γ ≤ ENNReal.ofReal (C * length g γ) := by
  sorry

end

end OMA.S_mo_386409
