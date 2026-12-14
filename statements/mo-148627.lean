import Mathlib

/-!
# Transport from a uniform polytope to its vertices

For a polytope of positive volume in Euclidean space, the source is its
normalized Lebesgue measure and each of the K distinct vertices receives
mass 1/K. For p = 1 or 2 the p-th power of the Wasserstein distance is
defined by the infimum over all couplings having these two marginals.

A partition with representatives within h gives a finite transportation
linear program. Its row masses are the normalized volumes of the cells,
its column masses are 1/K, and its costs are the p-th powers of the
distances from the representatives to the vertices. For every h > 0
such a partition exists. The error in the p-th power is at most h
for p = 1 and twice the diameter times h for p = 2.

In positive dimension all these distances are positive and finite. Any
given positive distance occurs by dilating a fixed admissible polytope.
Thus fixing its dimension and vertex count leaves no minimizer or maximizer.
In dimension zero the distance is zero.

Source: passerby51, https://mathoverflow.net/questions/148627/
Mark Meckes noted the scaling obstruction in a comment on that question.
The earlier project desk note by @davidNbreslauer described the scaling
argument and a dual characterization. This formalization uses a finite
primal approximation with explicit error bounds.
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_148627

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def cell {X J : Type*} (q : X → J) (j : J) : Set X := q ⁻¹' {j}

def matrixFeasible {J I : Type*} [Fintype J] [Fintype I]
    (a : J → ℝ≥0∞) (b : I → ℝ≥0∞) (M : J → I → ℝ≥0∞) : Prop :=
  (∀ j, ∑ i, M j i = a j) ∧ ∀ i, ∑ j, M j i = b i
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def finiteCost {J I : Type*} [Fintype I] [Fintype J]
    (a : J → ℝ≥0∞) (b : I → ℝ≥0∞) (d : J → I → ℝ≥0∞) :=
  ⨅ M : {M // matrixFeasible a b M}, ∑ i, ∑ j, d j i * M.val j i
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

def metricCost {X I : Type*} [PseudoMetricSpace X] (v : I → X) (p : ℕ) (x : X) (i : I) :=
  ENNReal.ofReal ((dist x (v i))^p)
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

def atomicLaw (b : I → ℝ≥0∞) (v : I → Y) : Measure Y := ∑ i, b i • Measure.dirac (v i)

def couplingCost (μ : Measure X) (β : Measure Y) (c : X × Y → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (X × Y) // π.map Prod.fst = μ ∧ π.map Prod.snd = β}, ∫⁻ z, c z ∂π.val

variable [MeasurableSingletonClass Y]
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

def equalMass (I : Type*) [Fintype I] (_ : I) : ℝ≥0∞ := (Fintype.card I : ℝ≥0∞)⁻¹
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators Pointwise

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

def normalizedOn (m : Measure X) (s : Set X) : Measure X := (m s)⁻¹ • m.restrict s
end

section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Fintype I]

def wpCost (μ β : Measure X) (p : ℕ) : ℝ≥0∞ :=
  couplingCost μ β (fun z => ENNReal.ofReal ((dist z.1 z.2)^p))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
end

section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Fintype I] [Nonempty I]

def polyPower (m : Measure E) (P : Set E) (v : I → E) (p : ℕ) : ℝ≥0∞ :=
  wpCost (atomicLaw (equalMass I) v) (normalizedOn m P) p

def polyDistance (m : Measure E) (P : Set E) (v : I → E) (p : ℕ) : ℝ :=
  (polyPower m P v p).toReal ^ ((p : ℝ)⁻¹)
end

open Set MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

theorem main :
    (∀ (d K : ℕ) (_ : 0 < d) (_ : 0 < K)
      (P : Set (EuclideanSpace ℝ (Fin d))) (v : Fin K → EuclideanSpace ℝ (Fin d)),
      Function.Injective v → P = convexHull ℝ (range v) → range v = extremePoints ℝ P →
      0 < volume P → ∀ p : ℕ, (p=1 ∨ p=2) →
    0 < polyPower volume P v p ∧ polyPower volume P v p < ∞ ∧
    0 < polyDistance volume P v p ∧ (polyDistance volume P v p)^p = (polyPower volume P v p).toReal ∧
    (∀ h : ℝ, 0<h → ∃ (n : ℕ) (c : Fin n → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d) → Fin n), Measurable q ∧
      (∀ j, c j ∈ P) ∧ (∀ x ∈ P, dist x (c (q x)) < h) ∧
      let T := polyPower volume P v p
      let G := finiteCost (fun j => normalizedOn volume P (cell q j)) (equalMass (Fin K))
        (fun j => metricCost v p (c j))
      let ε := ENNReal.ofReal (if p=1 then h else 2*diam P*h)
      T ≤ G+ε ∧ G ≤ T+ε) ∧
    (∀ t : ℝ, 0<t → Function.Injective (fun i => t • v i) ∧
      t • P = convexHull ℝ (range (fun i => t • v i)) ∧
      range (fun i => t • v i) = extremePoints ℝ (t • P) ∧ 0 < volume (t • P) ∧
      polyDistance volume (t • P) (fun i => t • v i) p = t * polyDistance volume P v p) ∧
    (∀ r : ℝ, 0<r → ∃ t : ℝ, 0<t ∧ polyDistance volume (t • P) (fun i => t • v i) p = r)) ∧
    (∀ (K : ℕ) (_ : 0 < K) (P : Set (EuclideanSpace ℝ (Fin 0)))
      (v : Fin K → EuclideanSpace ℝ (Fin 0)), Function.Injective v →
      0 < volume P → ∀ p : ℕ, (p=1 ∨ p=2) →
      polyPower volume P v p = 0 ∧ polyDistance volume P v p = 0) := by
  sorry

end OMA.S_mo_148627
