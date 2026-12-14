import Mathlib

/-!
# Brezis–Kato for biharmonic equation

Source: https://mathoverflow.net/questions/125135 (2013).
Credit: @markbentzjr

The post considers a bounded domain `Ω ⊂ ℝⁿ`, a coefficient `a ∈ L^{n/4}(Ω)`, and a weak
`H²` solution of the critical fourth-order equation `Δ²u = a u`.  It asks whether the
Brezis–Kato bootstrap gives `u ∈ L^q` for every finite `q`, noting that the conclusion may be
local.  Since no boundary condition is specified in the post, the statement below formalizes the
local interior integrability assertion: every point of `Ω` has a neighborhood on which `u`
belongs to every finite `L^q` class.

## Formalization notes

* `E` is a finite-dimensional real inner product space of dimension `n`, equipped with its
  canonical volume measure.  Requiring `4 ≤ n` ensures that the critical exponent `n/4` is at
  least `1`.
* Mathlib does not currently provide the classical domain Sobolev type `H²(Ω)`.  The predicate
  `HasWeakH2DerivativesIn` therefore records the definition directly in an orthonormal coordinate
  basis: `G i` is the first weak derivative in direction `eᵢ`, and `D i j` is the second weak
  derivative in directions `(eᵢ,eⱼ)`.  All of these functions are in `L²(Ω)`, and the integration
  by parts identities are tested against smooth functions compactly supported in `Ω`.
* With those signs, the first derivative identity has a minus sign and the second derivative
  identity does not.  The weak equation tested against `φ` is
  `∫ trace(D) Δφ = ∫ a u φ`.
* `LocallyMemLpIn Ω q u` means that every point of `Ω` has an open neighborhood `U ⊆ Ω` for which
  `u` is in `L^q(U)`.  This is the local formulation explicitly allowed by the bracketed sentence
  in the post.
-/

namespace OMA.S_mo_125135

open MeasureTheory
open scoped ContDiff

section WeakFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The restriction of the canonical volume measure to `Ω`. -/
noncomputable def restrictedVolume (Ω : Set E) : MeasureTheory.Measure E :=
  (volume : MeasureTheory.Measure E).restrict Ω

/-- Smooth test functions compactly supported inside `Ω`. -/
def SmoothCompactlySupportedIn (Ω : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Coordinate weak `H²` data on `Ω`: `G i` represents `∂ᵢu` and `D i j` represents `∂ᵢ∂ⱼu`
in the fixed standard orthonormal coordinate system. -/
def HasWeakH2DerivativesIn (Ω : Set E) (u : E → ℝ)
    (G : Fin (Module.finrank ℝ E) → E → ℝ)
    (D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ) : Prop :=
  MemLp u 2 (restrictedVolume Ω) ∧
    (∀ i : Fin (Module.finrank ℝ E), MemLp (G i) 2 (restrictedVolume Ω)) ∧
      (∀ i j : Fin (Module.finrank ℝ E), MemLp (D i j) 2 (restrictedVolume Ω)) ∧
        (∀ φ : E → ℝ, SmoothCompactlySupportedIn Ω φ →
          ∀ i : Fin (Module.finrank ℝ E),
            (∫ x, u x * ((fderiv ℝ φ x) ((stdOrthonormalBasis ℝ E) i))
                ∂(restrictedVolume Ω)) =
              -(∫ x, G i x * φ x ∂(restrictedVolume Ω))) ∧
          (∀ φ : E → ℝ, SmoothCompactlySupportedIn Ω φ →
            ∀ i j : Fin (Module.finrank ℝ E),
              (∫ x, u x * (bilinearIteratedFDerivTwo ℝ φ x
                    ((stdOrthonormalBasis ℝ E) i) ((stdOrthonormalBasis ℝ E) j))
                  ∂(restrictedVolume Ω)) =
                ∫ x, D i j x * φ x ∂(restrictedVolume Ω))

/-- The coordinate trace of the weak Hessian matrix, representing `Δu`. -/
noncomputable def weakSecondDerivativeTrace
    (D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ) (x : E) : ℝ :=
  ∑ i, D i i x

/-- A weak `H²` solution of `Δ²u = a u` in the interior of `Ω`. -/
def IsWeakBiharmonicSolutionIn (Ω : Set E) (a u : E → ℝ) : Prop :=
  ∃ (G : Fin (Module.finrank ℝ E) → E → ℝ)
    (D : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ),
    HasWeakH2DerivativesIn Ω u G D ∧
      ∀ φ : E → ℝ, SmoothCompactlySupportedIn Ω φ →
        (∫ x, weakSecondDerivativeTrace D x * (Laplacian.laplacian φ) x
            ∂(restrictedVolume Ω)) =
          ∫ x, a x * u x * φ x ∂(restrictedVolume Ω)

/-- The critical Brezis–Kato integrability hypothesis `a ∈ L^{n/4}(Ω)`. -/
def HasCriticalPotentialIn (Ω : Set E) (a : E → ℝ) : Prop :=
  MemLp a (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 4)) (restrictedVolume Ω)

/-- Local membership in every finite `L^q` class: near each point of `Ω`, some open neighborhood
contained in `Ω` supports an `L^q` bound for `u`. -/
def LocallyMemLpIn (Ω : Set E) (q : ℝ) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ U : Set E,
    IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      MemLp u (ENNReal.ofReal q) (restrictedVolume U)

end WeakFormulation

/-- Local form of the higher-integrability question for critical fourth-order weak solutions. -/
def LocalCriticalBiharmonicRegularity : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E],
    4 ≤ Module.finrank ℝ E →
      ∀ (Ω : Set E) (a u : E → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω →
          HasCriticalPotentialIn Ω a →
            IsWeakBiharmonicSolutionIn Ω a u →
              ∀ q : ℝ, 1 ≤ q → LocallyMemLpIn Ω q u

/-- Main formal statement of the question. -/
theorem main : LocalCriticalBiharmonicRegularity := by
  sorry

end OMA.S_mo_125135
