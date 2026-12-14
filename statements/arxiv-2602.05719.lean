import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic completeness for time-periodic short-range many-body Hamiltonians

Source: Erik Skibsted, *Finite energy subspace for time-periodic Schrödinger
operators*, Section 2, https://arxiv.org/html/2602.05719v1.

We use the generalized model in Section 2.1. A proper nonzero collision plane
is equivalent to a chain of length at least three. Condition 2.1 uses
coordinate partial derivatives on the internal spaces. The derivative norms
below give the same uniform bounds in any orthonormal coordinates.

Theorem 2.10 and its time-reversed counterpart identify asymptotic
completeness in (1.6b) with the finite-energy criterion (2.9) in both time
directions for every absolutely continuous state. Definition 2.7 identifies
these states by orthogonality to the eigenvectors of the monodromy. The
Fourier tail is the norm of the projection onto kinetic energies above the
cutoff. Its monotonicity in the cutoff gives the stated eventual bound from
the iterated limit in (2.9).
-/

namespace OMA.S_arxiv_2602_05719

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

abbrev Position (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev State (d : ℕ) := Lp ℂ 2 (volume : Measure (Position d))

def isShortRange {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : ℝ) (V : ℝ × Y → ℝ) : Prop :=
  let timeDerivative := fun t y => deriv (fun s => V (s, y)) t
  let spaceDerivative := fun t y => fderiv ℝ (fun z => V (t, z)) y
  (∀ t y, V (t + 1, y) = V (t, y)) ∧
    ContDiff ℝ 2 V ∧
    (∀ ε > 0, ∃ R > 0, ∀ t y, R ≤ ‖y‖ →
      |V (t, y)| ≤ ε ∧ |spaceDerivative t y y| ≤ ε) ∧
    (∃ C > 0, ∃ R > 0, ∀ t y, R ≤ ‖y‖ →
      |V (t, y)| ≤ C ∧ |timeDerivative t y| ≤ C ∧
      ‖y‖ * ‖spaceDerivative t y‖ ≤ C ∧
      ‖y‖ * ‖fderiv ℝ (timeDerivative t) y‖ ≤ C ∧
      ‖y‖ ^ 2 * ‖iteratedFDeriv ℝ 2 (fun z => V (t, z)) y‖ ≤ C) ∧
    (∃ C > 0, ∃ R > 0, ∀ t y, R ≤ ‖y‖ →
      ‖y‖ ^ (1 + 2 * μ) * |V (t, y)| ≤ C ∧
      ‖y‖ ^ (1 + 2 * μ) * ‖spaceDerivative t y‖ ≤ C)

def totalPotential {d : ℕ} (A : Finset (Submodule ℝ (Position d)))
    (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ)
    (t : ℝ) (x : Position d) : ℝ := by
  classical
  exact ∑ S ∈ A.erase ⊤, V S (t, (Sᗮ).orthogonalProjectionOnto x)

/-- Mathlib's Fourier character uses 2π, so the symbol of the negative
Laplacian carries the factor (2π)². -/
def kineticEnergy {d : ℕ} (ξ : Position d) : ℝ :=
  (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

def kineticProduct {d : ℕ} (ψ : State d) (ξ : Position d) : ℂ :=
  (kineticEnergy ξ : ℂ) * Lp.fourierTransformₗᵢ (Position d) ℂ ψ ξ

def potentialProduct {d : ℕ} (V : ℝ → Position d → ℝ)
    (t : ℝ) (ψ : State d) (x : Position d) : ℂ :=
  (V t x : ℂ) * ψ x

/-- The strong equation on H², expressed using the domain of the Fourier
multiplier for the negative Laplacian, along with the unitary cocycle and
period in (2.1). -/
def isPropagator {d : ℕ} (V : ℝ → Position d → ℝ)
    (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d) : Prop :=
  (∀ t ψ, U t t ψ = ψ) ∧
    (∀ s r t ψ, U s r (U r t ψ) = U s t ψ) ∧
    (∀ t s ψ, U (t + 1) (s + 1) ψ = U t s ψ) ∧
    (∀ ψ, Continuous (fun p : ℝ × ℝ => U p.1 p.2 ψ)) ∧
    (∀ ψ, MemLp (kineticProduct ψ) 2 volume → ∀ t s,
      ∃ (hK : MemLp (kineticProduct (U t s ψ)) 2 volume)
        (hV : MemLp (potentialProduct V t (U t s ψ)) 2 volume),
        HasDerivAt (fun r => U r s ψ)
          ((-Complex.I) • ((Lp.fourierTransformₗᵢ (Position d) ℂ).symm
            (hK.toLp _) + hV.toLp _)) t)

def highEnergyNorm {d : ℕ} (E : ℝ) (ψ : State d) : ℝ :=
  (eLpNorm (Lp.fourierTransformₗᵢ (Position d) ℂ ψ : Position d → ℂ) 2
    (volume.restrict {ξ | E < kineticEnergy ξ})).toReal

def hasFiniteEnergyAlong {d : ℕ} (direction : Filter ℝ) (evolution : ℝ → State d) : Prop :=
  ∀ ε > (0 : ℝ), ∃ E > (0 : ℝ), ∀ᶠ t in direction, highEnergyNorm E (evolution t) < ε

theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (A : Finset (Submodule ℝ (Position d))),
        ⊥ ∈ A → ⊤ ∈ A →
        (∀ S ∈ A, ∀ T ∈ A, S ⊓ T ∈ A) →
        (∃ S ∈ A, S ≠ ⊥ ∧ S ≠ ⊤) →
      ∀ (μ : ℝ), 0 < μ → μ < 1 / 2 →
      ∀ (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ),
        (∀ S ∈ A, S ≠ ⊤ → isShortRange μ (V S)) →
      ∀ (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d),
        isPropagator (totalPotential A V) U →
      ∀ (ψ : State d),
        (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ ψ = 0) →
      hasFiniteEnergyAlong atTop (fun t => U t 0 ψ) ∧
      hasFiniteEnergyAlong atBot (fun t => U t 0 ψ) := by
  sorry

end

end OMA.S_arxiv_2602_05719
