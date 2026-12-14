import Mathlib

/-!
# Gaussian lower bound for the Neumann heat kernel

Source: https://mathoverflow.net/questions/453486
Credit: @Eloitor

The domain need not be convex. We use the heat equation ∂ₜu = Δu with
Lebesgue measure and the intrinsic distance in the open domain.
-/

namespace OMA.S_mo_453486

open Set MeasureTheory
open scoped Topology Laplacian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Near a boundary point the domain lies on the negative side of a regular
C² level set. Its defining function has outward gradient there. -/
def DefinesBoundaryAt (U : Set (Space n)) (z : Space n) (ρ : Space n → ℝ) : Prop :=
  ContDiffAt ℝ 2 ρ z ∧ ρ z = 0 ∧ gradient ρ z ≠ 0 ∧
  ∀ᶠ w in 𝓝 z, w ∈ U ↔ ρ w < 0

def HasC2Boundary (U : Set (Space n)) : Prop :=
  ∀ z ∈ frontier U, ∃ ρ, DefinesBoundaryAt U z ρ

/-- Total variation gives arc length, including infinite length for
nonrectifiable paths. In a connected open Euclidean domain the infimum
between interior points is finite since they can be joined by a polygonal path. -/
noncomputable def innerDistance (U : Set (Space n)) (x y : Space n) : ℝ :=
  (⨅ (γ : Path x y) (_ : range γ ⊆ U), eVariationOn γ univ).toReal

/-- The spatial derivative at the boundary is taken from inside the closure.
Normalization of the outward normal is immaterial for zero flux. -/
def NeumannHeatSolution (U : Set (Space n)) (f : Space n → ℝ)
    (u : ℝ → Space n → ℝ) : Prop :=
  ContinuousOn (fun q : ℝ × Space n => u q.1 q.2) (Ici 0 ×ˢ closure U) ∧
  EqOn (u 0) f (closure U) ∧
  ∀ t : ℝ, 0 < t →
    ContDiffOn ℝ 1 (u t) (closure U) ∧ ContDiffOn ℝ 2 (u t) U ∧
    (∀ x ∈ U, HasDerivAt (fun s => u s x) (Δ (u t) x) t) ∧
    ∀ z ∈ frontier U, ∀ ρ, DefinesBoundaryAt U z ρ →
      fderivWithin ℝ (u t) (closure U) z (gradient ρ z) = 0

/-- The kernel represents the Neumann solution for every continuous initial
datum. Continuity in the integration variable fixes the pointwise version. -/
def IsNeumannHeatKernel (U : Set (Space n)) (p : Space n → Space n → ℝ → ℝ) : Prop :=
  (∀ x ∈ U, ∀ t : ℝ, 0 < t → ContinuousOn (fun y => p x y t) U) ∧
  ∀ f : Space n → ℝ, ContinuousOn f (closure U) →
    ∃ u, NeumannHeatSolution U f u ∧
      ∀ x ∈ U, ∀ t : ℝ, 0 < t →
        IntegrableOn (fun y => p x y t * f y) U ∧
        u t x = ∫ y in U, p x y t * f y

theorem main :
    ∀ (n : ℕ) (U : Set (Space n)), IsOpen U → IsConnected U →
    Bornology.IsBounded U → HasC2Boundary U →
    ∀ p : Space n → Space n → ℝ → ℝ, IsNeumannHeatKernel U p →
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ t : ℝ, 0 < t →
      1 / (C * t ^ ((n : ℝ) / 2)) * Real.exp (-(C * innerDistance U x y ^ 2) / t) ≤
        p x y t := by
  sorry

end OMA.S_mo_453486
