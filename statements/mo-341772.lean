import Mathlib

/-!
# Maximum Principles in Parabolic PDE with Neumann Condition

Source: https://mathoverflow.net/questions/341772
Credit: @Eloitor

We take the classical interpretation of the displayed problem, with positive
diffusivity D. The comparison principle orders functions by their initial
values and parabolic differential inequalities, with zero normal derivative
for both. For positive initial data we state the resulting maximum and
minimum estimates and uniqueness. Compare Protter and Weinberger, Maximum
Principles in Differential Equations, Ch. 3, cited in the question.
-/

namespace OMA.S_mo_341772

open Set
open scoped Topology Laplacian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A regular local defining function, negative on the interior side.
Its gradient at x points out of Ω. -/
def DefinesBoundaryAt (Ω : Set (Space n)) (x : Space n) (φ : Space n → ℝ) : Prop :=
  ContDiffAt ℝ 1 φ x ∧ φ x = 0 ∧ gradient φ x ≠ 0 ∧
  ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ φ y < 0

def HasC1Boundary (Ω : Set (Space n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ φ, DefinesBoundaryAt Ω x φ

/-- The derivative in the outward normal direction is taken from inside Ω.
The length of the normal does not affect the zero derivative condition. -/
def ClassicalNeumann (Ω : Set (Space n)) (T : ℝ) (u : ℝ → Space n → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ closure Ω) ∧
  ∀ t ∈ Ioo 0 T,
    ContDiffOn ℝ 2 (u t) Ω ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t) ∧
    ∀ x ∈ frontier Ω, ∀ φ, DefinesBoundaryAt Ω x φ →
      HasDerivWithinAt (fun s : ℝ => u t (x + s • gradient φ x)) 0 (Iic 0) 0

/-- The operator ∂ₜ − DΔ − c, with the Laplacian acting only in space. -/
noncomputable def residual (D : ℝ) (c u : ℝ → Space n → ℝ) (t : ℝ) (x : Space n) : ℝ :=
  deriv (fun s => u s x) t - D * Δ (u t) x - c t x * u t x

def IsSolution (Ω : Set (Space n)) (T D : ℝ) (c : ℝ → Space n → ℝ)
    (ρ : Space n → ℝ) (u : ℝ → Space n → ℝ) : Prop :=
  ClassicalNeumann Ω T u ∧ EqOn (u 0) ρ Ω ∧
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c u t x = 0

theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → Bornology.IsBounded Ω → HasC1Boundary Ω →
    ∀ (T D C : ℝ) (c : ℝ → Space n → ℝ), 0 < T → 0 < D → 0 ≤ C →
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, |c t x| ≤ C) →
    (∀ u v : ℝ → Space n → ℝ, ClassicalNeumann Ω T u → ClassicalNeumann Ω T v →
      (∀ x ∈ Ω, u 0 x ≤ v 0 x) →
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, residual D c u t x ≤ residual D c v t x) →
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x) ∧
    (∀ ρ : Space n → ℝ, (∀ x ∈ Ω, 0 < ρ x) →
      ∀ u, IsSolution Ω T D c ρ u →
        (∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω,
          Real.exp (-C * t) * sInf (ρ '' Ω) ≤ u t x ∧
          u t x ≤ Real.exp (C * t) * sSup (ρ '' Ω)) ∧
        (∀ t ∈ Ico 0 T, ∀ x ∈ Ω, 0 < u t x) ∧
        (∀ v, IsSolution Ω T D c ρ v → ∀ t ∈ Ico 0 T, EqOn (u t) (v t) (closure Ω))) := by
  sorry

end OMA.S_mo_341772
