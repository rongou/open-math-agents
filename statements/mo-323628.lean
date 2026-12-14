import Mathlib

/-! # Boundary conditions after the Da Prato–Debussche subtraction
Source: https://mathoverflow.net/questions/323628

At any fixed time, write v = u - z. The theorem gives the induced normal
and Navier boundary data, without presupposing boundary conditions for z.
In particular v has homogeneous Navier conditions if and only if z does.
We use classical spatial derivatives at the boundary; no assertion of
existence or regularity for the stochastic heat equation is made here.
The result holds for arbitrary boundary normal and tangent fields and
arbitrary domains, hence in particular for bounded smooth planar domains.
-/
namespace OMA.S_mo_323628
noncomputable section

abbrev Vec := Fin 2 → ℝ

def jacobian (f : Vec → Vec) (x : Vec) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (fderiv ℝ f x (Pi.single j 1)) i

def strain (f : Vec → Vec) (x : Vec) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (jacobian f x + (jacobian f x).transpose)

/-- The tangential Navier boundary operator 2 D(f)n · τ + α f · τ. -/
def navier (α : ℝ) (f : Vec → Vec) (x n τ : Vec) : ℝ :=
  2 * ((strain f x).mulVec n ⬝ᵥ τ) + α * (f x ⬝ᵥ τ)

def HomogeneousBC (Ω : Set Vec) (α : ℝ) (n τ f : Vec → Vec) : Prop :=
  ∀ x ∈ frontier Ω, f x ⬝ᵥ n x = 0 ∧ navier α f x (n x) (τ x) = 0

theorem main :
    ∀ (Ω : Set Vec) (α : ℝ) (n τ u z : Vec → Vec),
    0 < α →
    (∀ x ∈ frontier Ω, DifferentiableAt ℝ u x) →
    (∀ x ∈ frontier Ω, DifferentiableAt ℝ z x) →
    HomogeneousBC Ω α n τ u →
    (∀ x ∈ frontier Ω,
      (u - z) x ⬝ᵥ n x = -(z x ⬝ᵥ n x) ∧
      navier α (u - z) x (n x) (τ x) = -navier α z x (n x) (τ x)) ∧
    (HomogeneousBC Ω α n τ (u - z) ↔ HomogeneousBC Ω α n τ z) := by
  sorry

end
end OMA.S_mo_323628
