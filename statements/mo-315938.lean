import Mathlib

/-!
# Smooth dependence of planar Monge–Ampère solutions on the density multiplier

Source: Xin Nie, https://mathoverflow.net/questions/315938
Credit: @gearashi

The question starts with data for which the indicated Dirichlet solution
exists uniquely for each positive parameter. We state that premise directly,
since the source gives no quantitative boundary growth condition on f.
Uniqueness concerns the solution on the closed domain. Smooth dependence is
taken in the interior smooth topology: the solution is jointly smooth in the
positive parameter and the interior spatial variable. The boundary values are
only required to be continuous.
-/

namespace OMA.S_mo_315938

open Set
open scoped ContDiff

abbrev Plane := Fin 2 → ℝ

/-- Coordinate Hessian in the standard basis of the plane. -/
noncomputable def hessian (u : Plane → ℝ) (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ (fun y => fderiv ℝ u y) x (Pi.single i 1) (Pi.single j 1)

def solves (Ω : Set Plane) (f φ u : Plane → ℝ) (t : ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ ConvexOn ℝ Ω u ∧ ContDiffOn ℝ ∞ u Ω ∧
    EqOn u φ (frontier Ω) ∧ ∀ x ∈ Ω, (hessian u x).det = t * f x

theorem main : ∀ (Ω : Set Plane) (f φ : Plane → ℝ) (u : ℝ → Plane → ℝ),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
    ContDiffOn ℝ ∞ f Ω → (∀ x ∈ Ω, 0 < f x) → ContinuousOn φ (frontier Ω) →
    (∀ t : ℝ, 0 < t → solves Ω f φ (u t) t ∧
      ∀ v : Plane → ℝ, solves Ω f φ v t → EqOn v (u t) (closure Ω)) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Plane => u z.1 z.2) (Ioi 0 ×ˢ Ω) := by
  sorry

end OMA.S_mo_315938
