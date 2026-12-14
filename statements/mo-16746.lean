import Mathlib

/-!
# Angular momentum operators and the Laplacian on R^3
Source: https://mathoverflow.net/questions/16746
The asker recalls that the angular momentum generators L_x, L_y, L_z (Killing fields of the round
sphere) satisfy that the sum of their squares is the Laplacian of S^2 inside R^3, and asks for the
precise statement and proof. We prove the precise identity on R^3 for every C^2 function f:
  L_x^2 f + L_y^2 f + L_z^2 f = |x|^2 * (Laplacian f) - E(E f) - E f,
where L_{ij} = x_i d_j - x_j d_i are the rotation (Killing) fields and E = sum x_i d_i is the Euler
(radial scaling) operator. Hence for functions of degree 0 homogeneity (E f = 0), the sum of the
squares of the Killing fields is |x|^2 times the Laplacian, i.e. the Laplacian of the sphere at
|x| = 1. The Laplacian is Mathlib's `Laplacian.laplacian`.
-/

namespace OMA.S_mo_16746

/-- Partial derivative in the i-th coordinate direction. -/
noncomputable def D (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Rotation (angular momentum, Killing) vector field `x_i ∂_j - x_j ∂_i` acting on functions. -/
noncomputable def L (i j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => x i * D f j x - x j * D f i x

/-- The Euler (radial scaling) operator `∑ x_i ∂_i`. -/
noncomputable def Eul (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x => ∑ i, x i * D f i x

theorem main : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ 2 f →
    ∀ x : EuclideanSpace ℝ (Fin 3),
      L 0 1 (L 0 1 f) x + L 1 2 (L 1 2 f) x + L 2 0 (L 2 0 f) x =
        ‖x‖ ^ 2 * Laplacian.laplacian f x - Eul (Eul f) x - Eul f x := by
  sorry

end OMA.S_mo_16746
