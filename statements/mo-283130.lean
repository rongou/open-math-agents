import Mathlib

/-!
# Coordinate-free linear algebra and finite matrix coordinates

Source: https://mathoverflow.net/questions/283130
Credit: @marcusbuffett
-/

open scoped TensorProduct Matrix

namespace OMA.S_mo_283130

/-- Tensor and exterior powers act on linear maps before any basis is
chosen. In finite bases, every linear map is represented by a unique
matrix, and dualizing the map transposes this matrix. -/
theorem main :
    (∀ (K V W : Type) [Field K] [AddCommGroup V] [AddCommGroup W]
      [Module K V] [Module K W] (f : V →ₗ[K] W) (n : ℕ),
      (∀ v v' : V, TensorProduct.map f f (v ⊗ₜ[K] v') = f v ⊗ₜ[K] f v') ∧
      (∀ vs : Fin n → V,
        exteriorPower.map n f (exteriorPower.ιMulti K n vs) =
          exteriorPower.ιMulti K n (f ∘ vs))) ∧
    (∀ (K V W : Type) [Field K] [AddCommGroup V] [AddCommGroup W]
      [Module K V] [Module K W] (m n : ℕ)
      (b : Module.Basis (Fin m) K V) (c : Module.Basis (Fin n) K W),
      (∀ A : Matrix (Fin n) (Fin m) K, ∃! f : V →ₗ[K] W, LinearMap.toMatrix b c f = A) ∧
      (∀ f : V →ₗ[K] W,
        LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose f) =
          (LinearMap.toMatrix b c f)ᵀ)) := by
  sorry

end OMA.S_mo_283130
