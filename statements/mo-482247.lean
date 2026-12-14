import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Canonical trivialization of the square of the determinant from a nondegenerate bilinear form

Source: https://mathoverflow.net/questions/482247 (question body)

The question states that when a finite-dimensional vector space `V` (specifically `H¹(E)`)
carries a nondegenerate symmetric bilinear form `B`, the square of its determinant line
`det(V) ⊗ det(V)` is canonically trivialized.

We formalize this for any field `k`, any finite-dimensional `k`-vector space `V` with
a basis of size `n` (equivalently `Module.finrank k V = n`), and any nondegenerate
bilinear form `B : LinearMap.BilinForm k V`: there exists a linear equivalence
`e : (V [⋀^Fin n]→ₗ[k] k) ⊗[k] (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k`
such that for *every* basis `b : Module.Basis (Fin n) k V` and all alternating `n`-forms
`ω₁, ω₂ : V [⋀^Fin n]→ₗ[k] k`,
`e (ω₁ ⊗ₜ[k] ω₂) = (ω₁ b * ω₂ b) / (LinearMap.BilinForm.toMatrix b B).det`.
This basis-independence expresses the canonicity of the trivialization.

Conventions: `det(V)` is modeled as `V [⋀^Fin n]→ₗ[k] k` (`AlternatingMap k V k (Fin n)`),
`LinearMap.BilinForm.toMatrix b B` is the Gram matrix of `B` in basis `b`, and `⊗[k]` is
`TensorProduct`.

Credit: @yhay81

Not stated: algebraic curves over `ℂ`, symplectic local systems `E`, cohomology `H¹(E)`,
and whether a canonical square-root trivialization of `det(H¹(E))` exists.
-/

open scoped TensorProduct

namespace OMA.S_mo_482247

theorem main :
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (n : ℕ), Module.finrank k V = n →
      ∀ (B : LinearMap.BilinForm k V), B.Nondegenerate →
        ∃ e : (V [⋀^Fin n]→ₗ[k] k) ⊗[k] (V [⋀^Fin n]→ₗ[k] k) ≃ₗ[k] k,
          ∀ (b : Module.Basis (Fin n) k V) (ω₁ ω₂ : V [⋀^Fin n]→ₗ[k] k),
            e (ω₁ ⊗ₜ[k] ω₂) =
              (ω₁ b * ω₂ b) / (LinearMap.BilinForm.toMatrix b B).det := by
  sorry

end OMA.S_mo_482247
