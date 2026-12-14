import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Complex.Basic

/-!
# Additivity of Fredholm index under block sum of linear operators

Source: https://mathoverflow.net/questions/324359 (question body).

In discussing the block sum `A ⊕ B` of Fredholm operators on a complex vector space, the
question notes that kernels and cokernels add under block sum, so the Fredholm index
`ind(A) = dim ker(A) - dim coker(A)` is additive: `ind(A ⊕ B) = ind(A) + ind(B)`.
Here `V` is a complex vector space, `A, B : V →ₗ[ℂ] V` have finite-dimensional kernels and
cokernels, `A.prodMap B : V × V →ₗ[ℂ] V × V` is the block sum, and we prove both the linear
equivalences `ker (A.prodMap B) ≃ₗ[ℂ] ker A × ker B` and
`(V × V ⧸ range (A.prodMap B)) ≃ₗ[ℂ] (V ⧸ range A) × (V ⧸ range B)` and the resulting integer
index additivity `ind (A.prodMap B) = ind A + ind B`.

Credit: @yhay81

Not stated: whether block sum induces a unital H-space structure on the space `Fred(H)` of
bounded Fredholm operators on a separable Hilbert space `H`.
-/

namespace OMA.S_mo_324359

/-- The algebraic Fredholm index `dim ker(T) - dim coker(T)` as an integer. -/
noncomputable def fredholmIndex {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) : ℤ :=
  (Module.finrank ℂ (LinearMap.ker T) : ℤ) -
  (Module.finrank ℂ (V ⧸ LinearMap.range T) : ℤ)

/-- For linear operators `A, B : V →ₗ[ℂ] V` with finite-dimensional kernels and cokernels,
the block sum `A.prodMap B` has kernel and cokernel isomorphic to the products of the
respective kernels and cokernels, and its Fredholm index satisfies
`ind(A ⊕ B) = ind(A) + ind(B)`. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A B : V →ₗ[ℂ] V),
      Module.Finite ℂ (LinearMap.ker A) →
      Module.Finite ℂ (LinearMap.ker B) →
      Module.Finite ℂ (V ⧸ LinearMap.range A) →
      Module.Finite ℂ (V ⧸ LinearMap.range B) →
      Nonempty (LinearMap.ker (A.prodMap B) ≃ₗ[ℂ] LinearMap.ker A × LinearMap.ker B) ∧
      Nonempty (((V × V) ⧸ LinearMap.range (A.prodMap B)) ≃ₗ[ℂ]
        (V ⧸ LinearMap.range A) × (V ⧸ LinearMap.range B)) ∧
      fredholmIndex (A.prodMap B) = fredholmIndex A + fredholmIndex B := by
  sorry

end OMA.S_mo_324359
