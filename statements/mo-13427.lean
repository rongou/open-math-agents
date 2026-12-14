import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Context algebra on the span of context vectors

Source: https://mathoverflow.net/questions/13427 (question body).

Given a function `L : A* → ℝ` on the free monoid `A* = FreeMonoid A`, the context vector of
`x ∈ A*` is `contextVec L x : A* × A* → ℝ` defined by `(y, z) ↦ L (y * x * z)`.
The question states that the real vector space spanned by `{contextVec L x | x ∈ A*}` carries
a unique associative, unital bilinear multiplication with unit `contextVec L 1` satisfying
`contextVec L x * contextVec L y = contextVec L (x * y)` for all `x, y ∈ A*`.

Credit: @yhay81

Not stated: whether this definition of context algebra is new in the literature, or the
non-commutative probability space structure when `∑_{x,y} L(x * y)` is finite.
-/

namespace OMA.S_mo_13427

/-- The context vector `x̂(y, z) = L(y * x * z)` associated to `x ∈ FreeMonoid A`. -/
def contextVec {A : Type} (L : FreeMonoid A → ℝ) (x : FreeMonoid A) :
    FreeMonoid A × FreeMonoid A → ℝ :=
  fun p => L (p.1 * x * p.2)

/-- The real vector space spanned by all context vectors `{x̂ | x ∈ FreeMonoid A}`. -/
def contextSpace {A : Type} (L : FreeMonoid A → ℝ) :
    Submodule ℝ (FreeMonoid A × FreeMonoid A → ℝ) :=
  Submodule.span ℝ (Set.range (contextVec L))

/-- Each context vector belongs to `contextSpace L`. -/
def contextVecMem {A : Type} (L : FreeMonoid A → ℝ) (x : FreeMonoid A) : contextSpace L :=
  ⟨contextVec L x, Submodule.subset_span ⟨x, rfl⟩⟩

/-- There is a unique `ℝ`-bilinear multiplication on `contextSpace L` satisfying
`x̂ * ŷ = (x * y)̂` for all `x, y ∈ FreeMonoid A`, and it is associative with unit `1̂`. -/
theorem main :
    ∀ {A : Type} (L : FreeMonoid A → ℝ),
      ∃! mul : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L,
        (∀ x y : FreeMonoid A,
          mul (contextVecMem L x) (contextVecMem L y) = contextVecMem L (x * y)) ∧
        (∀ u v w : contextSpace L, mul (mul u v) w = mul u (mul v w)) ∧
        (∀ u : contextSpace L, mul (contextVecMem L 1) u = u) ∧
        (∀ u : contextSpace L, mul u (contextVecMem L 1) = u) := by
  sorry

end OMA.S_mo_13427
