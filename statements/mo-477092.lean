import Mathlib.Algebra.Lie.BaseChange

/-!
# Pointwise and tensor current Lie algebras and their pointwise modules

Source: https://mathoverflow.net/questions/477092 (question body and comments).
Credit: @yhay81

The question introduces current Lie algebras (functions on a space `X` valued in a Lie
algebra `L` with the pointwise Lie bracket, or algebraically `A ⊗_k L` for a commutative
`k`-algebra `A`) together with their pointwise modules (functions `X → M` valued in an
`L`-module `M`).

We formalize both constructions over any commutative ring `k`:
1. On `X → L`, there is a `k`-Lie algebra structure with pointwise bracket
   `⁅f, g⁆ x = ⁅f x, g x⁆`;
2. On `X → M` (for any `L`-module `M`), there is a Lie module structure over `X → L` with
   pointwise action `⁅f, m⁆ x = ⁅f x, m x⁆`;
3. On `A ⊗[k] L` (for any commutative `k`-algebra `A`), there is a `k`-Lie algebra
   structure satisfying `⁅a ⊗ₜ[k] x, b ⊗ₜ[k] y⁆ = (a * b) ⊗ₜ[k] ⁅x, y⁆`.

Not stated here: smooth/Gelfand–Fuks cohomology of higher-dimensional current algebras.
-/

namespace OMA.S_mo_477092

open scoped TensorProduct

/-- Pointwise current Lie algebras `X → L`, their pointwise Lie modules `X → M`, and
tensor current Lie algebras `A ⊗[k] L` with bracket `⁅a ⊗ₜ x, b ⊗ₜ y⁆ = (a * b) ⊗ₜ ⁅x, y⁆`. -/
theorem main :
    ∀ {k L : Type} [CommRing k] [LieRing L] [LieAlgebra k L],
      (∀ (X : Type),
        ∃ (_ : LieRing (X → L)) (_ : LieAlgebra k (X → L)),
          (∀ (f g : X → L) (x : X), ⁅f, g⁆ x = ⁅f x, g x⁆) ∧
          (∀ (M : Type) [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M],
            ∃ (_ : LieRingModule (X → L) (X → M)) (_ : LieModule k (X → L) (X → M)),
              ∀ (f : X → L) (m : X → M) (x : X), ⁅f, m⁆ x = ⁅f x, m x⁆)) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A],
        ∃ (_ : LieRing (A ⊗[k] L)) (_ : LieAlgebra k (A ⊗[k] L)),
          ∀ (a b : A) (x y : L),
            ⁅a ⊗ₜ[k] x, b ⊗ₜ[k] y⁆ = (a * b) ⊗ₜ[k] ⁅x, y⁆) := by
  sorry

end OMA.S_mo_477092
