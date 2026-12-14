import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Injectivity of a Morphism of Torsion-Free Modules After Base Change to the Fraction Field

Source: https://mathoverflow.net/questions/455658 (first comment on the question).
In discussing maps between cotangent spaces of Néron models over a ring of integers `𝒪_K`,
the first comment states: a morphism of torsion-free modules that is injective after tensor
product with the fraction field has kernel zero (i.e., is injective).

Conventions: `R` is an integral domain (`[CommRing R] [IsDomain R]`), `K` is a field of
fractions of `R` (`[Field K] [Algebra R K] [IsFractionRing R K]`), `M` and `N` are
`R`-modules with `M` torsion-free (`[IsTorsionFree R M]`), and `f : M →ₗ[R] N` is an
`R`-linear map. Tensoring with `K` is `LinearMap.baseChange K f : K ⊗[R] M →ₗ[K] K ⊗[R] N`.

Credit: @yhay81

Not stated here: failure of surjectivity or exactness after tensoring with the residue field
for Néron models of abelian varieties.
-/

namespace OMA.S_mo_455658

/-- If `f : M →ₗ[R] N` is an `R`-linear map from a torsion-free `R`-module `M` over an
integral domain `R` with fraction field `K`, and `LinearMap.baseChange K f` is injective,
then `f` is injective (and `LinearMap.ker f = ⊥`). -/
theorem main :
    ∀ (R K M N : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
      [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module.IsTorsionFree R M]
      (f : M →ₗ[R] N),
      Function.Injective (LinearMap.baseChange K f) →
        Function.Injective f ∧ LinearMap.ker f = ⊥ := by
  sorry

end OMA.S_mo_455658
