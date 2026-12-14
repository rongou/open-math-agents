import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Splitting of the pushout X ∪_I X ≅ X ⊕ (X / im f) for R-modules

Source: https://mathoverflow.net/questions/454344 (question body, "The case k = 2").
Conventions: Over a commutative ring `R`, for `R`-modules `I, X` and an `R`-linear map `f : I →ₗ[R] X`,
the cokernel is `X ⧸ LinearMap.range f` and the pushout `X ∪_I X` of `f` along `f` is the quotient
`(X × X) ⧸ pushoutRel R I X f`, where `pushoutRel R I X f = LinearMap.range (f.prod (-f))` is the
submodule `{(f a, -f a) | a : I}`. This formalizes the `k = 2` splitting `X ∪_I X ≅ X ⊕ Y` in the
category of `R`-modules via `[(x₁, x₂)] ↦ (x₁ + x₂, mkQ x₂)`.
Credit: @yhay81

Not stated here: the open question on higher-dimensional punctured cubes `D_k(f)` in a stably
monoidal `∞`-category for `k ≥ 3`.
-/

namespace OMA.S_mo_454344

/-- The pushout relation submodule `{(f a, -f a) | a : I} ≤ X × X`. -/
def pushoutRel (R I X : Type) [CommRing R] [AddCommGroup I] [Module R I]
    [AddCommGroup X] [Module R X] (f : I →ₗ[R] X) : Submodule R (X × X) :=
  LinearMap.range (f.prod (-f))

/-- For any `R`-linear map `f : I →ₗ[R] X`, the pushout `(X × X) ⧸ {(f a, -f a) | a : I}` is
`R`-linearly isomorphic to `X × (X ⧸ LinearMap.range f)` via `[(x₁, x₂)] ↦ (x₁ + x₂, mkQ x₂)`. -/
theorem main :
    ∀ (R I X : Type) [CommRing R] [AddCommGroup I] [Module R I]
      [AddCommGroup X] [Module R X] (f : I →ₗ[R] X),
      ∃ e : ((X × X) ⧸ pushoutRel R I X f) ≃ₗ[R] (X × (X ⧸ LinearMap.range f)),
        ∀ x₁ x₂ : X,
          e ((pushoutRel R I X f).mkQ (x₁, x₂)) = (x₁ + x₂, (LinearMap.range f).mkQ x₂) := by
  sorry

end OMA.S_mo_454344
