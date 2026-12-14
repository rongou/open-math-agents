import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Left adjoint universal property and naturality of the symmetric algebra `Sym*_k`

Source: https://mathoverflow.net/questions/315407 (question body).
Credit: @yhay81

The question starts from the free-forgetful adjunction `Sym* ⊣ U` between commutative
algebras and the underlying symmetric monoidal category (`CAlg(𝒞) → 𝒞`).

We formalize the classical `Mod_k`/`CAlg_k` version using `SymmetricAlgebra k M`: for any
commutative ring `k`, `k`-module `M`, and commutative `k`-algebra `A`, there is a bijection
`φ : (SymmetricAlgebra k M →ₐ[k] A) ≃ (M →ₗ[k] A)` (`f ↦ f.toLinearMap.comp (SymmetricAlgebra.ι k)`)
that is natural both in `A` (for `ψ : A →ₐ[k] B`, `φ (ψ.comp f) = ψ.toLinearMap.comp (φ f)`)
and in `M` (for `g : M' →ₗ[k] M`, `φ (f.comp (symMap g)) = (φ f).comp g`).

Not stated here: `∞`-categories of stable `k`-linear categories or compact generation of
`Sym*(𝒟)`.
-/

namespace OMA.S_mo_315407

/-- Functorial action of `SymmetricAlgebra k` on a `k`-linear map `g : M' →ₗ[k] M`. -/
noncomputable def symMap {k M' M : Type} [CommRing k] [AddCommGroup M'] [Module k M']
    [AddCommGroup M] [Module k M] (g : M' →ₗ[k] M) :
    SymmetricAlgebra k M' →ₐ[k] SymmetricAlgebra k M :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k M).comp g)

/-- The symmetric algebra `SymmetricAlgebra k` is left adjoint to the forgetful functor
from commutative `k`-algebras to `k`-modules, with naturality in both variables. -/
theorem main :
    ∀ {k : Type} [CommRing k],
      ∃ φ : ∀ {M A : Type} [AddCommGroup M] [Module k M] [CommRing A] [Algebra k A],
          (SymmetricAlgebra k M →ₐ[k] A) ≃ (M →ₗ[k] A),
        (∀ {M A B : Type} [AddCommGroup M] [Module k M] [CommRing A] [Algebra k A]
            [CommRing B] [Algebra k B] (f : SymmetricAlgebra k M →ₐ[k] A) (ψ : A →ₐ[k] B),
            φ (ψ.comp f) = ψ.toLinearMap.comp (φ f)) ∧
        (∀ {M M' A : Type} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
            [CommRing A] [Algebra k A] (f : SymmetricAlgebra k M →ₐ[k] A) (g : M' →ₗ[k] M),
            φ (f.comp (symMap g)) = (φ f).comp g) := by
  sorry

end OMA.S_mo_315407
