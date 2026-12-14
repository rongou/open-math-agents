import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! # Partial tilting modules and Hom(T, -) into projective End(T)-modules
Source: https://mathoverflow.net/questions/233845
Credit: @yhay81

In the discussion of MO 233845, one considers the functor `ℱ = Hom_A(T, -)` for
an `A`-module `T` with endomorphism ring `B = End_A(T)` (acting by precomposition,
i.e. as a left `Bᵒᵖ`-module).

We formalize the foundational properties of `Hom_A(T, -)` for any ring `A` and
left `A`-module `T`, with `Bᵒᵖ := (Module.End A T)ᵐᵒᵖ` acting on `T →ₗ[A] M` by
`(MulOpposite.op f) • φ := φ.comp f`:
1. `T →ₗ[A] T` is isomorphic as a left `Bᵒᵖ`-module to `Bᵒᵖ` itself, and is
   therefore projective over `Bᵒᵖ`.
2. For any `m : ℕ` and any `A`-module `X` that is a direct summand of `Fin m → T`
   (i.e. there exist `A`-linear maps `i : X →ₗ[A] (Fin m → T)` and
   `p : (Fin m → T) →ₗ[A] X` with `p.comp i = LinearMap.id`), the left `Bᵒᵖ`-module
   `T →ₗ[A] X` is finitely generated and projective over `Bᵒᵖ`.
-/
namespace OMA.S_mo_233845

def homModule (A T M : Type) [Ring A] [AddCommGroup T] [Module A T]
    [AddCommGroup M] [Module A M] : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] M) where
  smul f φ := φ.comp (MulOpposite.unop f)
  one_smul φ := by ext x; rfl
  mul_smul f g φ := by ext x; rfl
  smul_zero f := by ext x; rfl
  smul_add f φ ψ := by ext x; rfl
  add_smul f g φ := by ext x; exact map_add φ _ _
  zero_smul φ := by ext x; exact map_zero φ

theorem main :
    ∀ (A T : Type) [Ring A] [AddCommGroup T] [Module A T],
      (letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T) := homModule A T T
       Nonempty ((T →ₗ[A] T) ≃ₗ[(Module.End A T)ᵐᵒᵖ] (Module.End A T)ᵐᵒᵖ) ∧
       Module.Projective (Module.End A T)ᵐᵒᵖ (T →ₗ[A] T)) ∧
      (∀ (m : ℕ) (X : Type) [AddCommGroup X] [Module A X]
        (i : X →ₗ[A] (Fin m → T)) (p : (Fin m → T) →ₗ[A] X),
        p.comp i = LinearMap.id →
        letI : Module (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) := homModule A T X
        Module.Finite (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X) ∧
        Module.Projective (Module.End A T)ᵐᵒᵖ (T →ₗ[A] X)) := by
  sorry

end OMA.S_mo_233845
