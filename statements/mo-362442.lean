import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Opposite

/-!
# Finding automorphisms and cyclic modules via QPA

Source: https://mathoverflow.net/questions/362442
Credit: @yhay81

Given an algebra `A` over a commutative ring `R` and an `(A, A)`-bimodule `B` known to be
isomorphic to a twisted bimodule `_{g}A_{1}` for some `R`-algebra automorphism `g : A ≃ₐ[R] A`,
Questions 1 and 3 ask how to recover a twisting automorphism `f` and a cyclic generator `b` of `B`
from an arbitrary right `A`-module isomorphism `φ : A_A ≃ B_A`.

Following the answer (Theorem 1.4 of Green–Snashall–Solberg, Proc. AMS 2003), set `b := φ 1` and
define `f(a) := φ⁻¹(a • b)`. Then `f` is an `R`-algebra automorphism of `A` conjugate to `g` by
a unit of `A`, `φ` becomes an `(A, A)`-bimodule isomorphism from `_{f}A_{1}` to `B`, and `b`
generates `B` as a cyclic right `A`-module (hence as a cyclic `A^e`-module).
-/

namespace OMA.S_mo_362442

theorem main :
    ∀ {R A B : Type} [CommRing R] [Ring A] [Algebra R A]
      [AddCommGroup B] [Module A B] [Module Aᵐᵒᵖ B] [SMulCommClass A Aᵐᵒᵖ B]
      (g : A ≃ₐ[R] A)
      (ψ : B ≃+ A)
      (_hψ_left : ∀ (a : A) (y : B), ψ (a • y) = g a * ψ y)
      (_hψ_right : ∀ (a : A) (y : B), ψ (MulOpposite.op a • y) = ψ y * a)
      (φ : A ≃ₗ[Aᵐᵒᵖ] B),
      ∃ f : A ≃ₐ[R] A,
        (∀ a : A, f a = φ.symm (a • φ 1)) ∧
        (∃ u : Aˣ, ∀ a : A, f a = (↑u⁻¹ : A) * g a * (↑u : A)) ∧
        (∀ a x c : A, φ (f a * x * c) = a • (MulOpposite.op c • φ x)) ∧
        (∀ y : B, ∃ a : A, MulOpposite.op a • φ 1 = y) := by
  sorry

end OMA.S_mo_362442
