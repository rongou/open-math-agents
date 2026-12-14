import Mathlib

/-! # How to describe the subspace of invariants under the Rosati involution?
https://mathoverflow.net/questions/272126

Algebraic formulation in the given monomial basis of the geometric endomorphism algebra.
`F` is Frobenius, `V` is Verschiebung (its polarized adjoint), and `a` is the
order-five curve automorphism, whose polarized adjoint is its inverse.
-/
namespace OMA.S_mo_272126

theorem main : ∀ (E : Type*) [Ring E] [Algebra ℚ E] (F V a : E)
    (b : Module.Basis (Fin 4 × Fin 4) ℚ E)
    (hb : ∀ k, b k = F ^ (k.1.val) * a ^ (k.2.val))
    (r : E →ₗ[ℚ] E) (hr : Function.Involutive r)
    (hm : ∀ x y, r (x * y) = r y * r x) (h1 : r 1 = 1)
    (hF : r F = V) (ha : r a = a ^ 4),
    LinearMap.ker (r - LinearMap.id) = Submodule.span ℚ
      (Set.range (fun k : Fin 4 × Fin 4 => F ^ k.1.val * a ^ k.2.val +
        (a ^ 4) ^ k.2.val * V ^ k.1.val)) := by sorry
end OMA.S_mo_272126
