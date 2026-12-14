import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Derived tensor products and Tor of commutative monoids

Source: https://mathoverflow.net/questions/278429
Credit: @yhay81

The question opens with the classical properties of the tensor product of
commutative monoids `M ⊗_ℕ N`:
1. Tensor-Hom adjunction: for any commutative monoids `M`, `N`, `L`,
   `Hom(M ⊗_ℕ N, L) ≃ Hom(M, Hom(N, L))` sending `f` to `m ↦ n ↦ f (m ⊗ₜ n)`.
2. Agreement with the abelian-group tensor product: if `M` and `N` are abelian
   groups, then `M ⊗_ℕ N` is canonically isomorphic as an additive monoid to
   `M ⊗_ℤ N` via `m ⊗ₜ[ℕ] n ↦ m ⊗ₜ[ℤ] n`.
-/

open scoped TensorProduct

namespace OMA.S_mo_278429

theorem main :
    (∀ (M N L : Type) [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L],
      ∃ e : ((M ⊗[ℕ] N) →+ L) ≃ (M →+ (N →+ L)),
        ∀ (f : (M ⊗[ℕ] N) →+ L) (m : M) (n : N), e f m n = f (m ⊗ₜ[ℕ] n)) ∧
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N],
      ∃ e : (M ⊗[ℕ] N) ≃+ (M ⊗[ℤ] N),
        ∀ (m : M) (n : N), e (m ⊗ₜ[ℕ] n) = m ⊗ₜ[ℤ] n) := by
  sorry

end OMA.S_mo_278429
