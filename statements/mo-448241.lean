import Mathlib

namespace OMA.S_mo_448241

/-- A submodule `N` of an `R`-module `M` is a retract if there is an `R`-linear
retraction `r : M →ₗ[R] N` fixing every element of `N`. -/
def IsRetract {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∃ r : M →ₗ[R] N, ∀ x : N, r x = x

/-- There exists a group `G` and a finitely generated `ℤ[G]`-module `M` that is not
r-noetherian, i.e., admits a strictly ascending chain of `ℤ[G]`-module retracts. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (M : Type) (_ : AddCommGroup M)
      (_ : Module (MonoidAlgebra ℤ G) M),
      Module.Finite (MonoidAlgebra ℤ G) M ∧
      ∃ f : ℕ → Submodule (MonoidAlgebra ℤ G) M,
        (∀ n, IsRetract (f n)) ∧ StrictMono f := by
  sorry

end OMA.S_mo_448241
