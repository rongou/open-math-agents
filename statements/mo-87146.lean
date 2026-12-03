import Mathlib

/-!
# Algebras with supremum-founded subalgebra lattice

Source: https://mathoverflow.net/questions/87146

The question asks for further families of algebras whose subalgebra lattices
are supremum-founded. The answer gives a countably generated free left module
over any infinite left Artinian ring. Its submodule lattice is
supremum-founded, some cyclic submodule is infinite, and some submodule is
not dually compact.

Formalization notes:
* A left module viewed as an algebra has the submodules as its subalgebras.
  The countable free module is the finitely supported function type
  `ℕ →₀ R`. Mathlib's `IsArtinianRing R` means left Artinian.
* The predicate uses minimality among elements below the upper endpoint
  and outside the principal ideal of the lower endpoint.
* Failure of one-generated local finiteness is witnessed by an infinite
  singleton span. Dual compactness is compactness in the order dual.
-/

namespace OMA.S_mo_87146

def SupremumFounded (L : Type*) [CompleteLattice L] : Prop :=
  ∀ ⦃x y : L⦄, x < y → ∃ s : L, Minimal (fun t => t ≤ y ∧ ¬ t ≤ x) s

theorem main :
    ∀ (R : Type*) [Ring R] [IsArtinianRing R] [Infinite R],
      SupremumFounded (Submodule R (ℕ →₀ R)) ∧
      (∃ m : ℕ →₀ R, Infinite (Submodule.span R ({m} : Set (ℕ →₀ R)))) ∧
      ∃ S : Submodule R (ℕ →₀ R), ¬ IsCompactElement (OrderDual.toDual S) := by
  sorry

end OMA.S_mo_87146
