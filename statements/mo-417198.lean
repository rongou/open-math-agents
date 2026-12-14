import Mathlib

/-! # Interesting uniform posets
Source: https://mathoverflow.net/questions/417198

The lattices of subspaces over any fixed finite field form a uniform sequence.
The grading is dimension; the upper interval at a subspace of codimension `i`
is the lattice of subspaces of the `i`-dimensional quotient.
-/

namespace OMA.S_mo_417198

theorem main :
    ∀ (K : Type) [Field K] [Finite K],
      (∀ n : ℕ,
        Finite (Submodule K (Fin n → K)) ∧
        Module.finrank K (↥(⊥ : Submodule K (Fin n → K))) = 0 ∧
        Module.finrank K (↥(⊤ : Submodule K (Fin n → K))) = n ∧
        (∀ U V : Submodule K (Fin n → K), U < V →
          Module.finrank K U < Module.finrank K V) ∧
        (∀ U V : Submodule K (Fin n → K), U ⋖ V →
          Module.finrank K V = Module.finrank K U + 1)) ∧
      (∀ (n i : ℕ) (U : Submodule K (Fin n → K)),
        Module.finrank K U + i = n →
        Nonempty (↥(Set.Ici U) ≃o Submodule K (Fin i → K))) := by
  sorry

end OMA.S_mo_417198
