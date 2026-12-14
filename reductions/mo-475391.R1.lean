import OMAStatements.S_mo_475391

/-!
# Reduction mo-475391.R1: the exact orbit maximum, split into upper bound and attainment

`largest A` is the maximum, over column permutations σ, of the matrix word obtained after sorting
the rows in descending lexicographic order.  The problem asks that this equals the maximum over
*all* row and column permutations.  The two halves are stated separately here:

* H1: every row/column permutation is below `largest` (sorting the rows descending never decreases
  the lexicographic matrix word, and a maximum of a finite image bounds its members);
* H2: `largest` is attained by some row/column permutation (the maximising image element is itself a
  matrix word, for the row permutation that sorts its rows).

Together they say exactly that `largest A` is the maximum of the orbit of `A`.
-/

namespace OMA.R_mo_475391_R1

open OMA.S_mo_475391

/-- Upper bound: every row-and-column permutation of `A` is at most `largest A`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (A : Incidence m n) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)),
    matrixWord A ρ σ ≤ largest A

/-- Attainment: `largest A` is the matrix word of some pair of row and column permutations. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (A : Incidence m n),
    ∃ (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin n)), largest A = matrixWord A ρ σ

theorem main : H1 → H2 → type_of% @OMA.S_mo_475391.main := by
  intro h1 h2 m n A
  exact ⟨h1 m n A, h2 m n A⟩

end OMA.R_mo_475391_R1
