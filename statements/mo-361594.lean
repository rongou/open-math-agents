import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Bijection between antichains and upward-closed families of subsets of Fin n

Source: https://mathoverflow.net/questions/361594 (question body: the correspondence between
an antichain `𝒜` of subsets of `{1, …, n}` and the upward-closed family of subsets containing
at least one element of `𝒜`, used to specify minimal separating subcollections of an `𝒜`-link).

Conventions: for `n : ℕ`, `Antichains n` is `{A : Finset (Finset (Fin n)) // ∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y}`
and `UpSets n` is `{U : Finset (Finset (Fin n)) // ∀ x ∈ U, ∀ y : Finset (Fin n), x ⊆ y → y ∈ U}`.
We define `upClosure A` as the finset of subsets containing some `x ∈ A`, and `minElts U` as
the finset of inclusion-minimal elements of `U`, and state that they are mutual inverses.

Credit: @yhay81

Not stated here: the topological existence and link-homotopy classification of generalized
Brunnian `𝒜`-links.
-/

namespace OMA.S_mo_361594

/-- Antichains of subsets of `Fin n`. -/
abbrev Antichains (n : ℕ) : Type :=
  {A : Finset (Finset (Fin n)) // ∀ x ∈ A, ∀ y ∈ A, x ⊆ y → x = y}

/-- Upward-closed families of subsets of `Fin n`. -/
abbrev UpSets (n : ℕ) : Type :=
  {U : Finset (Finset (Fin n)) // ∀ x ∈ U, ∀ y : Finset (Fin n), x ⊆ y → y ∈ U}

/-- The upward closure of a family of subsets of `Fin n`. -/
def upClosure {n : ℕ} (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun y => ∃ x ∈ A, x ⊆ y

/-- The inclusion-minimal elements of a family of subsets of `Fin n`. -/
def minElts {n : ℕ} (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.filter fun x => ∀ y ∈ U, y ⊆ x → y = x

/-- `upClosure` and `minElts` map between `Antichains n` and `UpSets n` and are mutual
inverses. -/
theorem main :
    ∀ n : ℕ,
      (∀ A : Antichains n,
        (∀ x ∈ upClosure A.1, ∀ y : Finset (Fin n), x ⊆ y → y ∈ upClosure A.1) ∧
        minElts (upClosure A.1) = A.1) ∧
      (∀ U : UpSets n,
        (∀ x ∈ minElts U.1, ∀ y ∈ minElts U.1, x ⊆ y → x = y) ∧
        upClosure (minElts U.1) = U.1) := by
  sorry

end OMA.S_mo_361594
