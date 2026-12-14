import Mathlib

/-!
# Number fields with given discriminant

Source: https://mathoverflow.net/questions/420181

The fields are represented as subfields of a fixed algebraic closure.
The conclusion counts the isomorphism classes of splitting fields with
the specified signed discriminant and symmetric Galois group. The bound
is obtained by encoding each splitting field using a monic integral
polynomial of degree five or six. The explicit bounds grow as
`O(|D|^(5/48))` in degree 120 and `O(|D|^(1/20))` in degree 720.
The last two conclusions verify the representation of isomorphism classes.
-/

open Polynomial

universe u

namespace OMA.S_mo_420181

/-- The splitting fields in the question, embedded in a fixed algebraic closure. -/
def fields (n : ℕ) (D : ℤ) : Set (IntermediateField ℚ (AlgebraicClosure ℚ)) :=
  {E | ∃ h : NumberField E, @NumberField.discr E _ h = D ∧
    (∃ f : ℚ[X], Irreducible f ∧ f.natDegree = n ∧ f.IsSplittingField ℚ E) ∧
    Nonempty ((E ≃ₐ[ℚ] E) ≃* Equiv.Perm (Fin n))}

/-- An integer strictly above the square root of the largest possible
absolute discriminant of a degree-`n` root field. -/
def height (n : ℕ) (D : ℤ) : ℕ :=
  Nat.nthRoot (2 * (n.factorial / n)) D.natAbs + 1

/-- A bound on every nonleading coefficient of the encoding polynomial. -/
def coeffBound (n : ℕ) (D : ℤ) : ℕ :=
  (2 ^ n * height n D + 2) ^ (if n = 5 then 1 else 2) * n.choose (n / 2)

theorem main :
    ∀ (n : ℕ) (D : ℤ), (n = 5 ∨ n = 6) →
      (fields n D).Finite ∧
      (fields n D).ncard ≤ (2 * coeffBound n D + 1) ^ n ∧
      (∀ E₁ ∈ fields n D, ∀ E₂ ∈ fields n D,
        Nonempty (E₁ ≃ₐ[ℚ] E₂) ↔ E₁ = E₂) ∧
      (∀ (L : Type u) [Field L] [NumberField L],
        NumberField.discr L = D →
        (∃ f : ℚ[X], Irreducible f ∧ f.natDegree = n ∧ f.IsSplittingField ℚ L) →
        Nonempty ((L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin n)) →
        ∃ E ∈ fields n D, Nonempty (L ≃ₐ[ℚ] E)) := by
  sorry

end OMA.S_mo_420181
