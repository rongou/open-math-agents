import Mathlib

/-!
# An arrow criterion for homotopy in Top

MathOverflow question 107266, Is homotopy definable by categorical means?
https://mathoverflow.net/questions/107266

Take the countable product of the coproduct of two terminal objects. Label
its global points by binary streams, and coequalize all pairs whose finite
binary approximations determine the same rational lower cut. The images of
the two constant streams give the endpoint arrows. The criterion tests for
an arrow out of the product of this quotient with the common source.
-/

namespace OMA.S_mo_107266

open scoped BigOperators

def binaryPrefix (a : ℕ → Fin 2) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (a i : ℕ) * ((2 : ℚ) ^ (i + 1))⁻¹

def binarySetoid : Setoid (ℕ → Fin 2) where
  r a b := ∀ q : ℚ, (∃ n, q < binaryPrefix a n) ↔ (∃ n, q < binaryPrefix b n)
  iseqv := ⟨fun _ _ ↦ Iff.rfl, fun h q ↦ (h q).symm, fun h j q ↦ (h q).trans (j q)⟩

abbrev BinaryInterval := Quotient binarySetoid

def leftEndpoint : BinaryInterval := Quotient.mk binarySetoid (fun _ ↦ 0)

def rightEndpoint : BinaryInterval := Quotient.mk binarySetoid (fun _ ↦ 1)

theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)),
      f.Homotopic g ↔
        ∃ h : C(BinaryInterval × X, Y),
          (∀ x, h (leftEndpoint, x) = f x) ∧
          (∀ x, h (rightEndpoint, x) = g x) := by
  sorry

end OMA.S_mo_107266
