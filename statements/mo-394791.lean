import Mathlib

/-!
# Shifted lattices and the discriminant group

Source: https://mathoverflow.net/questions/394791
Credit: @marcusbuffett

For an even integral lattice, the dual vectors are precisely the
shifts for which all pairings with lattice vectors are integral.
Equivalently, the norm of a shifted point modulo twice the integers
does not depend on which point of the shifted lattice is used.
The shifts giving the same translated set differ by a lattice vector.
Thus the residue classes of the permitted shifts are the discriminant
group, and a linear lattice isometry acts on them by acting on shifts.
-/

namespace OMA.S_mo_394791

def translated {V : Type*} [AddCommGroup V] (L : AddSubgroup V) (a : V) : Set V :=
  {x | x - a ∈ L}

def Integral (x : ℚ) : Prop := ∃ z : ℤ, x = z

def EvenIntegral (x : ℚ) : Prop := ∃ z : ℤ, x = 2 * (z : ℚ)

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (L : AddSubgroup V),
    (∀ x y, B x y = B y x) → (∀ x ∈ L, ∀ y ∈ L, Integral (B x y)) →
    (∀ x ∈ L, EvenIntegral (B x x)) → ∀ a : V,
    ((∀ y ∈ L, Integral (B a y)) ↔
      ∀ x ∈ translated L a, ∀ y ∈ L, Integral (B x y)) ∧
    ((∀ y ∈ L, Integral (B a y)) ↔
      ∀ x ∈ translated L a, EvenIntegral (B x x - B a a)) ∧
    (∀ b, translated L a = translated L b ↔ b - a ∈ L) ∧
    (∀ T : V ≃ₗ[ℚ] V, (∀ x, T x ∈ L ↔ x ∈ L) →
      T '' translated L a = translated L (T a)) := by
  sorry

end OMA.S_mo_394791
