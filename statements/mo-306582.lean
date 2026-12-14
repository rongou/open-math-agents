import Mathlib

namespace OMA.S_mo_306582

/-- Hereditarily finite sets represented as finite lists of elements. -/
inductive HFSet : Type
  | mk (elems : List HFSet) : HFSet

/-- The list of the first n von Neumann ordinals [0, 1, ..., n-1]. -/
def vonNeumannList : ℕ → List HFSet
  | 0 => []
  | n + 1 => vonNeumannList n ++ [HFSet.mk (vonNeumannList n)]

/-- The n-th von Neumann ordinal: 0 = {}, n+1 = {0, ..., n}. -/
def vonNeumann (n : ℕ) : HFSet :=
  HFSet.mk (vonNeumannList n)

/-- Tight 2D rectangular packing of a hereditarily finite set with 1-pixel gaps and a 1-pixel wall. -/
inductive Packable : HFSet → ℕ → ℕ → Prop
  | empty : Packable (HFSet.mk []) 3 3
  | nonempty (elems : List HFSet) (hne : elems ≠ [])
      (w h x y : Fin elems.length → ℕ) (W H : ℕ)
      (hpack : ∀ i, Packable (elems.get i) (w i) (h i))
      (hfitW : ∀ i, x i + w i ≤ W)
      (hfitH : ∀ i, y i + h i ≤ H)
      (htightX0 : ∃ i, x i = 0)
      (htightY0 : ∃ i, y i = 0)
      (htightW : ∃ i, x i + w i = W)
      (htightH : ∃ i, y i + h i = H)
      (hsep : ∀ i j, i ≠ j →
        x i + w i + 1 ≤ x j ∨ x j + w j + 1 ≤ x i ∨
        y i + h i + 1 ≤ y j ∨ y j + h j + 1 ≤ y i) :
      Packable (HFSet.mk elems) (W + 4) (H + 4)

/-- Every finite von Neumann ordinal can be tightly packed into a square. -/
theorem main : ∀ n : ℕ, ∃ s : ℕ, Packable (vonNeumann n) s s := by
  sorry

end OMA.S_mo_306582
