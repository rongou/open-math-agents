import Mathlib

/-!
# Functions preserving almost disjointness of partitions

Source: https://mathoverflow.net/questions/362487
Credit: @Aranduil

The question takes Borel measurability as its concrete regularity assumption.
For binary sequences, almost disjointness of a family means that for each bit
there are only finitely many positions where the entire family has that bit.
The conclusion uses the author's coordinate criterion on a set dense in a
nonempty clopen subset of Cantor space.
-/

namespace OMA.S_mo_362487

abbrev CantorSpace := ℕ → Fin 2

/-- At each fixed bit, the common fiber of the whole family is finite. -/
def AlmostDisjoint (P : Set CantorSpace) : Prop :=
  ∀ b : Fin 2, {n : ℕ | ∀ X ∈ P, X n = b}.Finite

/-- On P, two inputs agreeing at m have the same nth output bit. -/
def DependsOnBit (Γ : CantorSpace → CantorSpace) (P : Set CantorSpace) (n m : ℕ) : Prop :=
  ∀ X ∈ P, ∀ Y ∈ P, X m = Y m → Γ X n = Γ Y n

theorem main :
    ∀ Γ : CantorSpace → CantorSpace,
    @Measurable CantorSpace CantorSpace (borel CantorSpace) (borel CantorSpace) Γ →
    (∀ P : Set CantorSpace, AlmostDisjoint P → AlmostDisjoint (Γ '' P)) →
    ∃ U P : Set CantorSpace, IsClopen U ∧ U.Nonempty ∧ P ⊆ U ∧ U ⊆ closure P ∧
      {n : ℕ | ¬ ∃ m : ℕ, DependsOnBit Γ P n m}.Finite := by
  sorry

end OMA.S_mo_362487
