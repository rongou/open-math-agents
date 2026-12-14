import Mathlib

namespace OMA.S_mo_329807

variable (A : Type) [Field A] [Algebra ℚ A]

local instance (E : IntermediateField ℚ A) : Algebra ℚ E := E.algebra'

/-- A descending series of length `n` with abelian successive quotients. -/
def HasAbelianSeries (H : Type) [Group H] (n : ℕ) : Prop :=
  ∃ S : ℕ → Subgroup H, S 0 = ⊤ ∧ S n = ⊥ ∧ Antitone S ∧
    ∀ i, ⁅S i, S i⁆ ≤ S (i + 1)

variable [IsAlgClosure ℚ A]

/-- The compositum of finite Galois extensions of nilpotency class at most `n`. -/
noncomputable def nilpotentTower (n : ℕ) : IntermediateField ℚ A :=
  ⨆ E : FiniteGaloisIntermediateField ℚ A,
    ⨆ _ : Subgroup.upperCentralSeries (E ≃ₐ[ℚ] E) n = ⊤, E.toIntermediateField

/-- The compositum of finite Galois extensions of derived length at most `n`. -/
noncomputable def solvableTower (n : ℕ) : IntermediateField ℚ A :=
  ⨆ E : FiniteGaloisIntermediateField ℚ A,
    ⨆ _ : HasAbelianSeries (E ≃ₐ[ℚ] E) n, E.toIntermediateField

/--
The lower central and derived series of the absolute Galois group correspond to
the nilpotent and solvable towers, respectively. Taking Krull closures gives the
closed subgroups corresponding to these fields. The upper central series is
trivial at every stage and its fixed field is the whole algebraic closure.

Source: https://mathoverflow.net/questions/329807
-/
theorem main :
    ∀ n : ℕ,
      let G := A ≃ₐ[ℚ] A
      let L := (⊤ : Subgroup G).lowerCentralSeries n
      let D := derivedSeries G n
      IntermediateField.fixedField L = nilpotentTower A n ∧
      (nilpotentTower A n).fixingSubgroup = L.topologicalClosure ∧
      IntermediateField.fixedField D = solvableTower A n ∧
      (solvableTower A n).fixingSubgroup = D.topologicalClosure ∧
      Subgroup.upperCentralSeries G n = ⊥ ∧
      IntermediateField.fixedField (Subgroup.upperCentralSeries G n) = ⊤ := by sorry

end OMA.S_mo_329807
