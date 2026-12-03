import Mathlib
/-! # How do the shift and truncation functors affect hypercohomology groups?
https://mathoverflow.net/questions/400709

Abstract hypercohomology on the target of derived pushforward: `K` can be the
pushed-forward complex, and `F.shift i` degree-i derived invariants. The vanishing
hypothesis expresses that derived invariants do not lower the lower bound.
-/
namespace OMA.S_mo_400709
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
theorem main : ∀ (C A : Type*) [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Category A] [Abelian A] (t : TStructure C) (F : C ⥤ A) [F.IsHomological]
    [F.ShiftSequence ℤ],
    (∀ (Y : C) (b j : ℤ), t.IsGE Y b → j < b → IsZero ((F.shift j).obj Y)) →
    ∀ (K : C) (m p q : ℤ),
      (p ≤ m → IsIso ((F.shift p).map ((t.truncLEι m).app K))) ∧
      Nonempty ((F.shift p).obj ((shiftFunctor C q).obj K) ≅ (F.shift (p+q)).obj K) := by sorry
end OMA.S_mo_400709
