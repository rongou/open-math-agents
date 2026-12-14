import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# on the definition of properness

Source: https://mathoverflow.net/questions/292634
Credit: @marcusbuffett
-/

namespace OMA.S_mo_292634

open scoped BigOperators

open AlgebraicGeometry CategoryTheory

/-- The valuative criterion can hold for a morphism that is not of finite type,
even among quasi-compact, quasi-separated morphisms. -/
theorem main :
    ∃ (X Y : Scheme.{0}) (f : X ⟶ Y),
      QuasiCompact f ∧ QuasiSeparated f ∧ ValuativeCriterion f ∧
        ¬ LocallyOfFiniteType f := by
  sorry

end OMA.S_mo_292634
