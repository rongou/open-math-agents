import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.AdjoinRoot

namespace OMA.S_mo_63777

/-- Artin-Schreier characterization of real closed fields (explaining why `No[i]` is algebraically
closed for any real closed field `R`, such as Conway's surreal numbers):
1. If `R` is real closed, then `X ^ 2 + 1` is irreducible over `R`.
2. If `R` is real closed, then `R[i] = AdjoinRoot (X ^ 2 + 1)` is algebraically closed.
3. Conversely, if `R` is semireal and `R[i] = AdjoinRoot (X ^ 2 + 1)` is a field that is
   algebraically closed, then `R` is real closed. -/
theorem main :
    (∀ {R : Type*} [Field R] [IsRealClosed R],
      Irreducible (Polynomial.X ^ 2 + 1 : Polynomial R)) ∧
    (∀ {R : Type*} [Field R] [IsRealClosed R]
      [Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial R))],
      IsAlgClosed (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R))) ∧
    (∀ {R : Type*} [Field R] [IsSemireal R]
      [Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial R))],
      IsAlgClosed (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial R)) →
      IsRealClosed R) := by
  sorry

end OMA.S_mo_63777
