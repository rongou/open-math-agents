import Mathlib

/-!
# Infinite matrices with a finite number of non-zero values on each row

Source: https://mathoverflow.net/questions/187194
Credit: @marcusbuffett
-/

namespace OMA.S_mo_187194

open scoped BigOperators

/-- A row-finite matrix has one finitely supported function for each row. -/
abbrev RowFinite (ι R : Type) [Zero R] := ι → (ι →₀ R)

/-- Right multiplication on finitely supported row vectors. -/
noncomputable def rowAction {ι R : Type} [Semiring R] (M : RowFinite ι R) :
    Module.End R (ι →₀ R) :=
  Finsupp.linearCombination R M

/-- Each row of the product is a finite linear combination of rows. -/
noncomputable def rowProduct {ι R : Type} [Semiring R] (M N : RowFinite ι R) :
    RowFinite ι R :=
  fun i => rowAction N (M i)

/-- Row-finite square matrices are the opposite endomorphism semiring of the
free left module on the index set. This uses row-vector multiplication,
so the order reverses when the endomorphisms are composed. -/
theorem main :
    ∀ (ι R : Type) [Semiring R],
      Function.Bijective (rowAction (ι := ι) (R := R)) ∧
      (∀ M N : RowFinite ι R, rowAction (M + N) = rowAction M + rowAction N) ∧
      (∀ M N : RowFinite ι R, rowAction (rowProduct M N) = (rowAction N).comp (rowAction M)) ∧
      rowAction (fun i : ι => Finsupp.single i (1 : R)) = LinearMap.id := by sorry

end OMA.S_mo_187194
