import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure

/-!
# Algebraic and Galois extensions as unions of finite subextensions

Source: https://mathoverflow.net/questions/265791 (comment on the question:
"presented as the union of finite degree Galois extensions").

We formalize the underlying field-theoretic fact for any algebraic extension
`L / K` (`[Field K] [Field L] [Algebra K L]`):
1. If `Algebra.IsAlgebraic K L`, then every element `x : L` lies in a finite
   subextension `E : IntermediateField K L` (`FiniteDimensional K E`).
2. If `IsGalois K L`, then every element `x : L` lies in a finite Galois
   subextension `E : IntermediateField K L` (`FiniteDimensional K E` and
   `IsGalois K E`).

Credit: @yhay81

Not stated: continuous cohomology of `Aut(ℂ / ℚ̄)` or non-profinity of
`Aut(ℂ / ℚ̄)`.
-/

namespace OMA.S_mo_265791

/-- Every element of an algebraic extension lies in a finite subextension, and
every element of a Galois extension lies in a finite Galois subextension. -/
theorem main :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L),
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧ x ∈ E) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] (x : L),
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧ IsGalois K E ∧ x ∈ E) := by
  sorry

end OMA.S_mo_265791
