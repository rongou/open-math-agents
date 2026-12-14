import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Invertibility of `1 + a* a` in a unital complex C*-algebra

Source: https://mathoverflow.net/questions/280467, first comment on the question
("If `A` is a dense `∗`-subalgebra of a unital `C*`-algebra such that for all `a ∈ A`,
`1 + a* a` is invertible in `A` [obviously it is invertible in the `C*`-algebra]").

We formalize the parenthetical fact for any unital complex `C*`-algebra `A`
(`[CStarAlgebra A]`): for every `a : A`, `IsUnit (1 + star a * a)`.

Credit: @yhay81

Not stated here: Bost's theorem on `K`-theory of dense `∗`-subalgebras and the question's
discussion of cyclic cohomology of subalgebras of `C(X)`.
-/

namespace OMA.S_mo_280467

/-- In any unital complex C*-algebra `A`, `1 + star a * a` is invertible for every `a : A`. -/
theorem main :
    ∀ {A : Type} [CStarAlgebra A] (a : A), IsUnit (1 + star a * a) := by
  sorry

end OMA.S_mo_280467
