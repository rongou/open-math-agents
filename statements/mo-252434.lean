import Mathlib

/-!
# Admissible relations in a Banach algebra

Source: https://mathoverflow.net/questions/252434
Credit: @bry789123-star

The post states, as its example of a non-admissible relation, that the relation
`xy - yx - 1` cannot occur in a non-trivial Banach algebra: in a unital complex Banach
algebra with `1 ≠ 0` there are no elements `a`, `b` with `ab - ba - 1 = 0`. That is what is
stated here. The post's actual question, a description of all admissible relations, is not
what is stated.
-/

namespace OMA.S_mo_252434

theorem main : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    (a b : A), a * b - b * a - 1 ≠ 0 := by
  sorry

end OMA.S_mo_252434
