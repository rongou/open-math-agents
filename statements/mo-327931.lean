import Mathlib
/-! # Image of lim¹ functor
https://mathoverflow.net/questions/327931

A counterexample to the arbitrary-cardinality image assertion is the opposite of
vector spaces. In dual language the relevant functors are filtered colimits:
all of them are exact (so all their positive derived functors vanish), whereas
the category is nonzero. -/
namespace OMA.S_mo_327931
open CategoryTheory Limits
abbrev V := ModuleCat.{0} ℚ

theorem main : (∀ (J : Type) [SmallCategory J] [IsFiltered J],
    PreservesFiniteLimits (colim (J := J) (C := V))) ∧
    ¬ IsZero (ModuleCat.of ℚ ℚ) := by sorry
end OMA.S_mo_327931
