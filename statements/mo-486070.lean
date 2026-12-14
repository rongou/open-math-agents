import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Index

/-!
# The additive group `ℚ` has no proper subgroup of finite index

Source: https://mathoverflow.net/questions/486070, sixth comment on the question
("Additionally, there are groups without any proper finite index subgroups, such as `ℚ`
and the Higman group.").

We formalize this for `AddSubgroup ℚ` using Mathlib's `AddSubgroup.index`: every subgroup
`H : AddSubgroup ℚ` of finite index (`H.index ≠ 0`) equals `⊤`.

Credit: @yhay81

Not stated here: the Higman group, `II_1` subfactors, amplifications, and Voiculescu's formula.
-/

namespace OMA.S_mo_486070

/-- Every finite-index additive subgroup of `ℚ` is all of `ℚ`. -/
theorem main : ∀ H : AddSubgroup ℚ, H.index ≠ 0 → H = ⊤ := by
  sorry

end OMA.S_mo_486070
