import Mathlib.GroupTheory.Nilpotent

/-! # Every finite p-group is nilpotent and nontrivial finite p-groups have nontrivial center
Source: https://mathoverflow.net/questions/353561 (question body)

Let `G` be a finite `p`-group (`Finite G`, `IsPGroup p G`, `Fact p.Prime`). Then `G`
is nilpotent (`Group.IsNilpotent G`), and if `G` is nontrivial (`Nontrivial G`), then
its center `Subgroup.center G` is nontrivial (`Nontrivial (Subgroup.center G)`).

Credit: @yhay81

This formalizes the foundational nilpotency property of finite `p`-groups (in
particular finite `2`-groups) from the setup of the question body; it does not
address the question's main problem of classifying minimal families of subgroups
inducing all irreducible monomial representations of 3-step nilpotent `2`-groups.
-/

namespace OMA.S_mo_353561

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      IsPGroup p G →
      Group.IsNilpotent G ∧ (Nontrivial G → Nontrivial (Subgroup.center G)) := by
  sorry

end OMA.S_mo_353561
