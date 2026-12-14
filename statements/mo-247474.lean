import Mathlib
/-! # The space of model category structures
Source: https://mathoverflow.net/questions/247474
The Hamming distance counts disagreements among the three distinguished morphism classes.
-/
namespace OMA.S_mo_247474
open CategoryTheory HomotopicalAlgebra
universe v u
noncomputable def delta {α : Sort*} (a b : α) : ℝ := by
  classical
  exact if a = b then 0 else 1
noncomputable def distance {C : Type u} [Category.{v} C]
    (a b : ModelCategory C) : ℝ :=
  delta a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences +
  delta a.categoryWithCofibrations b.categoryWithCofibrations +
  delta a.categoryWithFibrations b.categoryWithFibrations
 theorem main : ∀ (C : Type u) [Category.{v} C]
    [Limits.HasLimits C] [Limits.HasColimits C],
    (∀ a b : ModelCategory C, 0 ≤ distance a b) ∧
    (∀ a b : ModelCategory C, distance a b = 0 ↔ a = b) ∧
    (∀ a b : ModelCategory C, distance a b = distance b a) ∧
    (∀ a b c : ModelCategory C, distance a c ≤ distance a b + distance b c) := by sorry
end OMA.S_mo_247474
