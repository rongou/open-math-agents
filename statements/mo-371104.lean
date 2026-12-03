import Mathlib

/-!
# Weak relaxation of a strongly lower semicontinuous functional

Source: https://mathoverflow.net/questions/371104
Credit: @marcusbuffett
-/

namespace OMA.S_mo_371104

/-- The weak lower semicontinuous envelope is obtained by closing the sublevel sets
in the weak topology and taking the supremum of the levels whose closure misses the point. -/
theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (F : X → EReal), LowerSemicontinuous F →
    let f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
    let g : WeakSpace ℝ X → EReal :=
      fun x => sSup {a : EReal | x ∉ closure {y | f y ≤ a}}
    IsGreatest {h : WeakSpace ℝ X → EReal | LowerSemicontinuous h ∧ h ≤ f} g := by
  sorry

end OMA.S_mo_371104
