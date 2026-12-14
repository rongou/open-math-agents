import Mathlib

/-!
# A spanning set for an annihilator set on a Banach space

Source: https://mathoverflow.net/questions/265361
Credit: @marcusbuffett

Reflexivity of the Banach function space is a sufficient condition.
The result applies to the common zero space of a sequence in the disk
whenever the point evaluations are continuous.
-/

open NormedSpace Set

namespace OMA.S_mo_265361

theorem main : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    (eval : Metric.ball (0 : ℂ) 1 → StrongDual ℂ A)
    (z : ℕ → Metric.ball (0 : ℂ) 1)
    (hReflexive : Function.Surjective (inclusionInDoubleDual ℂ A)),
    ((Submodule.span ℂ (range (eval ∘ z))).topologicalClosure : Set (StrongDual ℂ A)) =
      {φ | ∀ a : A, (∀ n, eval (z n) a = 0) → φ a = 0} := by
  sorry

end OMA.S_mo_265361
