import Mathlib

/-! # Fibred manifolds with boundary
https://mathoverflow.net/questions/83013

Use global half-space coordinates: the map from the closed half-plane to the
closed ray is the restriction of a smooth ambient polynomial. Surjectivity of
its ambient differential is the ordinary tangent-space submersion condition.
-/
namespace OMA.S_mo_83013
open Set
open scoped ContDiff
abbrev B := Set.Ici (0 : ℝ)
abbrev E := B × ℝ
noncomputable def g (p : ℝ × ℝ) := p.1 + p.2 ^ 2
noncomputable def π (p : E) : B := ⟨g (p.1.val, p.2), by
  change 0 ≤ (p.1.val + p.2 ^ 2)
  exact add_nonneg p.1.property (sq_nonneg _)⟩
abbrev Fib (b : B) := {p : E // π p = b}
theorem main : Function.Surjective π ∧ ContDiff ℝ ∞ g ∧
    (∀ p : E, Function.Surjective (fderiv ℝ g (p.1.val, p.2))) ∧
    ¬ (∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ c ∈ U, Nonempty (Fib c ≃ Fib b)) := by sorry
end OMA.S_mo_83013
