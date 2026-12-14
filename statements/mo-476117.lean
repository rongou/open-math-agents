import Mathlib

/-!
# Perturbation of one-parameter groups of unitary operators

Source: https://mathoverflow.net/questions/476117

We work with the strongly continuous unitary groups of the self-adjoint operators.
The strong derivative at zero is the graph of the generator multiplied by the imaginary unit.
Thus the last clause identifies both generator domains through an invertible
operator arbitrarily close to the identity, and compares their actions by a
bounded correction. The norm differentiability clause gives a criterion
equivalent to the norm continuity in the question.
-/

namespace OMA.S_mo_476117

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous representation of the additive reals by unitaries. -/
structure IsUnitaryGroup (U : ℝ → H →L[ℂ] H) : Prop where
  zero : U 0 = 1
  add : ∀ s t, U (s + t) = U s * U t
  isometry : ∀ t x, ‖U t x‖ = ‖x‖
  strong : ∀ x, Continuous fun t => U t x

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U V : ℝ → H →L[ℂ] H), IsUnitaryGroup U → IsUnitaryGroup V →
      (Continuous (fun t => U (-t) * V t) ↔
        ∀ ε : ℝ, 0 < ε → ∃ A B : H →L[ℂ] H, IsUnit A ∧ ‖A - 1‖ < ε ∧
          HasDerivAt (fun t => U t * A * V (-t)) B 0 ∧
          ∀ x y : H, HasDerivAt (fun t => V t x) y 0 ↔
            HasDerivAt (fun t => U t (A x)) (A y + B x) 0) := by
  sorry

end OMA.S_mo_476117
