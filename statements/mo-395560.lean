import Mathlib

/-!
# No connection on a pushforward in general

This is the closed-immersion counterexample to the general existence question in
[Existence of connection on the pushforward of a sheaf with connection](https://mathoverflow.net/questions/395560).
The morphism is `Spec ℚ → Spec ℚ[X]` induced by evaluation at zero, and the
sheaf is the structure sheaf of `Spec ℚ`.  A connection would in particular
induce the displayed Leibniz rule for the derivation `d/dX`.
-/
namespace OMA.S_mo_395560

theorem main : ¬ ∃ (nabla : ℚ →+ ℚ),
    ∀ (p : Polynomial ℚ) (m : ℚ),
      nabla (p.eval 0 * m) = p.eval 0 * nabla m + p.derivative.eval 0 * m := by
  sorry

end OMA.S_mo_395560
