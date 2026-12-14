import Mathlib

/-!
# Is this a pseudodifferential operator?

Source: https://mathoverflow.net/questions/302356
Credit: @marcusbuffett

On the real line take the self-adjoint operator `D = -i d/dx`.
Any extension as in the question would preserve compactly supported
smooth functions, so applying it twice would give a compactly
supported smooth solution of `u - u'' = f` for every test function
`f`. The necessary identity fails even without requiring a
pseudodifferential operator. Real-valued inputs suffice, since the
inverse of `1 - d²/dx²` commutes with complex conjugation.
-/

open scoped ContDiff

namespace OMA.S_mo_302356

def TestFunction := {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

theorem main :
    ¬ ∃ P : TestFunction → TestFunction, ∀ f x,
      (P (P f)).val x - deriv (deriv (P (P f)).val) x = f.val x := by
  sorry

end OMA.S_mo_302356
