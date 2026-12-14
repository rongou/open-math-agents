import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# No 5-dimensional real Lie subalgebra of sl(2, C) (4D Lorentzian isometry dimension gap)

Source: https://mathoverflow.net/questions/511336

The asker asks about the dimension gap for Killing (isometry) Lie algebras of 4-dimensional
Lorentzian spacetimes: the maximum dimension is 4*(4+1)/2 = 10, examples of dimension 7 exist,
and the asker asks why no 4-dimensional Lorentzian spacetime admits an 8- or 9-dimensional
isometry Lie algebra.

As noted in the comment on the question, for a transitive isometry group acting on a 4-dimensional
spacetime, the isotropy subalgebra at a point embeds in the 6-dimensional Lorentz algebra
`so(3, 1)`, which is isomorphic as a real Lie algebra to `sl(2, C)`. In particular, a
9-dimensional isometry algebra would produce a 5-dimensional real Lie subalgebra of `sl(2, C)`.
This statement formalizes the non-existence of any 5-dimensional real Lie subalgebra of
`sl(2, C)` (modeled as a real subspace of traceless 2x2 complex matrices closed under the
commutator bracket `A * B - B * A`).

Credit: @yhay81

Not stated: the 8-dimensional case, non-transitive isometry actions, and the explicit isomorphism
`so(3, 1) ≃ sl(2, C)`.
-/

namespace OMA.S_mo_511336

theorem main :
    ¬ ∃ (H : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ M ∈ H, M.trace = 0) ∧
      (∀ A ∈ H, ∀ B ∈ H, A * B - B * A ∈ H) ∧
      Module.finrank ℝ H = 5 := by
  sorry

end OMA.S_mo_511336
