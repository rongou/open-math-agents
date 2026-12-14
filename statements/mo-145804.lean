import Mathlib

/-!
# The Dirichlet series of the Möbius function is 1/ζ(s)

The question starts from `1/ζ(s) = Σ_{n>0} μ(n)/n^s` and asks what divergence of this series at
`s = 1/2` would imply. Formalized here: that identity on the half-plane `Re s > 1`, where the
series converges absolutely.

Source: https://mathoverflow.net/questions/145804
-/

namespace OMA.S_mo_145804

theorem main : ∀ s : ℂ, 1 < s.re →
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 / riemannZeta s := by
  sorry

end OMA.S_mo_145804
