import Mathlib

/-!
# The Möbius function is supported on the squarefree numbers

The question asks how a bound on `∑_{n ≤ x} μ(n) log(x/n)` transfers to the Mertens function
`M(x) = ∑_{n ≤ x} μ(n)`, and uses that `μ` is supported on square-free numbers to improve the
constant. Formalized here: that support fact: `μ(n) ≠ 0` if and only if `n` is squarefree.

Source: https://mathoverflow.net/questions/482623
-/

namespace OMA.S_mo_482623

theorem main : ∀ n : ℕ, ArithmeticFunction.moebius n ≠ 0 ↔ Squarefree n := by
  sorry

end OMA.S_mo_482623
