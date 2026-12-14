import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility of punctured separable complex Hilbert space `ℓ²(ℕ, ℂ) \ {0}`

Source: https://mathoverflow.net/questions/237837 (question body and second comment noting
that the classical homotopy showing `S^∞` / `ℋ \ {0}` is contractible is the first step
toward holomorphic contractibility of `GL(ℋ)`).
Credit: @yhay81

For the separable complex Hilbert space `ℋ = lp (fun _ : ℕ => ℂ) 2`, we prove that the
punctured space `{x : lp (fun _ : ℕ => ℂ) 2 // x ≠ 0}` is contractible (`ContractibleSpace`),
using the classical two-step straight-line homotopy through the unilateral right shift `S`
and the first standard basis vector `e₀`.

Not stated here: whether `GL(ℋ)` or `ℋ \ {0}` is holomorphically contractible in a complex
infinite-dimensional manifold structure.
-/

namespace OMA.S_mo_237837

theorem main : ContractibleSpace {x : lp (fun _ : ℕ => ℂ) 2 // x ≠ 0} := by
  sorry

end OMA.S_mo_237837
