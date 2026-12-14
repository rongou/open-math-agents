import Mathlib.LinearAlgebra.Projection

/-! # Decomposability of modules via nontrivial idempotents in End_R(M)
Source: https://mathoverflow.net/questions/139338
Credit: @yhay81

From the characterization of decomposability via idempotent endomorphisms in
MO 139338: for any ring `R` and `R`-module `M`, `M` is decomposable (admits
two nonzero complementary submodules `U, W : Submodule R M` with `IsCompl U W`)
if and only if its endomorphism ring `Module.End R M` contains a nontrivial
idempotent `e` (`e * e = e`, `e ≠ 0`, `e ≠ 1`).
-/
namespace OMA.S_mo_139338

theorem main :
    ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      (∃ U W : Submodule R M, U ≠ ⊥ ∧ W ≠ ⊥ ∧ IsCompl U W) ↔
      (∃ e : Module.End R M, e * e = e ∧ e ≠ 0 ∧ e ≠ 1) := by
  sorry

end OMA.S_mo_139338
