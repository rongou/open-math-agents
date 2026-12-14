import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Idempotent splitting of modules into direct sum of image and kernel

Source: https://mathoverflow.net/questions/461506 (question body and comment).

In discussing Voevodsky's Karoubian category of geometric motives and using idempotent endomorphisms
to cut out a direct summand, the thread relies on the splitting of idempotents. Here we formalize
this splitting for any ring `R`, `R`-module `M`, and idempotent endomorphism `e : Module.End R M`
(`e ∘ₗ e = e`):
1. `M` decomposes as the direct sum `IsCompl (LinearMap.range e) (LinearMap.ker e)`.
2. The complementary endomorphism `1 - e` is also idempotent, with
   `LinearMap.range (1 - e) = LinearMap.ker e` and `LinearMap.ker (1 - e) = LinearMap.range e`.
3. Every `x : M` decomposes uniquely as `x = y + z` with `y ∈ LinearMap.range e` and
   `z ∈ LinearMap.ker e` (namely `y = e x` and `z = x - e x`).

Credit: @yhay81

Not stated here: Voevodsky's category `DM_gm(K, ℚ)`, `ℓ`-adic realizations, compatibility of
Frobenius characteristic polynomials, and constructing idempotent algebraic cycles.
-/

namespace OMA.S_mo_461506

/-- Every idempotent endomorphism `e : Module.End R M` splits `M` into the direct sum of its
range and kernel, with complementary idempotent `1 - e`. -/
theorem main :
    ∀ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (e : Module.End R M),
      e ∘ₗ e = e →
      IsCompl (LinearMap.range e) (LinearMap.ker e) ∧
      (1 - e) ∘ₗ (1 - e) = 1 - e ∧
      LinearMap.range (1 - e) = LinearMap.ker e ∧
      LinearMap.ker (1 - e) = LinearMap.range e ∧
      (∀ x : M, ∃! p : LinearMap.range e × LinearMap.ker e, x = p.1.1 + p.2.1) := by
  sorry

end OMA.S_mo_461506
