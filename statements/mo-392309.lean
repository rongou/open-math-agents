import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Nilpotent elements: invertibility of 1 - α and module torsion

Source: https://mathoverflow.net/questions/392309 (comment 2: nilpotent, so that
H*(X/G) is a torsion k[alpha]-module).

For any ring `R` and nilpotent element `α : R` (`α ^ n = 0`), `1 - α` is a unit in `R`
with explicit two-sided inverse `∑ i ∈ Finset.range n, α ^ i`, and for any `R`-module `M`,
every element `m : M` is annihilated by `α ^ n`.

Credit: @yhay81

Not stated here: rational cohomology of Artin stacks or pullback to stacky points.
-/

namespace OMA.S_mo_392309

theorem main :
    ∀ (R : Type) [Ring R] (α : R) (n : ℕ),
      α ^ n = 0 →
      IsUnit (1 - α) ∧
      (1 - α) * (∑ i ∈ Finset.range n, α ^ i) = 1 ∧
      (∑ i ∈ Finset.range n, α ^ i) * (1 - α) = 1 ∧
      ∀ (M : Type) [AddCommGroup M] [Module R M] (m : M), (α ^ n) • m = 0 := by
  sorry

end OMA.S_mo_392309
