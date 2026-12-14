import Mathlib

/-! # Sheaf of smooth functions and restriction to a divisor
https://mathoverflow.net/questions/363946

Local line bundle counterexample on the complex line, with divisor cut out by the
coordinate z. In the tensor restriction the relation is reduction modulo z, so
agreement with the identity on the class of the frame would require the difference
of the two multipliers to be z times a smooth germ. -/
namespace OMA.S_mo_363946
open Filter Topology
open scoped ComplexConjugate ContDiff

theorem main : ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ u 0 = 1 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0) ∧
    ¬ ∃ g : ℂ → ℂ, ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), u z - 1 = z * g z) := by sorry
end OMA.S_mo_363946
