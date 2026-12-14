import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Interesting results in operator theory lecture ideas

Source: https://mathoverflow.net/questions/501691
Credit: @yhay81

The question asks for foundational results in operator theory and Banach /
C*-algebras suitable for a lecture. We formalize the Neumann series theorem
in a complete normed ring (Banach algebra) `A`:
if `‖x‖ < 1`, then:
1. the geometric series `fun n : ℕ => x ^ n` is summable,
2. `1 - x` is a unit (`IsUnit (1 - x)`), and
3. `(1 - x) * (∑' n : ℕ, x ^ n) = 1` and `(∑' n : ℕ, x ^ n) * (1 - x) = 1`.
-/

namespace OMA.S_mo_501691

theorem main :
    ∀ (A : Type) [NormedRing A] [CompleteSpace A] [NormOneClass A] (x : A),
      ‖x‖ < 1 →
      Summable (fun n : ℕ => x ^ n) ∧
      IsUnit (1 - x) ∧
      (1 - x) * (∑' n : ℕ, x ^ n) = 1 ∧
      (∑' n : ℕ, x ^ n) * (1 - x) = 1 := by
  sorry

end OMA.S_mo_501691
