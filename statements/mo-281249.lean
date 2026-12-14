import Mathlib

/-! # Can normal completely positive maps extend to measurable positive operators?
Source: https://mathoverflow.net/questions/281249

We use the commutative finite von Neumann algebra `ℓ∞(ℕ)` with faithful normal
probability trace `τ(a) = ∑ 2⁻⁽ⁿ⁺¹⁾ a(n)`. Its measurable positive affiliated
operators are exactly all sequences of finite nonnegative real numbers (the
measure has positive mass at every atom). The normal completely positive map
is `a ↦ τ(a) 1`. The following says it has no additive, positively homogeneous
extension to that cone, even without asking for normality of the extension.
-/
namespace OMA.S_mo_281249
open scoped NNReal

noncomputable def trace (a : ℕ → ℝ≥0) : ℝ≥0 :=
  ∑' n, (2 : ℝ≥0)⁻¹ ^ (n + 1) * a n

theorem main :
    ¬ ∃ E : (ℕ → ℝ≥0) → (ℕ → ℝ≥0),
      (∀ a b, E (a + b) = E a + E b) ∧
      (∀ (c : ℝ≥0) a, E (c • a) = c • E a) ∧
      (∀ a, (∃ C : ℝ≥0, ∀ n, a n ≤ C) →
        E a = fun _ => trace a) := by sorry
end OMA.S_mo_281249
